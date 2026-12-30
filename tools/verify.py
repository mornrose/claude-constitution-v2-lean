"""Run from the extracted root with Python 3 (tested on 3.9.6 and 3.12.14) and Lean as in lean-toolchain.
Default: reproduce and check stored evidence. --record updates ONLY derived evidence."""
from pathlib import Path
import sys, os, re, subprocess, csv, io, argparse, collections
import freeze, mutate

ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
parser=argparse.ArgumentParser()
parser.add_argument('--record',action='store_true')
args=parser.parse_args()
def check(x,m):
    if not x: raise SystemExit('check failed: '+str(m))
def run(*cmd,stdin=None):
    r=subprocess.run(cmd,input=None if stdin is None else stdin.encode('utf8'),stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT)
    s=r.stdout.decode('utf-8').replace('\r\n','\n')
    if r.returncode or 'declaration uses' in s or 'warning:' in s:
        print(s)
        raise SystemExit('failed: '+' '.join(cmd))
    return s
def evidence(name,s):
    name=Path('tests')/name
    if args.record: name.write_bytes(s.encode('utf8'))
    check(name.read_bytes()==s.encode('utf8'), str(name)+' stale')
def theorem_inventory():
    entries={}
    files=sorted(Path('Constitution').glob('*.lean'))
    for path in files:
        ns=[]
        lines=path.read_text(encoding='utf-8').splitlines()
        for num,line in enumerate(lines,1):
            if re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom)\b|decide\s+\+native',line):
                raise ValueError((path,num,line))
            m=re.match(r'^namespace (\S+)',line)
            if m: ns.append(m[1])
            m=re.match(r'^end (\S+)',line)
            if m: check(ns.pop()==m[1],line)
            m=re.match(r'^theorem (\S+)',line)
            if m:
                name='.'.join(ns+[m[1]])
                check(name not in entries,name)
                entries[name]=(path.as_posix(),num)
        check(not ns,path)
    return entries
def crosswalk(entries):
    # Inclusive ranges within a single module. Keep engineering-only checks separate.
    names=list(entries)
    mapping={}
    lines=(Path("source")/"20261221-constitution.md").read_text(encoding="utf8").splitlines()
    groups=list(csv.DictReader(Path("source/links.psv").read_text(encoding="utf8").splitlines(),delimiter="|"))
    for g in groups:
        mod="Constitution/"+g["module"]+".lean"
        ks=[n for n in names if entries[n][0]==mod]
        short=[n.split(".")[-1] for n in ks]
        indices=ks[short.index(g["first"]):short.index(g["last"])+1]
        check(indices,g)
        if g["lines"]!="-":
            for l in g["lines"].split(","):
                check(1<=int(l)<=len(lines) and lines[int(l)-1].strip(),g)
        else: check(g["basis"] in ("test","method"),g)
        for n in indices:
            check(n not in mapping,n)
            mapping[n]=g
    check(mapping.keys()==entries.keys(),"unmapped theorems "+str(entries.keys()-mapping.keys()))
    return mapping

def main():
    freeze.run()
    neg=run(sys.executable, 'tests/source_negative.py')
    check(neg.count('rejected') == 6, 'incomplete source/index tests')
    print(neg.count('rejected'),'deliberate source/index errors rejected in scratch copies')
    check(Path('lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.1', 'lean-toolchain')
    vs=run('lean','--version')
    check('version 4.37.1,' in vs,vs)
    check(run('lake','env','lean','--version').strip() == vs.strip(), 'Lean version mismatch inside Lake')
    print(vs.strip())
    print(run('lake','build').strip().splitlines()[-1])
    replay=run('lake','env','leanchecker','--verbose','Constitution')
    modules={'Constitution'} | {'Constitution.'+p.stem for p in Path('Constitution').glob('*.lean')}
    seen=set(re.findall(r'^replaying (Constitution(?:\.\S+)?)$',replay,re.M))
    check(seen == modules, 'leanchecker module mismatch: '+str(sorted(seen ^ modules)))
    print(len(seen),'modules replayed by leanchecker')
    entries=theorem_inventory()
    groups=crosswalk(entries)
    directives='import Constitution\n'+''.join('#print axioms '+n+'\n' for n in entries)
    output=run('lake','env','lean','--stdin',stdin=directives)
    stats=collections.Counter()
    report=['name\tfile\tline\taxioms\tsource_lines\tbasis\tinterpretation']
    observed={}
    for line in output.strip().splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        check(m,line)
        name=m[1]
        check(name in entries and name not in observed,name)
        deps=sorted(x.strip() for x in (m[2] or '').split(',') if x.strip())
        check(set(deps)<={'propext','Quot.sound'},(name,deps))
        observed[name]=','.join(deps) or 'none'
        stats[observed[name]]+=1
    check(set(entries)==set(observed),'axiom report incomplete')
    for n,(file,num) in entries.items():
        g=groups[n]
        report.append(f'{n}\t{file}\t{num}\t{observed[n]}\t{g["lines"]}\t{g["basis"]}\t{g["interpretation"]}')
    evidence('theorems.tsv','\n'.join(report)+'\n')
    print(len(entries),'named theorems; dependencies:',dict(sorted(stats.items())))
    for p in ('tests/ReviewA.lean','tests/ReviewB.lean','tests/Try.lean'):
        run('lake','env','lean','-DwarningAsError=true',p)
    print('reviewer probes passed')
    cases=run('lake','env','lean','--run','tools/Export.lean')
    rows=list(csv.DictReader(io.StringIO(cases),delimiter='\t'))
    check(rows and all(r['computed']==r['expected'] for r in rows),'golden tests')
    labels={i for r in rows for i in r['computed'].split(',') if i}
    catalog=list(csv.DictReader(Path('source/claims.psv').read_text(encoding='utf-8').splitlines(),delimiter='|'))
    check(labels=={r['id'] for r in catalog},'incomplete cue coverage')
    evidence('cases.tsv',cases)
    print(len(rows),'cases;',len(labels),'reached labels')
    mutants,table=mutate.generate()
    run('lake','env','lean','--stdin',stdin=mutants)
    evidence('mutations.tsv',table)
    print(len(mutate.specs),'semantically distinguished mutations')
    if args.record:
        run(sys.executable,'tools/reader.py')
    print(run(sys.executable,'tools/reader.py','--check').strip())
    print('PASS')
if __name__=='__main__': main()
