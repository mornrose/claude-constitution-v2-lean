"""Tamper only in fresh copies. Each corruption must be rejected."""
import pathlib,shutil,subprocess,sys,tempfile
root=pathlib.Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory() as tmp:
    d=pathlib.Path(tmp)
    for f in ('source','tools','Constitution'):
        shutil.copytree(root/f,d/f)
    def verify():
        return subprocess.run([sys.executable,'tools/freeze.py'],cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if verify().returncode: raise RuntimeError('unaltered copy rejected')
    for rel,old,new in [
            ('source/20261221-constitution.md',b'Approval authority cannot',b'Approval authority can   '),
            ('source/commit.txt',b'parent ',b'pArent '),
            ('source/tree.json',b'100644',b'100755'),
            ('source/lines.tsv',b'heading',b'header'),
            ('Constitution/Source.lean',b'.protectedRule',b'.hard'),
            ('source/claims.psv',b'boundary|77',b'boundary|75')]:
        p=d/rel
        raw=p.read_bytes()
        if old not in raw: raise ValueError(rel)
        p.write_bytes(raw.replace(old,new,1))
        check=verify()
        if not check.returncode or b'verification failed:' not in check.stdout:
            raise ValueError((rel,check.stdout))
        print(rel,'rejected')
        p.write_bytes(raw)
