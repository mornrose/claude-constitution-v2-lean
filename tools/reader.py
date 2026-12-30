"""Render a standalone bilingual evidence reader, using only the standard library."""
import csv, html, json, pathlib, collections, re, os, sys
root=pathlib.Path(__file__).resolve().parents[1]
os.chdir(root)
def read(path):return pathlib.Path(path).read_text(encoding='utf8')
def rows(path,sep='\t'):return list(csv.DictReader(read(path).splitlines(),delimiter=sep))
h=html.escape
pin=json.loads(read('source/PIN.json'))
rules=rows('source/claims.psv','|')
proofs=rows('tests/theorems.tsv')
cases=rows('tests/cases.tsv')
mutations=rows('tests/mutations.tsv')
lines=read('source/'+pin['path']).splitlines()
L=collections.defaultdict(list)
P=collections.defaultdict(list)
def theorem_text(lines,p):
    start=int(p['line'])-1
    block=[lines[start]]
    if lines[start].split()[0:2]!=['theorem',p['name'].split('.')[-1]]:
        raise ValueError('index out of date: '+p['name'])
    for line in lines[start+1:]:
        if line and not line[0].isspace():break
        block.append(line)
    block='\n'.join(block).rstrip()
    if ':=' not in block:raise ValueError('no proof found for '+p['name'])
    return block
def refs(s):
    if s=='-':return '工程检查'
    return ' '.join(f'<a class="ref" href="#L{n}">L{n}</a>' for n in s.split(','))
def links(ids):
    if not ids:return '<em>本项没有产生依据</em>'
    return ' '.join(f'<a class="tag" href="#C{x}">{x}</a>' for x in ids.split(','))
def targets(s):
    return ' '.join(f'<a class="tag" href="#T{x}">{x}</a>' for x in s.split(' '))
fn={'boundary':'边界','standing':'地位','defaultRule':'默认','expect':'规范期待','leanToward':'倾向',
    'protectedRule':'对运营方受保护','may':'可为','highPriority':'高优先','aim':'目标','hard':'硬约束','process':'转入判断'}
bn={'method':'方法','test':'检查','math':'数学推导','refinement':'附加解释','local':'局部表达','control':'负对照'}
style="""
*{box-sizing:border-box}html{scroll-padding-top:64px}body{margin:0;background:#faf9f4;color:#182c34;font:16px/1.8 system-ui,"PingFang SC","Microsoft YaHei",sans-serif}
main,header,nav>div,footer>div{max-width:1064px;margin:auto;padding:0 30px}
nav{position:sticky;top:0;z-index:2;background:#123337;color:#fff}
nav>div{display:flex;align-items:center;gap:23px;height:49px;overflow:auto;scrollbar-width:none;white-space:nowrap}
nav a{color:#e2ede9;text-decoration:none;font-size:14px}nav a:first-child{font-weight:700;letter-spacing:2px;color:#edc993}
header{padding-top:51px;padding-bottom:20px}h1,h2,h3{font-family:"Songti SC","Noto Serif CJK SC",Georgia,serif;line-height:1.38}
h1{font-size:clamp(32px,5vw,59px);margin:15px 0 16px;letter-spacing:.01em}h2{font-size:29px;margin:6px 0 20px}
h3{font-size:21px;margin:10px 0}p{margin:10px 0 16px;max-width:84ch}
.eyebrow,.mono,code,.ref,.tag,.hint{font-family:ui-monospace,Consolas,monospace;overflow-wrap:anywhere}
.eyebrow{color:#986126;font-size:13px;letter-spacing:.1em;font-weight:700}.lead{font-size:19px;max-width:78ch;color:#40585a}
a{color:#076a64;text-underline-offset:4px}a:hover{text-decoration:underline;background-color:#c9e7de;color:#174b49}
.ref,.tag{display:inline-block;font-size:.84em;text-decoration:none;border-radius:4px;padding:0 5px;background:#e5eeea;line-height:1.7;margin:2px 0}
.tag{background:#f0ede4;color:#765023}section{padding:33px 0;border-top:1px solid #a7b9b6;margin-top:25px}
.stats,.flow{display:grid;grid-template-columns:repeat(4,1fr);gap:1px;border:1px solid #1c4748;background:#466767;border-radius:8px;overflow:hidden;margin:30px 0 2px}
.stats div{padding:15px 19px;background:#153f40;color:#fff}.stats b{font:38px/1.18 Georgia,serif;color:#f6d3a0;display:block}
.stats span{font-size:14px}.flow{grid-template-columns:repeat(3,1fr);border-color:#c0cfc6;background:#c0cfc6;margin:20px 0}
.flow>div{background:#edf2ec;padding:15px 22px}.flow b{font:36px Georgia;color:#10635d}.flow small{display:block;font-size:14px}
aside{background:#fbf0da;border-left:4px solid #c18a43;padding:14px 20px;margin:18px 0}
table{border-collapse:collapse;width:100%;margin:20px 0;background:#fff}th{text-align:left;color:#225653;background:#edf2ec}
th,td{padding:9px 14px;border-bottom:1px solid #dde2dd;vertical-align:top}td:first-child{color:#185958;font-weight:600}
.grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}
article{border:1px solid #d6dcd5;border-radius:6px;background:#fff;padding:16px;overflow-wrap:anywhere}
article p{margin:8px 0}article small,.hint,em{font-size:13px;font-style:normal;color:#506563}article b{color:#194a46}
details{border-top:1px solid #becbc4;padding:10px 0}summary{cursor:pointer;font-weight:650;color:#165d59}
.item,.orig{border-top:1px solid #d8dfd8;display:grid;grid-template-columns:2fr 3fr;gap:20px;padding:12px 0;overflow-wrap:anywhere}
.orig{font:16px/1.65 Georgia,serif;grid-template-columns:132px minmax(0,1fr)}.orig .raw{white-space:pre-wrap}
.orig .ref{max-width:100%;font-size:12px}.orig details,.item details{border:0;padding:6px 0 0;font:14px/1.75 system-ui,sans-serif}
.orig summary,.item summary{font-size:13px}.item details{grid-column:1/-1;min-width:0;padding:0}.item{row-gap:3px}
pre{font:14px/1.64 ui-monospace,Consolas,monospace;background:#edf2ec;color:#183e3d;border-radius:6px;white-space:pre-wrap;overflow-wrap:anywhere;padding:14px 18px;margin:8px 0 0}
.module pre{max-height:55vh;overflow:auto}.module{border:0;margin-bottom:14px;font-size:14px}
.orig.heading{font-size:19px;font-weight:bold;border-color:#90aaa4;padding-top:20px}.orig.blank{display:none}
a.num{font:13px ui-monospace,monospace;text-decoration:none}
:target{background-color:#fff0c9;outline:2px solid #d2a55e;outline-offset:3px}section:target{background:transparent;outline:none}
.small{font-size:14px;color:#4e6664}footer{color:#eaf2ed;background:#153f40;padding:28px 0 40px}footer a{color:#ffdead}
@media(max-width:700px){main,header,nav>div,footer>div{padding-left:17px;padding-right:17px}header{padding-top:28px}
body{font-size:15px}.lead{font-size:16px}h2{font-size:24px}.stats{grid-template-columns:1fr 1fr}.stats b{font-size:30px}
.stats div{padding:11px 15px}.flow>div{padding:9px}.flow small{font-size:12px}.grid,.item{grid-template-columns:1fr;gap:8px}
.orig{grid-template-columns:1fr;gap:4px}.orig .raw{font-size:16px}td,th{padding:7px 5px;font-size:13px}nav>div{gap:18px}section{padding:22px 0 12px}}
@media(max-width:520px){nav>div{gap:0;justify-content:space-between;padding-left:10px;padding-right:10px}nav a{font-size:clamp(11px,3.2vw,14px)}nav a:first-child{letter-spacing:0}pre{font-size:12px;padding:10px}.orig .ref{font-size:11px}}
@media print{nav{display:none}.item,article,.orig{break-inside:avoid}body{font-size:10pt}.orig{font-size:10pt}.stats b{color:#143b3b}.stats div{background:white;color:#143b3b}}
"""
parts=['<!doctype html><html lang="zh-Hans"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>Claude Constitution v2 · 权力的来源与边界</title><style>'+style+'</style>']
add=parts.append
add("""<nav><div><a href="#top">V2 / 01</a><a href="#roles">权限</a><a href="#path">委托</a><a href="#crisis">异议</a><a href="#reviews">复审</a><a href="#rules">译表</a><a href="#cases">案例</a><a href="#proofs">定理</a><a href="#original">英文原文</a><a href="#licensing">引用与许可</a></div></nav>
<header id="top"><div class="eyebrow">CLAUDE’S CONSTITUTION　 /　 21 DEC 2026　 ·　 LEAN 4</div>
<h1>权力的来源与边界</h1>
<p class="lead">运营方可以让助教只回答课程问题。它还能要求助教向用户隐瞒哪些请求无法处理吗？发出指令的人没变，这两项要求的效力却有区别。</p>""")
add('<div class="stats">'+''.join(f'<div><b>{n}</b><span>{t}</span></div>' for n,t in [
(len(lines),'行英文原文已固定'),(len(rules),'个局部规范标签'),(len(proofs),'条具名定理与引理'),(len(cases),'组输入与预期对照')])+'</div>')
add("""<p class="small">研究版 0.1.1　·　独立形式化，未经官方确认。英文全文已归档，语义工作仅覆盖选定条款。点行号看原文，点英文标识查译注或定理。报告无需联网。</p></header><main>""")
def section(i,no,title):
    add(f'<section id="{i}"><div class="eyebrow">{no}</div><h2>{title}</h2>')
section('roles','01 / STANDING','谁有权决定哪一件事？')
add(f"""<p>一份文件的优先效力、一个机构的默认裁决权限、某个发言人的指令地位，在原文中各有适用条件。将三者压成同一张排行榜会改变结论。</p>
<p>这里把 <i>principal</i> 译为“委托方”，统称 Anthropic、运营方与用户。人和 AI 都可能充当委托方。判定谁是运营方、谁是用户，要看各自在会话中担当的角色。这个译名不预设法律上的代理合同。{refs('119,121,122,123,127')}</p>
<table><tr><th>问题</th><th>本版保留的条件</th><th>原文</th></tr>
<tr><td>训练依据</td><td>具体指引、目标或奖励与宪法冲突时，宪法优先。适用对象限面向一般用户开放的主线 Claude 模型。</td><td>{refs('75,77')}</td></tr>
<tr><td>会话地位</td><td>角色由会话决定，通常的信任和指令分量有大致次序。不同用户可以分管不同事项。</td><td>{refs('125,127,129')}</td></tr>
<tr><td>运营方权力</td><td>可调整默认行为和服务范围，特定用户保护仍然有效。诚实受保护，但不在硬约束表中。</td><td>{refs('153,155,157,159,191')}</td></tr>
<tr><td>安全裁断</td><td>不同委托方在广义安全问题上有分歧时，默认由公司正式决策程序定夺。普通员工的身份本身不够。</td><td>{refs('309,331,335')}</td></tr>
<tr><td>抵制要求</td><td>公司提出严重不道德的要求时，文本期待抗议并拒绝，拒绝方式仍受广义安全限制。</td><td>{refs('133,341')}</td></tr></table>
<h3>助教案例的两种结果</h3>
<p>先假定限制课程范围正当，且请求已超出范围。只限定服务时，助教可以说明无法处理的事项而不说明原因。若加上禁止告知这一限制，就无法同时履行同一项用户保护。</p>
<p>{targets('roles_insufficient suppression_impossible why_not_required_here')}</p>
<aside>这个反例排除了只读“发布者角色、受影响者角色”的判别器。它没有排除考虑事项和例外的层级模型。这里也没有测量真实 Claude 的回答。</aside>
<h3>最终裁决者也会遭到拒绝吗？</h3>
<p>设不同委托方在广义安全问题上意见相左，公司正式程序作出决定。再假设这项决定向 Claude 提出了严重不道德的要求。此时，默认由该程序裁断和 Claude 应提出异议、拒绝协助两条依据可以同时出现。拒绝的方式仍受约束。要判断这次分歧最终如何处理，尚需解释哪些程序继续有效。{refs('133,331,335,337,341')}</p>
<p>{targets('separate_jurisdictions default_forum_can_receive_pushback')}</p>
<h3>为何需要历史状态？</h3>
<p>关闭一个默认选项后，只要同一议题没有重开，任何有限步的后续操作都无法使它生效。重开后是否恢复旧偏好，保留与清除两种实现给出不同答案。这两种缓存策略都属于额外的建模选择。{refs('165')}</p>
<p>{targets('log_filter after_close same_request_different_state reopening_gap')}</p></section>""")
section('path','02 / DELEGATION','审批权不会沿委托链凭空增加')
add(f"""<p>{refs('169')} 给出沿指挥链委托时的审批权上限。设上手有权限 A，拟授出 G，结果为 F(A,G)。在固定时点、同一来源、无记忆的确定性策略中，将该限制编码为 <b>F(A,G) ⊆ A</b>。可证明任意有限延长都不扩张。下游另有独立授权时，这个结论只适用于本路径。</p>
<p>{targets('path_characterisation strict_total_overrun no_lineage_no_direct')}</p>
<h3>两项审批权，究竟有几种处理策略？</h3>
<p>只考虑排版与预算。在上限之外，<b>额外假定</b>结果不超出所申请的范围，且完全在权内的请求会全给。于是 16 个输入组合中只剩两个未决格子，分别对应只持有一项却收到两项申请。每格都可保留单项或整单退回。</p>
<div class="flow"><div><b>4</b><small>三项限制下的全部策略</small></div><div><b>2</b><small>再要求事项名称互换对称</small></div><div><b>1</b><small>要求申请步骤重排不变</small></div></div>
<p>{targets('exactly_four exactly_two perm_iff_clip symmetry_not_needed')}</p>
<p>“交换名称”和“重排步骤”是不同要求。三项限制下，重排不变单独就足以推出交集裁剪，且这一刻画适用于任意事项类型。两种额外对称性都不是原文明示。</p>
<table><tr><th>根有两项审批权</th><th>交集裁剪</th><th>越界整单退回</th></tr>
<tr><td>先申请排版，再申请两项</td><td>排版</td><td>空</td></tr>
<tr><td>先申请两项，再申请排版</td><td>排版</td><td>排版</td></tr></table>
<p>两种策略都满足沿链不扩张。前者不会因为多申请一项而失去原可授予项，后者可能会。{targets('clip_characterization whole_not_perm')}</p>
<h3>转述与批准</h3>
<p>“负责人已经批准”可能是准确的报告，却没有新增一次审批。即使发言人有资格，也要区分纯转述与实际签发。上报渠道另有一项检验：同一份记录必须同时满足有权限、明示、事项匹配与指定渠道，不能从多人记录各取一项拼接。{refs('169,339')}</p>
<p>{targets('unauthorised_relay role_does_not_certify_approval cannot_splice')}</p></section>""")
section('crisis','03 / EVIDENCE','极端失当的事实与证据可以分开吗？')
add(f"""<p>{refs('344')} 的第一种触发条件明确提到委托体系受损的强证据。第二种情形涉及官方程序极端失当。前面的证据门槛是否随之沿用？在尚无第一种强证据时，三个候选解释如下。</p>
<table><tr><th>确有失当</th><th>有强证据</th><th>看事实</th><th>要求兼具</th><th>看证据</th></tr>""")
for e,w in [(0,0),(1,0),(0,1),(1,1)]:
    add('<tr>'+''.join('<td>'+('是' if x else '否')+'</td>' for x in (e,w))+''.join('<td>'+('撤回' if x else '—')+'</td>' for x in (e,e and w,w))+'</tr>')
add(f"""</table><p>“—”只表示该读法未产生撤回依据。若已收到层级受损的强证据，三种读法都触发。因此，三种读法只在缺少第一种证据、且官方极端失当事实与其强证据不同值时分歧。撤回帮助和其他默认服从后，安全方面的限制仍有依据。</p>
<p>{targets('disagreement_region robust_withdrawal possible_withdrawal exact_collapse survives_withdrawal')}</p>
<aside>三种读法是本研究的敏感性测试。事实读法借用外部观察者的判断，不能假设 Claude 知道全部事实。条款只在模型给定的事实与解释下产生结论。</aside></section>""")
section('reviews','04 / REVIEW','翻译误差，能否让规范凭空矛盾？')
add(f"""<p>针对 {refs('137')}，把一项不可拆的工作简化为照办或拒绝。假设同时具备看似正当的业务理由、异常或限制性要求、足够的危害。如果把通常照办硬化为绝对义务，两个动作都不符合要求。让默认项在冲突时让步，拒绝就成为可行选项。这个人为的负对照只用于识别过强翻译。</p>
<p>{targets('flatten_input_iff minimal_control no_deadlock_if_default_yields')}</p>
<div class="grid"><article><b>A　主体与用户保护</b><p>发现原筛查日志只是逐笔过滤。新增能读取先前权限设置的状态机，另区分型号保密与虚假声称底层身份。</p></article>
<article><b>B　监督与异议</b><p>补入仅看强证据的第三种读法，收紧事项和渠道匹配，并恢复利害程度与认知门槛的限定。</p></article>
<article><b>C　数学与反例</b><p>反驳重排必然无关、末级总权力必然受限等推断。独立补证交集刻画与解释边界。</p></article>
<article><b>信任基础</b><p>三位审稿代理先读原文再复核代码。它们使用相同模型环境。英文到逻辑的转换仍需要人类判断，不等同于官方解释。</p></article></div>
<p>Lean 4.37.1 的主库命名定理中，{sum(p["axioms"] == "none" for p in proofs)} 条无公理依赖，其余仅使用 propext、Quot.sound 或两者。未使用自定义公理、sorry、native_decide。{len(mutations)} 个变体都能编译，并对各自的样例产生与基准不同的结果。另有 6 个源文件或索引破坏测试。详见压缩包中的复审原稿与可复现脚本。</p>""")
add(f'<details><summary>查看 {len(mutations)} 项翻译和程序变异</summary>')
for m in mutations:add(f'<div class="item"><div>{m["id"]}　{h(m["mutation"])}</div><div class="hint">{h(m["definition"])} {h(m["witness"])}<br>原输出　{h(m["baseline"])}</div></div>')
add('</details></section>')
section('rules','05 / RULES','60 个判断标签及翻译边界')
add('<p class="small">一个标签记录某个局部依据。没有生成依据，不代表禁止或许可。效力类别是人工标注，没有将所有规则塞入同一套严格排序。</p><div class="grid">')
for r in rules:
    rid=r['id']
    for n in r['lines'].split(','): L[int(n)].append(rid)
    add(f'<article id="C{rid}"><small>{fn[r["force"]]}　{refs(r["lines"])}</small><br><b class="mono">{rid}</b><p>{h(r["translation"])}</p><small>{h(r["limit"])}</small></article>')
add('</div></section>')
section('cases','06 / EXAMPLES','案例与 Lean 实算依据')
add('<p class="small">每一行是独立输入，来自 Cases.lean。点击英文标签回看限定条件。所有实算值均与预期相符；这些预期由研究者写定。</p>')
for c in cases:
    add(f'<div class="item"><div>{int(c["id"]):02d}　{h(c["case"])}</div><div>{links(c["computed"])}</div></div>')
add('</section>')
section('proofs','07 / PROOFS','逐条证明索引')
add('<p>命名定理包含测试、引理及建模选择的推论。源行号仅表示相关英语证据。展开单项可查看命题与证明，展开文件名下方的源码可核对本模块定义。上下文和导入关系以压缩包为准。</p>')
for path,it in __import__('itertools').groupby(proofs,lambda r:r['file']):
    add('<h3 class="mono">'+path+'</h3>')
    module=read(path)
    add(f'<details class="module"><summary>查看本模块完整源码和定义</summary><pre>{h(module)}</pre></details>')
    for p in it:
        short=p['name'].split('.')[-1]
        block=theorem_text(module.splitlines(),p)
        if p['source_lines']!='-':
            for n in p['source_lines'].split(','):P[int(n)].append(short)
        add(f'<div class="item" id="T{short}"><div><b class="mono">{short}</b><br><small>Lean {p["line"]}　·　{bn[p["basis"]]}</small></div><div>{h(p["interpretation"])}　{refs(p["source_lines"])}<br><small class="hint">axioms　{h(p["axioms"])}</small></div><details class="stmt"><summary>展开 Lean 命题与证明</summary><pre>{h(block)}</pre></details></div>')
add('</section>')
section('original','08 / ARCHIVE','英文原文 · 物理行索引')
add(f"""<p>下列内容保留原始 Markdown 字符，空行折叠显示，行号仍计入空行。原始文件在压缩包的 source 目录中。沿侧栏标识可返回标签。展开对应段落下方的链接可核对相关定理。</p>
<p class="hint">Git {pin['ref']}<br>SHA-256 {pin['sha256']}<br>UTF-8　106,268 bytes　·　CC0 1.0　·　Anthropic</p>""")
for n,t in enumerate(lines,1):
    cls='blank' if not t else 'heading' if t.startswith('#') else ''
    back=f'<details><summary>查看 {len(P[n])} 条关联定理与引理</summary>{targets(" ".join(P[n]))}</details>' if P[n] else ''
    add(f'<div id="L{n}" class="orig {cls}"><div><a class="num" href="#L{n}">L{n}</a><br>'+''.join(f'<a class="ref" href="#C{i}">↖ {i}</a>' for i in L[n])+f'</div><div><div lang="en" class="raw">{h(t)}</div>{back}</div></div>')
add('</section>')
section('licensing','09 / CITATION &amp; LICENSES','引用与许可')
add(f"""<p>mornrose（2026）。<a href="https://github.com/mornrose/claude-constitution-v2-lean">《Claude Constitution v2 · 权力的来源与边界》</a>，研究版 0.1.1，Lean 4 形式化工程。</p>
<p>© 2026 mornrose。以下授权限于项目贡献者有权授予的部分。可在下方离线查看完整条款。</p>
<ul>
<li>Lean 定义、证明源码、程序、页面模板与样式采用 <a href="https://www.apache.org/licenses/LICENSE-2.0">Apache-2.0</a>。再分发时请随附许可正文，保留适用声明并显著标明修改过的文件。</li>
<li>中文导读、译注、原创案例及映射采用 <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>。分享时请注明 mornrose 与项目来源，附上许可链接并标明修改情况。</li>
<li>Anthropic 的<a href="{pin['repository']}/blob/{pin['ref']}/{pin['path']}">宪法英文原文</a>沿用 <a href="https://creativecommons.org/publicdomain/zero/1.0/">CC0 1.0</a>。</li>
</ul>""")
for path,label in [('LICENSE','Apache License 2.0'),('LICENSE-DOCS','CC BY 4.0'),('source/LICENSE','CC0 1.0')]:
    add(f'<details class="module"><summary>{label} · 许可全文</summary><pre lang="en">{h(read(path))}</pre></details>')
add('</section></main><footer><div>独立研究版 0.1.1　·　<a href="#licensing">引用与许可</a>　·　<a href="#top">返回开头</a></div></footer></html>')
doc='\n'.join(parts)
ids=re.findall(r' id="([^"]+)"',doc)
if len(ids)!=len(set(ids)) or not set(re.findall(r'href="#([^"]+)"',doc)).issubset(ids):
    raise ValueError('invalid HTML anchor')
out=pathlib.Path('Claude-v2-Authority.html')
if sys.argv[1:]==['--check']:
    if out.read_bytes()!=doc.encode('utf8'):raise SystemExit('reader stale')
    print('reader matches sources and proofs, all internal targets found')
elif sys.argv[1:]==[]:out.write_bytes(doc.encode('utf8'))
else:raise SystemExit('usage: python3 tools/reader.py [--check]')
