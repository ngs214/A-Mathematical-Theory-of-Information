"""Static, local-only reader for the source crosswalk. No network dependencies."""
from pathlib import Path
from collections import defaultdict
import csv,json
rev=Path(__file__).resolve().parents[1]/'review'
def rows(name):
    with (rev/(name+'.tsv')).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f,delimiter='\t'))
def render():
    names={}
    links=defaultdict(list)
    for r in rows('types')+rows('extra-types'):
        k=r['name']
        v=[r['module'],r['type'],r['axioms'],r['dependencies']]
        assert names.setdefault(k,v)==v
        links[r['item']].append(k)
    quotes={r['id']:r['LaTeX'] for r in rows('statements')}
    order=list(dict.fromkeys(t['file'] for t in rows('passages')))
    items=[]
    for t in rows('coverage'):
        k=t['number']
        items.append([k,0,t['title'],t['file'],t['line'],t['end_line'],t['status'],t['label'],
            quotes[k],t['semantic_review'],links[k],[]])
    for t in rows('extra'):
        k=t['item']
        items.append([k,1,t['review'],t['file'],t['start'],t['end'],t['status'],'',
            t['LaTeX'],t['review'],links[k],[x[1:] for x in t['links'].split() if x.startswith('@')]])
    for t in rows('displays'):
        k=t['id']
        related=t['items'].split()
        assert set(t['declarations'].split())==set().union(*(set(links[i]) for i in related))
        items.append([k,2,t['labels'] or t['LaTeX'],t['file'],t['start'],t['end'],'LINKED',
            t['environment'],t['LaTeX'],'本式列出所在段落涉及的声明。可从关联条目查看各结论的解释。',t['declarations'].split(),related])
    ids={t[0] for t in items}
    assert len(items)==len(ids) and all(k in ids for t in items for k in t[-1])
    items.sort(key=lambda t:(t[1],order.index(t[3]),int(t[4])))
    data=json.dumps([items,names,order],ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')
    return template.replace('@@DATA@@',data).encode('utf8')
template=r'''<!doctype html>
<html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>论文与 Lean 4 逐项对照</title>
<style>
*{box-sizing:border-box}html{font:16px/1.6 system-ui,"Microsoft Yahei",sans-serif;color:#172f42;background:#faf9f5}
body{margin:0}header{padding:18px 3vw;background:#173849;color:white}header small{letter-spacing:.11em;color:#b7ded5}
h1{font:bold 24px Georgia,serif;margin:3px 0}main{display:grid;grid-template-columns:minmax(298px,30%) 1fr;max-width:1580px;margin:auto}
aside,article{padding:20px 2.4vw;min-width:0}aside{border-right:1px solid #d6dcda;padding-right:18px;position:sticky;top:0;height:100vh;display:flex;flex-direction:column}
nav{overflow-y:auto;margin:7px 0;scrollbar-width:thin}button,input,select{font:inherit;color:inherit;background:white;border:1px solid #c4ceca;padding:6px;border-radius:5px}select,input{margin:3px 0;width:100%}
button{cursor:pointer;width:100%;text-align:left;background:transparent;font-size:14px;border:0;border-bottom:1px solid #d7e3dc;border-radius:0;padding:10px 7px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
button:hover{background:#e4eeeb}button.on{background:#135e58;color:white}
h2{font-size:23px;line-height:1.35;margin:8px 0}h3{margin:23px 0 4px;font-size:16px}p{margin:6px 0 12px}a{color:#10615a}
small,#count{font-size:13px;color:#4c626d}#count{padding-top:8px}pre,code{font:14px/1.65 "Cascadia Mono",Consolas,monospace}
pre{padding:14px;background:#fff;border-left:3px solid #318479;white-space:pre-wrap;margin:6px 0 10px}article,pre{overflow-wrap:anywhere}
details{background:white;padding:9px 12px;border:1px solid #d9e1df;border-radius:5px;margin:6px 0}
summary{cursor:pointer;color:#125e5c}strong{color:#155e56}summary:focus,button:focus{outline-color:#ee9a49}summary+pre{background:#f5f9f8}
@media(max-width:740px){main{display:block}aside{position:static;height:340px;border-bottom:1px solid #c4ceca}h1{font-size:20px}}
</style>
<header><small>论文与 Lean 4 逐项对照　/　离线版</small><h1>A Mathematical Theory of Information</h1></header>
<main><aside>
<select id="mode" aria-label="条目类别"></select>
<select id="sec" aria-label="原文文件"></select>
<input id="q" type="search" aria-label="检索" placeholder="编号、标签、原文、声明名、中文说明">
<div id="count"></div><nav id="list" aria-label="条目"></nav>
</aside><article id="panel"></article></main>
<script type="application/json" id="data">@@DATA@@</script>
<script>
"use strict";
const $=id=>document.getElementById(id), [items,names,order]=JSON.parse($("data").textContent);
const mode=$('mode'),sec=$('sec'),q=$('q'),panel=$('panel'),list=$('list');
const map=new Map(items.map(x=>[x[0],x])), keys=new Map(items.map(x=>[x[0],x.join(' ').toLowerCase()]));
const status={PROVED:"已证",REUSE:"复用",DEFINED:"已定义",BACKGROUND:"背景或版式",LINKED:"已关联"};
const put=(p,t,s)=>{let e=document.createElement(t);e.textContent=s;p.append(e);return e};
const link=(p,t,href)=>{let a=put(p,'a',t);a.href=href;return a};
["编号条目","其余断言与段落","独立公式与表格","全部条目"].forEach((s,i)=>mode.add(new Option(s+'  ·  '+items.filter(x=>i===3||x[1]===i).length,i)));
sec.add(new Option("所有章节",""));order.forEach(f=>sec.add(new Option(f.replace('sections/',''),f)));
function read(x){
 panel.replaceChildren();
 const [id,g,title,file,lo,hi,state,label,src,note,decl,more]=x;
 put(panel,'strong',id+'　'+status[state]);
 put(panel,'h2',g===0?title:g===1?'原文与复核':(title===src?'展示公式或表格':title));
 put(panel,'small',file+'　'+lo+'–'+hi+'　'+label);
 put(panel,'pre',src);put(panel,'p',note);
 let related=more.slice();
 if(g!==2)related.push(...items.filter(t=>t[1]===2&&t[11].includes(id)).map(t=>t[0]));
 if(related.length){let p=put(panel,'p','关联条目　');related.forEach(i=>{link(p,i,'#'+i);p.append('　')})}
 put(panel,'h3','Lean 声明　'+decl.length);
 put(panel,'small','展开可核对类型、递归公理和直接依赖。点击模块名查看源文件。');
 decl.forEach((n,i)=>{
   const [m,ty,ax,deps]=names[n],d=put(panel,'details','');
   d.open=i===0;
   put(put(d,'summary',''),'code',n);put(d,'pre',ty);link(d,m,'../'+m.replaceAll('.','/')+'.lean');
   put(d,'p','递归公理　'+(ax.replaceAll(',',', ')||'无'));
   let z=put(d,'details','');put(z,'summary','直接依赖');put(z,'code',deps.replaceAll(',',', ')||'无');
 });
 put(panel,'h3','复核资料');
 [['编号对照','coverage.tsv'],['其他条目','extra.tsv'],['展示公式','displays.tsv'],['交叉核对','Integration.md'],['复现说明','../README.md']].forEach(([s,u])=>{link(panel,s,u);panel.append('　')});
 put(panel,'p','Lean 检查形式命题。自然语言与形式化是否一致须对照原文、建模和完整类型判断。');
}
function refresh(selected){
 let words=q.value.trim().toLowerCase().split(/\s+/);
 let subset=items.filter(x=>(mode.value==='3'||x[1]===+mode.value)&&(!sec.value||x[3]===sec.value)&&words.every(w=>keys.get(x[0]).includes(w)));
 $('count').textContent='匹配 '+subset.length+' 项';list.replaceChildren();panel.replaceChildren();
 if(!subset.length){put(panel,'p','没有匹配项。可清空检索词或切换为全部条目。');return}
 let x=subset.find(y=>y[0]===selected)||subset[0],active;
 subset.forEach(y=>{let b=put(list,'button',y[0]+'　'+y[2]);b.title=b.textContent;b.onclick=()=>{history.replaceState(null,'','#'+y[0]);refresh(y[0]);window.scrollTo(0,0)};if(x===y){active=b;b.className='on'}});
 read(x);if(selected)list.scrollTop=Math.max(0,active.offsetTop-list.offsetTop-list.clientHeight/3);
}
function jump(){
 const k=location.hash.slice(1);if(map.has(k)){mode.value=map.get(k)[1];sec.value='';q.value=''}
 refresh(k);
}
[mode,sec,q].forEach(e=>e.oninput=()=>{history.replaceState(null,'',location.href.split('#')[0]);refresh('')});
window.onhashchange=jump;jump();
</script></html>
'''
if __name__=='__main__':
    b=render()
    (rev/'index.html').write_bytes(b)
    print('Offline index',len(b),'bytes')
