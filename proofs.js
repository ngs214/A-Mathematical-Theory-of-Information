'use strict';
(() => {
  const el = id => document.getElementById(id);
  const zh = document.documentElement.lang === 'zh';
  const tr = (en,cn) => zh ? cn : en;
  const src = 'https://github.com/ngs214/A-Mathematical-Theory-of-Information/blob/main/lean/';
  const pdf = 'A-Mathematical-Theory-of-Information.pdf#page=';
  const categories = {T:['Theorem','定理'], P:['Proposition','命题'], L:['Lemma','引理'],
    C:['Corollary','推论'], D:['Definition','定义'], E:['Example','例子']};
  const search=el('search'), kind=el('kind'), nav=el('entries'), entry=el('entry');
  const all = new Map(PROOFS.map(r=>[r.id,r]));
  const text = new Map(PROOFS.map(r=>[r.id,[r.id,...categories[r.id[0]],r.title,r.zh,r.file,
    r.label, ...r.decls.map(d=>d.name)].join(' ').toLowerCase()]));
  let current = '';
  const put = (parent,tag,body,cls) => {
    const e = document.createElement(tag);
    if (body) e.textContent = body;
    if (cls) e.className = cls;
    parent.append(e);
    return e;
  };
  const link = (p,title,url,cls,external=false) => {
    const a=put(p,'a',title,cls);
    a.href=url;
    if(external){a.target='_blank';a.rel='noopener'}
    return a;
  };
  kind.add(new Option(tr('All entries','全部条目'),''));
  for(const [code,n] of Object.entries(categories)){
    const word = n[0]+'s';
    kind.add(new Option(tr(word,n[1])+' · '+PROOFS.filter(r=>r.id[0]===code).length,code));
  }
  function show(r){
    entry.replaceChildren();
    current=r?.id || '';
    el('switch').hash=current;
    if (!r) {
      put(entry,'h2',tr('No matching entries','没有匹配的条目'));
      const reset=put(entry,'button',tr('Clear filters','清除筛选'),'reset');
      reset.onclick=()=>{search.value='';kind.value='';draw('T1',true)};
      return;
    }
    const header=put(entry,'div','','entry-meta');
    put(header,'span',tr(...categories[current[0]])+' '+current.slice(1),'tag');
    link(header,tr('Read page '+r.page,'原文第 '+r.page+' 页')+' ↗',pdf+r.page,'paper-link',true);
    put(entry,'h2',tr(r.title,r.zh));
    if (zh) put(entry,'p',r.title,'english-title');
    put(entry,'p',r.file+' · '+r.start+'–'+r.end+'  /  '+r.label,'label');
    if (zh) put(entry,'p',r.note,'note');
    const bar=put(entry,'div','','declaration-header');
    put(bar,'h3',tr('Lean declarations','Lean 声明')+' ('+r.decls.length+')');
    const toggle=put(bar,'button',tr('Expand all','全部展开'),'reset');
    toggle.setAttribute('aria-expanded','false');
    const boxes = r.decls.map((d,i)=>{
      const box=put(entry,'details');
      const summary=put(box,'summary');
      put(summary,'code',d.name);
      const filename=d.module.replaceAll('.','/')+'.lean';
      const line=PROOF_LINES[d.name];
      const block=put(box,'div','','signature');
      const source=put(block,'div','','source');
      link(source,tr('View source','查看源码')+'  ·  '+filename.split('/').pop()+' · L'+line+' ↗',src+filename+'#L'+line,'source-link',true);
      put(block,'pre',d.type);
      const foot=put(block,'p','','axioms');
      put(foot,'strong',tr('Axioms','递归公理')+'　');
      put(foot,'code',d.axioms.join(', ') || tr('None','无'));
      box.open = i===0;
      return box;
    });
    function sync(){
      const expanded=boxes.every(b=>b.open);
      toggle.textContent=expanded?tr('Collapse all','全部收起'):tr('Expand all','全部展开');
      toggle.setAttribute('aria-expanded',String(expanded));
    }
    boxes.forEach(b=>b.addEventListener('toggle',sync));
    toggle.onclick=()=>{
      const next=!boxes.every(b=>b.open);
      boxes.forEach(b=>b.open=next);sync();
    };
    sync();
    const foot=put(entry,'div','','entry-foot');
    link(foot,tr('Review notes · 中文','查看原文与逐项复核')+' ↗','lean/review/index.html#'+r.id);
    link(foot,tr('Verification','验证记录')+' ↓','#verify');
  }
  function draw(id,replace=false){
    const terms=search.value.trim().toLowerCase().split(/\s+/);
    const rows=PROOFS.filter(r=>(!kind.value || kind.value===r.id[0]) && terms.every(w=>text.get(r.id).includes(w)));
    const exact = search.value.trim().toUpperCase();
    const active=rows.find(r=>r.id===id)||rows.find(r=>r.id===exact)||rows[0];
    el('count').textContent=rows.length+' / '+PROOFS.length;
    nav.replaceChildren();
    let selected;
    for(const r of rows) {
      const a=link(nav,'','#'+r.id);
      put(a,'span',r.id);
      put(a,'span',tr(r.title,r.zh));
      if(active===r){a.setAttribute('aria-current','true');selected=a}
      a.addEventListener('click',e=>{
        if(e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
        e.preventDefault();
        if(location.hash!=='#'+r.id) history.pushState(null,'','#'+r.id);
        draw(r.id);
        if(matchMedia('(max-width: 800px)').matches || entry.getBoundingClientRect().top<0){
          entry.scrollIntoView({block:'start'});
        }
      });
    }
    show(active);
    if(selected){
      const y=selected.offsetTop;
      if(y<nav.scrollTop||y+selected.offsetHeight>nav.scrollTop+nav.clientHeight){
        nav.scrollTop=Math.max(0,y-nav.clientHeight/3);
      }
    }
    if(replace) history.replaceState(null,'',current?'#'+current:location.pathname+location.search);
  }
  function jump(){
    const id=location.hash.slice(1).toUpperCase();
    if (id==='VERIFY'||id==='TOP'||id==='ENTRY') {
      if(!current) draw('T1');
      return;
    }
    search.value='';kind.value='';draw(all.has(id)?id:'T1');
  }
  search.addEventListener('input',()=>draw('',true));
  kind.addEventListener('change',()=>draw('',true));
  window.addEventListener('hashchange',jump);
  jump();
})();
