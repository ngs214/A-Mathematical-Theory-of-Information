'use strict';
const $ = id => document.getElementById(id);
const t = (en,zh) => document.documentElement.lang === 'en' ? en : zh;
const letters = 'ABCD';
const pairs = ['AB','AC','AD','BC','BD','CD'];
const questions = Array.from(document.querySelectorAll('details.question'));
function reveal(){
  const target = $(location.hash.slice(1));
  if (questions.includes(target)) {
    target.open = true;
    target.scrollIntoView({block:'start'});
  }
  $('switch').hash = location.hash;
}
window.addEventListener('hashchange',reveal);
document.querySelector('figcaption a').addEventListener('click',()=>{
  $('comparison').open=true;
});
const expand = $('expand');
function expansion(){
  const opened = questions.every(q=>q.open);
  expand.firstChild.nodeValue = (opened ? t('Collapse all','全部收起') : t('Expand all','全部展开')) + ' ';
  expand.setAttribute('aria-expanded',opened);
}
questions.forEach(q=>q.addEventListener('toggle',expansion));
expand.onclick = ()=>{
  const value = !questions.every(q=>q.open);
  questions.forEach(q=>{q.open=value});
  expansion();
};
let timer;
document.querySelectorAll('[data-copy]').forEach(button=>{
  button.onclick = async e=>{
    e.preventDefault();
    const link = button.dataset.copy==='link';
    const text = link ? button.href : $('bib').textContent;
    try {
      await navigator.clipboard.writeText(text);
      const toast = document.querySelector('.toast');
      toast.textContent = link ? t('Link copied','链接已复制') : t('BibTeX copied','引用已复制');
      clearTimeout(timer);
      timer = setTimeout(()=>{toast.textContent=''},2100);
    } catch {
      window.prompt(t('Copy the text below','请复制下方内容'),text);
    }
  };
});

// Every bundle joins the two possible outputs of a single input pair.
let chosen = 1;
const nodes = Array.from(letters,(_,k)=>{
  const a = (k*90-113)*Math.PI/180;
  return [250+189*Math.cos(a),219+185*Math.sin(a)];
});
const round = n=>Math.round(n*100)/100;
const point = (x,y)=>round(x)+','+round(y);
let grid = '<g stroke="#a0a69e" stroke-width="0.75" fill="none">';
for (const r of [66,132,198]) grid+='<circle cx="250" cy="219" r="'+r+'" stroke-dasharray="1 5"/>';
grid+='<path stroke-dasharray="2 5" d="M250 4V434M24 219H476"/></g>';
function bundle(pair,index){
  let i=letters.indexOf(pair[0]), k=letters.indexOf(pair[1]);
  if(k-i===3) [i,k]=[k,i];
  const [x,y]=nodes[i], [u,v]=nodes[k];
  const dx=u-x,dy=v-y;
  const across=k-i===2;
  let d='';
  for(let z=0;z<=29;z++){
    const w=z/29;
    const h=across ? .59*(w-.5) : -.13+.61*w;
    const a=across ? .16+.48*w : .09+.27*w;
    const b=across ? .38+.44*w : .50+.4*w;
    const j=across ? .59*(w-.5) : .48-.61*w;
    d+='M'+point(x,y)+'C'+point(x+dx*a+dy*h,y+dy*a-dx*h)+' '+point(x+dx*b+dy*j,y+dy*b-dx*j)+' '+point(u,v);
  }
  return '<path data-pair="'+index+'" class="edge" d="'+d+'"/>';
}
const bundles=pairs.map(bundle);
function draw(){
  const active=pairs[chosen];
  let paths=grid+bundles.filter((_,k)=>k!==chosen).join('')+bundles[chosen].replace('class="edge"','class="edge active"');
  for(let i=0;i<4;i++){
    const [x,y]=nodes[i],hot=active.includes(letters[i]);
    const color=hot?'#be4326':'#1c3541';
    paths+='<g transform="translate('+point(x,y)+')"><circle r="9" fill="#f8f7f2" stroke="'+color+'" stroke-width="1.15"/><circle r="5.9" fill="'+color+'"/><text class="pt '+(hot?'hot':'')+'" x="'+round((x-250)*.167)+'" y="'+round(7+(y-219)*.167)+'">'+letters[i]+'</text></g>';
  }
  $('art').innerHTML=paths;
  $('activePair').textContent=active;
}
$('art').onclick=e=>{
  if (e.target.hasAttribute('data-pair')) { chosen=+e.target.getAttribute('data-pair'); draw(); }
};
$('prev').onclick=()=>{chosen=(chosen+5)%6; draw();};
$('next').onclick=()=>{chosen=(chosen+1)%6; draw();};
draw();

// Values on the six panels are exact finite counts or closed-form probabilities.
function choose(id,action){
  const buttons=Array.from($(id).querySelectorAll('button'));
  const set=i=>{
    buttons.forEach((b,k)=>b.setAttribute('aria-pressed',i===k));
    action(i);
  };
  buttons.forEach((b,i)=>b.onclick=()=>set(i));
  set(buttons.findIndex(b=>b.getAttribute('aria-pressed')==='true'));
}
choose('timing',late=>{
  const labels=late?['00','01','10','11']:['0','0','1','1'];
  document.querySelectorAll('.record').forEach((n,i)=>n.textContent='→ '+labels[i]);
  $('timingOut').textContent=late?t('Four mixed pairs need four records. The first bit names the red point and the second names the blue one.','四种混色点对需要四种记录。第一比特指明红点，第二比特指明蓝点。'):t('Suppose we both hear “red.” The red index alone suffices. Blue works the same way.','假如双方先听到“红色”，只记红点的编号就够了。蓝色同理。');
});
const bits=['A','B'];
for(let k=0;k<2;k++){
  choose('bit'+k,i=>{
    bits[k]=letters[i];
    const misses=pairs.filter(s=>!bits.some(x=>s.includes(x)));
    $('pairs').innerHTML=pairs.map(s=>misses.includes(s)?'<span class="miss">'+s+' ×</span>':'<span>'+s+' ✓</span>').join('');
    $('pairOut').textContent=misses.length===1?t('5 of 6. Neither reply hits '+misses[0]+'.','答对 5/6。两个答案都错过了 '+misses[0]+'。'):t('3 of 6. Both bits give the same answer.','答对 3/6。两个比特值都给出了相同的答案。');
  });
}
function rank(){
  const p=+$('prob').value, j=+$('label').value;
  $('probValue').textContent=p+'%';
  $('labelValue').textContent=j;
  // j−1 earlier A entries plus B entries with k <= j(100−q)/q. B wins ties.
  const r=[10,p].map(q=>j+Math.min(100,Math.floor(j*(100-q)/q)));
  r.forEach((n,i)=>{$('r'+i).textContent=n;$('bar'+i).style.width=(n/2)+'%'});
  const value=x=>x.toFixed(3)+t(Math.abs(x)===1?' bit':' bits',' 比特');
  $('rankOut').innerHTML=t('Log rank saving','对数名次节省')+'　<strong>'+value(Math.log2(r[0]/r[1]))+'</strong><br>'+t('Information density','信息密度')+'　'+value(Math.log2(p/10));
}
$('prob').oninput=$('label').oninput=rank;
$('reset').onclick=()=>{$('prob').value=20;$('label').value=10;rank()};
rank();
const checks=Array.from(document.querySelectorAll('.check input'));
function combine(){
  const [a,b,c]=checks.map(ch=>ch.checked);
  $('comboOut').textContent= a&&b&&c?t('Impossible. The record must hide and reveal the difference between 1 and 3.','无法同时做到。记录既要隐去又要保留 1 和 3 的区别。'):
  !c?t('Possible. Use the same record at every point.','可以。所有点共用同一份记录。'):
  a?t('Possible. Give 1 and 2 the same record and give 3 a different one.','可以。1、2 共用记录，3 单独记录。'):
  t('Possible. Give 2 and 3 the same record and give 1 a different one.','可以。2、3 共用记录，1 单独记录。');
}
checks.forEach(x=>x.onchange=combine);combine();
function budget(){
  const n=+$('block').value;
  $('blockValue').textContent=n;
  $('budget').innerHTML=[0,1].map(i=>'<tr><td>'+(n+i)+t(' bits',' 比特')+'</td><td>'+((n+i)/n).toFixed(4)+'</td><td>'+(i?'100%':'50%')+'</td></tr>').join('');
}
$('block').oninput=budget;budget();
choose('law',i=>{
  const probs=i===0?[.5,.5,0,0]:[.25,.25,.25,.25];
  Array.from($('dist').children).forEach((c,k)=>{
    c.firstElementChild.textContent=100*probs[k]+'%';
    c.lastElementChild.style.height=probs[k]*152+'px';
    c.lastElementChild.style.marginTop=(80-probs[k]*152)+'px';
  });
  $('capOut').textContent=i===0?t('A fixed input conveys 1 − 1 = 0 bits.','固定输入的互信息是 1 − 1 = 0 比特。'):
    t('Equal weights give 2 − 1 = 1 bit.','所选点对等可能时，互信息是 2 − 1 = 1 比特。');
});
reveal();
