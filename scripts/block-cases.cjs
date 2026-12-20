// Deterministic, duplicate-free block samples for stress.py
const test=new Set();
let seed=7925337;
function rand(n){seed=(1664525*seed+1013904223)>>>0;return Math.floor(seed/4294967296*n)}
function pick(l){return l[rand(l.length)]}
const beginnings=['',' ', '  ', '   ', '    ', '\t', ' \t','> ', '> ', '- ', '1. ', '2. ', ' >', '-\t', '> > ', '> - ', '- > '];
const leaves=['a','b','hello','- a','- b','-','-', '2.','2. next','*','> > q','> b','>','> a','>','>', '## test','~~~','~~~txt','~~~','<div>','</div>','<w-x>','[a]: b','---','===','--','- - -','    b','    q','    ','  ','','', '', '    bar', ' a', '\t\tcode'];
for(let i=0;i<5000;i++) {
 let d='',n=2+rand(6);
 for(let j=0;j<n;j++) d+=(rand(3)===0?'':pick(beginnings))+pick(leaves)+'\n';
 test.add(d)
}
process.stdout.write(JSON.stringify(Array.from(test)));
