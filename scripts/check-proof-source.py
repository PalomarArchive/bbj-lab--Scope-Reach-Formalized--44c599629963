#!/usr/bin/env python3
"""Reject proof holes/custom axioms in the development and unexpected audited axioms."""
import json,pathlib,re
root=pathlib.Path(__file__).resolve().parents[1]
def uncomment(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s[i:i+2]=='/-': depth+=1;i+=2
  elif depth and s[i:i+2]=='-/': depth-=1;i+=2
  elif depth: i+=1
  elif s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  else: out.append(s[i]);i+=1
 return ''.join(out)
for p in [root/'Solution.lean',*sorted((root/'ScoRe').glob('*.lean'))]:
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',uncomment(p.read_text())),p
cfg=json.loads((root/'comparator.json').read_text())
log=(root/'.lake/axiom-audit.log').read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log)
assert {n for n,_ in rows}==set(cfg['theorem_names'])
for name,axioms in rows:
 assert set(filter(None,(a.strip() for a in axioms.split(','))))<=set(cfg['permitted_axioms']),(name,axioms)
print('PASS: no proof holes or forbidden declarations; all ten results use only permitted axioms.')
