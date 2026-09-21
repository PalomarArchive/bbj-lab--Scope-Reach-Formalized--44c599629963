#!/usr/bin/env python3
"""Validate v0.4 plus Palomar structured people and the local metadata invariants."""
import json, pathlib, re
import yaml, jsonschema
root=pathlib.Path(__file__).resolve().parents[1]
data=yaml.safe_load((root/'formalization.yaml').read_text())
schema=json.loads((root/'scripts/formalization-v0.4.schema.json').read_text())
# Palomar accepts structured people even though upstream v0.4 still lists names only.
# https://github.com/PalomarRegistry/PalomarSubmission/blob/3561d237dcc4b28482558ad28a64d767d7cc8615/scripts/submission_contract.py
person_schema={
 'oneOf': [
  {'type':'string','minLength':1},
  {'type':'object','required':['name'],'properties':{
   'name':{'type':'string','minLength':1},
   'orcid':{'type':'string','pattern':r'^(?:[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]|https://orcid\.org/[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]/?)$'}
  }}
 ]
}
for key in ['authors','responsible_maintainers']:
 schema['properties']['project']['properties'][key]['items']=person_schema
schema['properties']['sources']['items']['properties']['authors']['items']=person_schema
jsonschema.validate(data,schema)
people=data['project']['authors']+data['project']['responsible_maintainers']
for source in data.get('sources',[]):
 people+=source.get('authors',[])
for person in people:
 if isinstance(person,dict) and 'orcid' in person:
  identifier=person['orcid'].removeprefix('https://orcid.org/').removesuffix('/')
  digits=identifier.replace('-','')
  total=0
  for digit in digits[:15]: total=(total+int(digit))*2
  check=(12-total%11)%11
  assert digits[-1]==('X' if check==10 else str(check)),f'Invalid ORCID check digit: {identifier}'
assert data['project']['license']=='Apache-2.0'
assert data['project']['responsible_maintainers']==[{'name':'Michael C. Burkhart','orcid':'0000-0002-2772-5840'}]
assert len(data['project']['authors'])==6
assert data['status']['sorry_count']==data['status']['sorry_in_definitions']==0
assert set(data['status']['axioms']) <= {'propext','Classical.choice','Quot.sound'}
config=json.loads((root/'comparator.json').read_text())
assert config['challenge_module']=='Challenge' and config['solution_module']=='Solution'
assert len(config['theorem_names'])==10 and len(set(config['theorem_names']))==10
assert set(config['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert not config['definition_names']
for item in data['alignment']['statements']:
 assert item['lean'] in config['theorem_names'],item
manifest=json.loads((root/'lake-manifest.json').read_text())
for package in manifest['packages']:
 assert package['type']=='git'
 assert re.fullmatch(r'[0-9a-f]{40}',package['rev'])
 assert package['url'].startswith('https://github.com/')
assert (root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
challenge=(root/'Challenge.lean').read_text()
assert len(challenge.encode())<=32768 and len(challenge.splitlines())<=300
assert re.findall(r'^import (.*)$',challenge,re.M)==['Mathlib']
print('PASS: v0.4 metadata with Palomar structured-person support, maintainer ORCID checksum, author credits, theorem configuration, pinned dependencies, and Challenge limits.')
