"""Real grammars -> cfg_sat.py format. Each token becomes one private-use character."""
import re, subprocess, sys, json, xml.etree.ElementTree as ET
OUT='/home/claude/bench/g/'
def write(name, rules, start):
    """rules: list of (lhs,[symbols]); a symbol is a nonterminal iff it is some lhs."""
    nts={l for l,_ in rules}; toks={}
    def enc(s):
        if s in nts: return 'N_'+re.sub(r'\W','_',s)
        if s not in toks: toks[s]=chr(0xE000+len(toks))
        return "'%s'"%toks[s]
    by={}
    for l,r in rules: by.setdefault(l,[]).append(' '.join(enc(s) for s in r))
    order=[start]+[l for l in by if l!=start]
    with open(OUT+name+'.cfg','w',encoding='utf-8') as f:
        for l in order:
            for a in by[l]: f.write(f'N_{re.sub(chr(92)+"W","_",l)} -> {a}\n')
    json.dump(toks,open(OUT+name+'.tokens.json','w'))
    print(name,'nonterminals',len(by),'rules',len(rules),'terminals',len(toks))
def bison(name, path):
    subprocess.run(['bison','--xml='+name+'.xml','-o',name+'.tab.c',path],check=True,stderr=subprocess.DEVNULL)
    g=ET.parse(name+'.xml').getroot().find('grammar')
    rules=[(r.findtext('lhs'),[s.text for s in r.find('rhs').findall('symbol')]) for r in g.find('rules')]
    start=rules[0][1][0]                      # rule 0 is $accept -> start $end
    write(name,rules[1:],start)
bison('ansic','ansic.jison')
bison('postgres','../src/pg/src/backend/parser/gram.y')
# SQLite (lemon -g): expand A|B token classes into separate rules
rules=[]
for line in open('sqlite.lemon.txt'):
    m=re.match(r'^(\w+) ::=(.*)\.\s*$',line)
    if not m: continue
    alts=[[]]
    for s in m[2].split(): alts=[a+[t] for a in alts for t in s.split('|')]
    rules+=[(m[1],a) for a in alts]
write('sqlite',list(dict.fromkeys((l,tuple(r)) for l,r in rules)),'input')
sys.path.insert(0,'plylib')
from pycparser import c_parser
p=c_parser.CParser(lex_optimize=False,yacc_optimize=False,yacc_debug=False)
rules=[]
for pr in p.cparser.productions[1:]:
    l,r=pr.str.split(' -> ')
    rules.append((l,[] if r=='<empty>' else r.split()))
write('c99',rules,'translation_unit_or_empty')
