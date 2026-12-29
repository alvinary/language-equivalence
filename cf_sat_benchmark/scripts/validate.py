import random, sys, time
from lib import *
for name in ['ansic','c99','sqlite']:
    rules,start=cfg_sat.read(f'../g/{name}.cfg'); G=cfg_sat.Grammar(rules,start)
    var=right_recursive(rules,start)[:2]; V=cfg_sat.Grammar(*var)
    chars=sorted(G.alphabet); m=min_len(rules); rng=random.Random(7)
    words=set()
    while len(words)<300:
        w=sample(rules,start,rng.randint(1,16),rng,m)
        if w:
            words.add(w)
            u=list(w); p=rng.randrange(len(u)); op=rng.randrange(3)
            if op==0: u[p]=rng.choice(chars)
            elif op==1: del u[p]
            else: u.insert(p,rng.choice(chars))
            if 0<len(u)<=16: words.add(''.join(u))
    for label,gr,(r,s) in [('original',G,(rules,start)),('right-rec',V,var)]:
        e=cfg_sat.Encoding(chars,[gr,gr],[(False,True),(True,False)])
        bad=pos=neg=0
        for n in range(1,17):
            e.grow()
            for w in [w for w in words if len(w)==n]:
                truth=earley(rules,start,w)
                assert truth==earley(r,s,w), ('variant differs',name,w)
                fix=[e.v('In',i,c) for i,c in enumerate(w)]
                sup=e.s.solve(assumptions=fix+[e.start(0)])
                fwd_no=e.s.solve(assumptions=fix+[-e.start(1)])
                bad+= (sup!=truth)+(fwd_no!=(not truth)); pos+=truth; neg+=not truth
        print(f'{name:7} {label:9} members={pos} non-members={neg} disagreements={bad}',flush=True)
