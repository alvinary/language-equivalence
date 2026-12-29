import random, sys, collections
import cfg_sat
def earley(rules, start, w):
    """Independent recognizer on the ORIGINAL rules (Aycock-Horspool nullable handling)."""
    nul = set()
    while True:
        new = {A for A, alts in rules.items() if any(all(k=='n' and s in nul for k,s in a) for a in alts)}
        if new == nul: break
        nul = new
    n=len(w); S=[[] for _ in range(n+1)]; seen=[set() for _ in range(n+1)]
    wait=[collections.defaultdict(list) for _ in range(n+1)]
    def add(i,it):
        if it not in seen[i]: seen[i].add(it); S[i].append(it)
    for x in range(len(rules[start])): add(0,(start,x,0,0))
    for i in range(n+1):
        p=0
        while p < len(S[i]):
            A,x,d,o = S[i][p]; p+=1
            a=rules[A][x]
            if d < len(a):
                k,s=a[d]
                if k=='n':
                    wait[i][s].append((A,x,d,o))
                    for y in range(len(rules[s])): add(i,(s,y,0,i))
                    if s in nul: add(i,(A,x,d+1,o))
                elif i<n and w[i]==s: add(i+1,(A,x,d+1,o))
            else:
                for B,y,e,q in list(wait[o][A]): add(i,(B,y,e+1,q))
    return any(A==start and o==0 and d==len(rules[A][x]) for A,x,d,o in S[n])

def min_len(rules):
    m={A:10**9 for A in rules}
    while True:
        ch=False
        for A,alts in rules.items():
            for a in alts:
                v=sum(1 if k=='t' else m[s] for k,s in a)
                if v<m[A]: m[A]=v; ch=True
        if not ch: return m
def sample(rules,start,n,rng,m):
    """random sentence of length <= n (not uniform)"""
    cost=lambda a: sum(1 if k=='t' else m[s] for k,s in a)
    out=[]; stack=[('n',start)]; need=m[start]; steps=0
    while stack:
        k,s=stack.pop()
        if k=='t': out.append(s); need-=1; continue
        need-=m[s]; steps+=1
        fit=[a for a in rules[s] if len(out)+need+cost(a)<=n]
        if not fit: return None
        if steps>60: c=min(map(cost,fit)); fit=[a for a in fit if cost(a)==c]
        if steps>400: return None
        a=rng.choice(fit); need+=cost(a); stack.extend(reversed(a))
    return ''.join(out)

def renamed(rules,start,seed=1):
    rng=random.Random(seed); names=list(rules); new=names[:]; rng.shuffle(new)
    ren={a:'R_%s'%b for a,b in zip(names,new)}
    out={}
    order=names[:]; rng.shuffle(order)
    for A in order:
        alts=[[(k,ren[s] if k=='n' else s) for k,s in a] for a in rules[A]]; rng.shuffle(alts); out[ren[A]]=alts
    return out,ren[start]
def right_recursive(rules,start):
    """X -> X a | b   becomes   X -> b T ;  T -> a T | eps   (language preserving)"""
    out={}; count=0
    for A,alts in rules.items():
        rec=[a[1:] for a in alts if a and a[0]==('n',A)]
        base=[a for a in alts if not (a and a[0]==('n',A))]
        if not rec: out[A]=alts; continue
        T='T_'+A; count+=1
        out[A]=[b+[('n',T)] for b in base]
        out[T]=[r+[('n',T)] for r in rec if r]+[[]]
    return out,start,count
def mutant(rules,start,seed):
    rng=random.Random(seed)
    c=[(A,i) for A,al in rules.items() if len(al)>1 for i in range(len(al))]
    A,i=rng.choice(c)
    out={X:[list(a) for a in al] for X,al in rules.items()}
    gone=out[A].pop(i)
    return out,start,f'{A} loses alternative {i} ({len(gone)} symbols)'
