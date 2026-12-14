"""Upper bound for triangular lattice site animals via exact initial counts."""
import json
from itertools import combinations

RADIUS = 3
CUTOFF = 11
ORIGIN = (0, 0)
STEPS = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]


def plus(u,v):
    return u[0]+v[0], u[1]+v[1]


def norm(u):
    x,y=u
    return max(abs(x),abs(y),abs(x+y))


def canonical(points):
    images=[]
    for _ in range(6):
        images.append(tuple(sorted(points)))
        images.append(tuple(sorted((y,x) for x,y in points)))
        points=[(-y,x+y) for x,y in points]
    return min(images)


def transitions():
    # Each tuple lists the states of the components after deleting the root.
    ids={():0}
    states=[()]
    rows=[]
    for state in states:
        block=set(state)
        available=[u for u in STEPS if u not in block]
        if available and len(available)<6:
            first=next(i for i,v in enumerate(STEPS) if v in block and STEPS[(i+1)%6] not in block)
            available=[u for u in STEPS[first+1:]+STEPS[:first+1] if u not in block]
        terms=[]
        for k in range(1,4):
            for reps in combinations(available,k):
                if any(plus(u,d) in reps for u in reps for d in STEPS):
                    continue
                term=[]
                for u in reps:
                    banned=block | {ORIGIN} | set(available[:available.index(u)])
                    for w in reps:
                        if w!=u:
                            banned.add(w)
                            banned.update(plus(w,d) for d in STEPS)
                    if u in banned:
                        raise ArithmeticError("forbidden representative")
                    rel=[(x-u[0],y-u[1]) for x,y in banned]
                    child=canonical([v for v in rel if norm(v)<=RADIUS])
                    if child not in ids:
                        ids[child]=len(states)
                        states.append(child)
                    term.append(ids[child])
                terms.append(tuple(term))
        rows.append(terms)
    return states,rows


def exact_counts(states):
    # Parallel counters. Bit i in a word denotes state i.
    m=len(states)
    full=(1<<m)-1
    points=[(x,y) for x in range(-CUTOFF,CUTOFF+1)
                  for y in range(-CUTOFF,CUTOFF+1) if norm((x,y))<=CUTOFF]
    bits={p:1<<i for i,p in enumerate(points)}
    adj={bits[p]:sum(bits.get(plus(p,d),0) for d in STEPS) for p in points}
    allowed=dict.fromkeys(bits.values(),full)
    for i,state in enumerate(states):
        for p in state:
            allowed[bits[p]] &= ~(1<<i)
    counters=[[] for _ in range(CUTOFF+1)]

    def visit(size,frontier,seen,valid):
        planes=counters[size]
        carry=valid
        j=0
        while carry:
            if j==len(planes):
                planes.append(carry)
                break
            carry,planes[j]=carry & planes[j], carry ^ planes[j]
            j+=1
        if size==CUTOFF:
            return
        while frontier:
            u=frontier & -frontier
            frontier ^= u
            child=valid & allowed[u]
            if child:
                visit(size+1,frontier | (adj[u] & ~seen),seen | adj[u],child)
    root=bits[ORIGIN]
    visit(1,adj[root],root | adj[root],full)
    return [[sum(((word>>i)&1)<<j for j,word in enumerate(planes))
             for planes in counters] for i in range(m)]


def coefficients(counts,rows):
    # Coefficients in the full product containing one factor per representative.
    K=CUTOFF
    def times(a,b):
        return [sum(a[i]*b[j-i] for i in range(1,j)) for j in range(K+1)]
    excess=[]
    for exact,terms in zip(counts,rows):
        total=[0]*(K+1)
        total[1]=1
        for term in terms:
            poly=counts[term[0]]
            for t in term[1:]:
                poly=times(poly,counts[t])
            for i in range(K):
                total[i+1]+=poly[i]
        diff=[a-b for a,b in zip(total,exact)]
        if min(diff)<0:
            raise ArithmeticError("negative correction")
        excess.append(diff)
    return excess


def evaluate(rows,counts,excess,num,den,limit=4000):
    # x = den/num. Unit = 1/scale. Upward round each complete row.
    scale=num**CUTOFF
    def value(poly):
        return sum(c*den**i*num**(CUTOFF-i) for i,c in enumerate(poly))
    initial=list(map(value,counts))
    Y=initial
    cost=list(map(value,excess))
    z=scale*scale
    div=z*num
    ops=[([t[0] for t in row if len(t)==1],
          [t for t in row if len(t)==2],
          [t for t in row if len(t)==3]) for row in rows]
    for step in range(limit):
        result=[]
        for (one,two,three),loss in zip(ops,cost):
            acc=scale
            for i in one:
                acc+=Y[i]
            acc*=scale
            for i,j in two:
                acc+=Y[i]*Y[j]
            acc*=scale
            for i,j,k in three:
                acc+=Y[i]*Y[j]*Y[k]
            result.append((acc*den+div-1)//div-loss)
        if result==Y:
            if any(y < start for y,start in zip(Y,initial)):
                raise ArithmeticError("initial polynomial exceeds certificate")
            return step
        if result[0]>100*scale:
            break
        Y=result
    return None

if __name__=='__main__':
    states,rows=transitions()
    counts=exact_counts(states)
    excess=coefficients(counts,rows)
    if len(states)!=2196 or sum(map(len,rows))!=6939:
        raise ArithmeticError("unexpected state graph")
    if counts[0][1:9]!=[1,6,33,176,930,4884,25564,133512]:
        raise ArithmeticError("rooted animal count mismatch")
    if evaluate(rows,counts,excess,283,50) is None:
        raise ArithmeticError("no supersolution")
    print(json.dumps({"interval":["4.8049","283/50"]}))
