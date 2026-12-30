from collections import Counter
from fractions import Fraction as Q
from itertools import product
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

total=Q(0)
for n in range(8):
    good=[]
    for w in product(range(2),repeat=n):
        z=(1,0,0,1)
        for i in w:
            z=mul(z,[(1,1,1,2),(2,1,1,1)][i])
        a,b,c,d=z
        t=sum(x*x for x in z)
        u=a*b+c*d
        diff=500**2-1-t*t-5*u*u
        if diff>0 and diff**2>20*t*t*u*u:
            good.append(''.join(map(str,w)))
    total+=Q(len(good),2**n)
    print(n,good)
assert total==Q(13,4)
print("active sum",total)
for n in range(3,6):
    N=2**n
    Q0=n*N*N
    P=16*Q0
    z=[]
    for i in range(Q0):
        x=P+8*i
        # P/N*g_n(i/Q0) on an integer denominator
        g=-Q(i,Q0)+sum(Q(2**j*i//Q0,n*2**j) for j in range(1,n+1))
        y=int(Q(x*x,P)+Q(P,N)*g)
        if i: assert y-z[-1][1]>=11
        z.append((x,y))
    sites=set()
    ties=0
    for l in range(n*N):
        u=16*l
        row=set()
        for x,y in z:
            r=x-u
            v=(2*(P*y-r*r)+P)//(2*P)
            e=P*(v-y)+r*r
            assert abs(2*e)<=P
            ties+=int(2*abs(e)==P)
            end=16*r+(-1 if e>0 else 1)
            assert 8*P<end<32*P
            assert abs(256*P*(v-y)+end**2)<128*P
            row.add(v)
        assert len(row)<=70*N
        sites.update((u,v) for v in row)
    count=len(sites)+len(z)
    assert count<=71*Q0
    assert Q(n*N*Q0,16*P*count)>=Q(1,18176*N)
    print("grid",n,"targets",Q0,"all",count,"requests",n*N*Q0,"ties",ties)

