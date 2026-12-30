"""Independent interval check of the carry example and exact overlap rate in chapter 14."""
from fractions import Fraction as Q
from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache

N = 70
def natural(y):
    # 2 atanh((y-1)/(y+1)) for 1 <= y <= 2
    x = (y-1)/(y+1)
    t = x
    s = Q(0)
    for i in range(N):
        s += 2*t/(2*i+1)
        t *= x*x
    return s,s+2*t/((2*N+1)*(1-x*x))

lo,hi = natural(Q(2))
@lru_cache(None)
def binary(n):
    a = n.bit_length()-1
    l,h = natural(Q(n,2**a))
    return a+l/hi,a+h/lo

def dec(x):
    with localcontext() as c:
        c.prec = 39
        return Decimal(x.numerator)/Decimal(x.denominator)

def show(name,l,h):
    print(name,dec(l),dec(h))

def run(length):
    # exact labels, no hidden-carrier filtering
    paths = {((),0):1}
    for _ in range(length):
        nxt = Counter()
        for (labels,carry),mass in paths.items():
            for i,w in enumerate([61,1,1,1]):
                label = (carry+(i==1),int(i==3))
                nxt[labels+(label,),int(i==2)] += mass*w
        paths = nxt
    return Counter(paths.values())

L = Q(4) - Q(61,128)*binary(61)[1]
U = Q(4) - Q(61,128)*binary(61)[0]
# H = 1 + H(61,1,1,1 /64)/2 = 4 - 61 log2(61)/128
show('H(p)',L,U)
scale = 61*Q(127,128)**2
low = sum(Q(n,128**n)*binary(n)[0] for n in range(2,22))
high = sum(Q(n,128**n)*binary(n)[1] for n in range(2,22))
high += Q(22**2,128**22)/(1-Q(4,128))
show('loss',scale*low,scale*high)
a,b = L-scale*high,U-scale*low
show('rate',a,b)
assert Q('1.1661646289908281') < a <= b < Q('1.1661646289908282')
show('dim',a/Q('.300001'),b/Q('.299999'))
assert Q('3.88720247') < a/Q('.300001') and b/Q('.299999') < Q('3.88722839')
# Brute force runs compared to the conditional entropy loss summed over all positions
with localcontext() as c:
    c.prec = 53
    log = lambda n: Decimal(n).ln()/Decimal(2).ln()
    for n in range(1,10):
        masses = run(n)
        assert sum(i*j for i,j in masses.items()) == 64**n
        raw = Decimal(6*n)-sum(i*j*log(i) for i,j in masses.items())/Decimal(64**n)
        loss = Decimal(n)*(6-61*log(61)/64)-raw
        from_step = Decimal(0)
        for t in range(1,n+1):
            for m in range(1,t):
                free = Decimal(1) if m+1 == t else Decimal(63)/64
                from_step += free*61*((m+1)*log(m+1)-m*log(m))/Decimal(64**(m+1))
        print('run',n,'loss',loss,'residual',abs(from_step-loss))
        assert abs(from_step-loss) < Decimal('1e-48')

