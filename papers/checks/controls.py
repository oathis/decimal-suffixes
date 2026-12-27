"""Exact checks of finite instances of the two probabilistic negative controls.
This is not an asymptotic proof. No simulation, external packages, or floats.
"""
from fractions import Fraction as F

def require(b):
    if not b:
        raise ArithmeticError('control failed')

def pi(a):
    return F(1,(a+1)*(a+2))

def reset(a):
    return F(2,a+3)

def zero(n):
    return F(1,n+1)

def main():
    # At every finite cutoff what remains in the tail equals 1/(a+1).
    rest = F(1)
    for a in range(2001):
        require(rest==zero(a))
        require(pi(a)*(1-reset(a))==pi(a+1))
        rest -= pi(a)
    pairs=0
    for j in range(1,301):
        no_reset=F(1)
        for r in range(1,81):
            no_reset *= 1-reset(j+r-1)
            # The above is for a point age j. Conditioning on a zero run
            # gives a mixture over ages >=j and therefore more persistence.
            cond=zero(j+r)/zero(j)
            require(no_reset<=cond)
            require(1-cond==F(r,j+r+1))
            pairs+=1
    require(pi(0)*reset(0)==F(1,3))
    # An illustration for rational v, not the unspecified v in the proof.
    v=F(1,1000)
    r=2
    j0=4000
    require(F(r,j0+r+1)+F(1,10**(2*r))<v)
    ell=10000
    require(100*(ell-r-j0+1)>ell)
    # A different, simpler obstruction: mixing a constant zero process
    # with a uniform iid process leaves a permanent atom.
    k=10
    ell=1000
    require((F(1,2)+F(1,2*10**ell))**k>F(1,2**k))
    require(zero(ell)**k > F(1,10**31) > F(1,10**(3*ell//4)))
    print("Markov balance and telescoping through age",a)
    print("conditional run bounds",pairs,"P(11)",pi(0)*reset(0))
    print("illustration: v=1/1000, ell=10000, at least 5999 low variance starts on the zero word")
    print("ell=1000 k=10: untrimmed mass at zero exceeds 10^-31 vs target 10^-750")
    # Dropping predictability or picking a future-dependent offset can
    # replace two valid mean-one bounds by an invalid bound of two.
    x,y=(0,2),(2,0)
    require(sum(x)==sum(y)==2)
    require(sum(map(max,x,y))==4)
    print("future-chosen offset: fixed means 1, 1; selected mean 2")
    print("PASS finite probabilistic controls")
if __name__=='__main__':
    main()
