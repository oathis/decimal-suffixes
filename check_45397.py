"""Reproduce the two elementary checks and the decimal suffix sieve.
Python 3.10+ with NumPy. Run normally or with --small (standard library only).
No data files or network needed. All inequalities use integers.
"""
from fractions import Fraction
from math import gcd, isqrt, prod
import sys


def check(ok):
    if not ok:
        raise ArithmeticError("A verification failed")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def small():
    check(sum(gcd(a, 21) == 1 for a in range(16, 26)) == 7)
    for m in (2, 3):
        k = 6**m
        avg = 10**m * prod(Fraction(p-1, p) for p in range(3, k+2)
                           if p != 5 and prime(p))
        check(avg > k)
        print("A", m, "floor", int(avg))
    check(188**4 * 5**15 > 1268**4 * 3**15)
    states = [0]
    counts = []
    for i in range(5):
        states = [x+d*10**i for x in states for d in range(10)
                  if prime(x+d*10**i)]
        counts.append(sum(x >= 10**i for x in states))
    weight = sum(6 if x <= 23 else 2 for x in states)
    check(counts == [4, 11, 45, 148, 417])
    check(len(states) == 625 and weight == 1278)
    check(weight * 10000**4 < 4 * 45397**4)
    check(all(c * 10000**i <= 4 * 45397**i for i, c in enumerate(counts)))
    print("P(1..5)", counts, "weight", weight)


def rows():
    import numpy as np
    q = prod((3, 7, 11, 13, 17, 19, 23))
    valid = np.gcd(np.arange(q, dtype=np.int64), q) == 1
    check(q == 22309287 and int(valid.sum()) == 9123840)
    a = valid.astype(np.int64)
    # At exit from iteration i, a[x] equals F_(21-i)(x * 10^(-i) mod q).
    for i in reversed(range(21)):
        if i == 0:
            old = a[(10*np.arange(q, dtype=np.int64)) % q]
            check(int(old[valid].min()) > 0)
        check(10 * int(a.max()) < 2**63)
        b = a.copy()
        for d in range(1, 10):
            shift = d * pow(10, i, q) % q
            check(0 < shift < q)
            b[:-shift] += a[shift:]
            b[-shift:] += a[:shift]
        b[~valid] = 0
        a = b
        j = 21-i
        check(int(a.max()) * 10000**j <= 2 * 45397**j)
    check(10000*int(a.max()) < 2**63 and 45397*int(old.max()) < 2**63)
    low = int((10000*a - 45395*old)[valid].min())
    high = int((45397*old - 10000*a)[valid].min())
    check(low >= 0 and high >= 0)
    check(not np.any(old[~valid]) and not np.any(a[~valid]))
    print("max F20, max F21", int(old.max()), int(a.max()))
    print("minimum slacks on units", low, high)


if __name__ == "__main__":
    small()
    if "--small" not in sys.argv:
        rows()
    print("PASS")
