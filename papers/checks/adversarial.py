"""Finite falsification tests for decimal suffixes, using Python 3.9+.

Run with python adversarial.py. No input or third-party packages are needed.
Digits in tuples are in time order, least significant first. All arithmetic
is exact. These tests check finite identities, not the asymptotic theorem.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import lcm, prod


def value(digits):
    return sum(d * 10**i for i, d in enumerate(digits))


def path(p, y, digits):
    inv = pow(10, -1, p)
    states = [y]
    for d in digits:
        y = (y + d) * inv % p
        states.append(y)
    return states


@lru_cache(None)
def survivors(p, digits):
    """Map a surviving initial state to its final state by direct simulation."""
    out = {}
    for y in range(p):
        states = path(p, y, digits)
        if 0 not in states:
            out[y] = states[-1]
    assert len(set(out.values())) == len(out)
    return out


def endpoint_pairs(p, left, gap, right):
    middle = survivors(p, gap)
    right_starts = survivors(p, right)
    return [(a, middle[a]) for a in survivors(p, left).values()
            if a in middle and middle[a] in right_starts]


def check_crt(primes, flank, width):
    modulus = prod(primes)
    assert 10**width <= modulus < 10**(width + 1)
    digits = range(10)
    counts = Counter()
    for left, right in product(product(digits, repeat=flank), repeat=2):
        counts["flank_pairs"] += 1
        capacity = prod(len(survivors(p, left)) * len(survivors(p, right))
                        for p in primes)
        decoded = {}
        feasible = 0
        for gap in product(digits, repeat=width):
            counts["full_words"] += 1
            pairs = [endpoint_pairs(p, left, gap, right) for p in primes]
            if not all(pairs):
                continue
            feasible += 1
            counts["feasible_gaps"] += 1
            counts["feasible_padded_gaps"] += int(gap[-1] == 0)
            u = value(gap)
            for p, choices in zip(primes, pairs):
                for a, b in choices:
                    assert (10**width * b - a - u) % p == 0, (p, a, gap, b)
            for code in product(*pairs):
                assert code not in decoded, (primes, left, right, code, gap, decoded[code])
                decoded[code] = gap
        assert feasible <= len(decoded) <= capacity
        counts["surviving_endpoint_codes"] += len(decoded)
    assert counts["full_words"] == 10**(2 * flank + width)
    assert counts["feasible_padded_gaps"] > 0
    print(f"CRT {primes}, flank={flank}, gap={width}", dict(counts))


def check_visits(word, p, counts):
    n = len(word)
    traces = [path(p, y, word) for y in range(p)]
    counts["initial_state_paths"] += p
    prefix = [value(word[:t]) % p for t in range(n + 1)]
    alive = set(range(p))
    sizes, ends, zeros = [], [], []
    for t in range(n + 1):
        states = [trace[t] for trace in traces]
        assert len(set(states)) == p
        y = states.index(0)
        zeros.append(y)
        alive.discard(y)
        assert alive == {a for a in range(p) if (-a) % p not in prefix[:t+1]}
        sizes.append(len(alive))
        ends.append({states[a] for a in alive})
        assert 0 not in ends[-1] and len(ends[-1]) == sizes[-1]
        if t:
            assert sizes[t-1] - sizes[t] in (0, 1)
    # Integer multiples of 1/scale avoid any tolerance in the harmonic sum.
    scale = lcm(*range(1, p + 1))
    budget = sum(p * (scale // r) for r in range(1, p + 1))
    for shift in range(1, n + 1):
        cost = 0
        charged = set()
        for w in range(n - shift + 1):
            t = w + shift
            trace = traces[zeros[t]]
            hit = 0 not in trace[:w+1]
            target = (-value(word[w:t])) % p in ends[w]
            absent = prefix[t] not in prefix[:w+1]
            assert hit == target == absent, (word, p, w, t)
            counts["terminal_tests"] += 1
            if not hit:
                continue
            counts["terminal_hits"] += 1
            previous = [u for u in range(w + 1, t) if trace[u] == 0]
            if previous:
                assert sizes[t] == sizes[t-1]
                if word[t-1] == 0:
                    counts["unguarded_repeats"] += 1
                    continue
                counts["guarded_repeats"] += 1
                for u in previous:
                    short = value(word[u:t])
                    assert 0 < short < 10**shift and short % p == 0, (word, p, w, u, t)
                    counts["positive_divisibility_checks"] += 1
            else:
                r = sizes[t-1]
                assert sizes[t] == r - 1 and sizes[w] >= r > 0
                assert r not in charged and word[t-1] != 0
                charged.add(r)
                cost += p * (scale // sizes[w])
                counts["first_visits"] += 1
        assert cost <= sum(p * (scale // r) for r in charged) <= budget
        counts["fixed_shift_budgets"] += 1


def negative_controls():
    # One extra digit permits distinct, fully surviving gaps with the same code.
    primes, flank = (3, 7), (0,)
    gaps = ((0, 0), (1, 2))
    assert value(gaps[1]) - value(gaps[0]) == prod(primes)
    codes = [set(product(*(endpoint_pairs(p, flank, g, flank) for p in primes)))
             for g in gaps]
    common = codes[0] & codes[1]
    assert common
    print("Without the CRT cap, gaps 00 and 21 share a surviving code", min(common))
    # The same offset hits zero at u=2 and t=3 after surviving through w=1.
    word = (0, 1, 0)
    states = path(7, 4, word)
    assert 0 not in states[:2] and states[2:] == [0, 0] and value(word[2:]) == 0
    print("Without the final-digit guard, the repeated word has value 0", states)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions by running without -O or -OO")
    check_crt((3, 7), 2, 1)
    check_crt((7, 17), 1, 2)
    primes = (3, 7, 11, 13, 17, 19, 23)
    counts = Counter()
    for word in product(range(10), repeat=4):
        counts["words"] += 1
        for p in primes:
            check_visits(word, p, counts)
    assert counts["words"] == 10**4 and counts["terminal_tests"] == 10**5 * len(primes)
    assert counts["terminal_hits"] == (
        counts["first_visits"] + counts["guarded_repeats"] + counts["unguarded_repeats"])
    assert counts["guarded_repeats"] > 0 and counts["unguarded_repeats"] > 0
    print("Visits", primes, dict(counts))
    negative_controls()
    print("PASS: finite checks and both negative controls")


if __name__ == "__main__":
    main()
