"""MATEX TS42 (Harish Thotli, 2026): segments from 1+2^a to 1+2^b with exactly two exceptional
valuations (valuation != 2) whose exceptional steps are separated by r <= RMAX valuation-two steps.

Reduction (see the preprint, Section on two exceptional steps): with h = (number of valuation-two
steps before the first exceptional step) + 1, the segment belongs to one of

  F1  a = 2h-1, first valuation 1, r = 0:
        h even:  3^(h+1) + 5 = 2^n                       (E1)
        h odd :  3^(h+1) + 7 = 2^q (1 + 2^b), q >= 3       (E2)
  F2  a = 2h, h even, first valuation 3, v2(h) = 2r + B - 1:
        B = 1:   3^X + (2^(2r+2) - 3^(r+1)) = 2^n          X = h + r + 1
        B = 2:   3^X + (2^(2r+3) - 3^(r+1)) = 2^q (1 + 2^b)
  F3  a = 2h, h odd >= 3, first valuation 4, v2(h-1) = 2r + B:
        B = 1:   3^X + (2^(2r+3) - 3^(r+2)) = 2^n
        B = 2:   3^X + (2^(2r+4) - 3^(r+2)) = 2^q (1 + 2^b)

Each equation 3^X + D = 2^n is solved completely: (i) exhaustive search for X <= M or n <= N;
(ii) if X > M and n > N, X is fixed modulo 2^(N-2) by 3^X = -D (mod 2^N) and n modulo 2*3^(M-1)
by 2^n = D (mod 3^M); a prime p for which these residues are incompatible modulo p excludes the
case. Equations 3^X + D = 2^q (1+2^b) are reduced to the first kind for q < Q and treated the
same way for q >= Q. The script prints, for every excluded residue class, the prime that excludes it.

Usage: python3 -I ts42_two_exceptions.py [RMAX]      (default RMAX = 7)
"""
import math, sys, time

# ---------- arithmetic helpers ----------
def isprime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def ordmod(a, p):
    o = p - 1
    for q in factor(p - 1):
        while o % q == 0 and pow(a, o // q, p) == 1: o //= q
    return o

PMAX = 1_500_000
PRIMES = [p for p in range(5, PMAX, 2) if isprime(p)]
ORD = {p: (ordmod(3, p), ordmod(2, p)) for p in PRIMES}

def dlog3_mod2k(t, N):
    t %= 2 ** N
    if t % 8 not in (1, 3): return None
    m = 0 if t % 8 == 1 else 1
    for k in range(4, N + 1):
        if pow(3, m, 2 ** k) != t % 2 ** k: m += 2 ** (k - 3)
        if pow(3, m, 2 ** k) != t % 2 ** k: return None
    return m % 2 ** (N - 2)

def dlog2_mod3k(t, M):
    t %= 3 ** M
    if t % 3 == 0: return None
    n = 0 if t % 3 == 1 else 1
    for k in range(2, M + 1):
        step = 2 * 3 ** (k - 2)
        for j in range(3):
            if pow(2, n + j * step, 3 ** k) == t % 3 ** k: n += j * step; break
        else: return None
    return n % (2 * 3 ** (M - 1))

# ---------- 3^X + D = 2^n ----------
def pillai(D, N, M, maxcost):
    """Returns (solutions, certificate). certificate is None if the proof failed."""
    sols = set()
    for m in range(M + 1):
        v = 3 ** m + D
        if v > 0 and v & (v - 1) == 0: sols.add((m, v.bit_length() - 1))
    for n in range(N + 1):
        v = 2 ** n - D
        if v >= 1:
            mm = 0
            while 3 ** mm < v: mm += 1
            if 3 ** mm == v: sols.add((mm, n))
    if D % 3 == 0: return sorted(sols), "3 | D"
    per2, per3 = 2 ** (N - 2), 2 * 3 ** (M - 1)
    r, s = dlog3_mod2k(-D, N), dlog2_mod3k(D, M)
    if r is None or s is None: return sorted(sols), "no 2-adic or 3-adic class"
    for p in PRIMES:
        o3, o2 = ORD[p]; g3, g2 = math.gcd(o3, per2), math.gcd(o2, per3)
        if (o3 // g3) * (o2 // g2) > maxcost: continue
        pw = {pow(2, n, p) for n in range(s % g2, o2, g2)}
        if not any((pow(3, m, p) + D) % p in pw for m in range(r % g3, o3, g3)):
            return sorted(sols), f"class X={r} mod 2^{N-2}, n={s} mod 2*3^{M-1} excluded by p={p}"
    return sorted(sols), None

# ---------- 3^X + C = 2^q (1 + 2^b), b >= 1 ----------
def three_var(C, Q, MA, MP, maxcost):
    sols, cert = set(), []
    for q0 in range(Q):
        s, c = pillai(C - 2 ** q0, max(24, Q + 8), MP, maxcost)
        if c is None: return sorted(sols), None
        cert.append(f"q={q0}: {c}")
        for m, n in s:
            if n >= q0 + 1: sols.add((m, q0, n - q0))
    for m in range(max(MA, MP) + 1):
        v = 3 ** m + C
        if v > 0:
            q = (v & -v).bit_length() - 1; o = v >> q
            if o > 1 and (o - 1) & (o - 2) == 0: sols.add((m, q, (o - 1).bit_length() - 1))
    per2, mod3, per3 = 2 ** (Q - 2), 3 ** MA, 2 * 3 ** (MA - 1)
    r = dlog3_mod2k(-C, Q)
    if r is None: cert.append("q>=Q: no 2-adic class"); return sorted(sols), cert
    good = [p for p in PRIMES
            if (ORD[p][0] // math.gcd(ORD[p][0], per2)) * (ORD[p][1] // math.gcd(ORD[p][1], per3)) ** 2 <= maxcost]
    pre = {}
    for p in good:
        o3, o2 = ORD[p]; g3, g2 = math.gcd(o3, per2), math.gcd(o2, per3)
        pre[p] = (g2, o2, {(pow(3, m, p) + C) % p for m in range(r % g3, o3, g3)})
    killers = {}
    for sq in range(per3):
        u = (C * pow(pow(2, sq, mod3), -1, mod3) - 1) % mod3
        sb = dlog2_mod3k(u, MA)
        if sb is None: continue
        for p in good:
            g2, o2, lhs = pre[p]
            if not any(pow(2, q, p) * (1 + pow(2, b, p)) % p in lhs
                       for q in range(sq % g2, o2, g2) for b in range(sb % g2, o2, g2)):
                killers[p] = killers.get(p, 0) + 1; break
        else:
            return sorted(sols), None
    cert.append(f"q>=Q={Q}, X>={MA}: all (q,b) classes mod 2*3^{MA-1} excluded; primes used {dict(sorted(killers.items()))}")
    return sorted(sols), cert

# ---------- main ----------
def main(RMAX):
    t0 = time.time(); ok_all = True
    print(f"primes below {PMAX}: {len(PRIMES)}")
    # F1
    s, c = pillai(5, 24, 12, 100000)
    print("E1  3^m + 5 = 2^n:", s, "|", c); ok_all &= c is not None
    s, c = three_var(7, 24, 12, 14, 200000)
    print("E2  3^m + 7 = 2^q(1+2^b):", s, "| proved" if c else "| FAILED"); ok_all &= c is not None
    for r in range(RMAX + 1):
        fam = [("F2,B=1", 'P', 2 ** (2 * r + 2) - 3 ** (r + 1)), ("F2,B=2", 'T', 2 ** (2 * r + 3) - 3 ** (r + 1)),
               ("F3,B=1", 'P', 2 ** (2 * r + 3) - 3 ** (r + 2)), ("F3,B=2", 'T', 2 ** (2 * r + 4) - 3 ** (r + 2))]
        for name, kind, D in fam:
            if kind == 'P':
                s, c = pillai(D, 2 * r + 24, r + 12, 100000)
                h = [X - r - 1 for X, n in s]
            else:
                s, c = three_var(D, 2 * r + 24, 12, r + 14, 200000)
                h = [X - r - 1 for X, q, b in s]
            ok_all &= c is not None
            print(f"r={r} {name} D={D}: solutions {s} -> h = {h} |",
                  ("proved: " + (c if isinstance(c, str) else c[-1])) if c else "FAILED",
                  f"[{time.time()-t0:.0f}s]")
    print("ALL PROVED" if ok_all else "SOME CASE FAILED")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
