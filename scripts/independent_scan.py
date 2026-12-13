"""Independent re-implementation (MATEX TS40 review, 13 Dec 2026).
Scans x0 = 2^a + 1, 1 <= a <= AMAX, records returns to 1 + 2^b with at most M
exceptional valuations (v2(3x+1) != 2), and searches 3^h 2^A + 4 = 2^p (1+2^b).
Usage: python3 -I independent_scan.py [AMAX] [M]"""
import sys
def syr(x):
    y = 3*x + 1; v = 0
    while y % 2 == 0: y //= 2; v += 1
    return y, v
def is_pow2(z): return z > 0 and z & (z-1) == 0
def scan(Amax, M):
    found = {m: [] for m in range(M+1)}
    for a in range(1, Amax+1):
        x = 2**a + 1; e = 0; n = 0
        while True:
            x, v = syr(x); n += 1
            if v != 2: e += 1
            if e > M or x == 1: break
            if is_pow2(x-1): found[e].append((a, (x-1).bit_length()-1, n))
    return found
if __name__ == "__main__":
    Amax = int(sys.argv[1]) if len(sys.argv) > 1 else 8192
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    for m, v in scan(Amax, M).items(): print(f"exactly {m} exceptions: {len(v)} returns {v}")
    sol = []
    for h in range(1, 401):
        for A in range(1, 401):
            L = 3**h * 2**A + 4; p = (L & -L).bit_length()-1; q = L >> p
            if p != 2 and q > 2 and is_pow2(q-1): sol.append((h, A, p, (q-1).bit_length()-1))
    print("solutions (h,A,p,b) with 1<=h,A<=400:", sol)
