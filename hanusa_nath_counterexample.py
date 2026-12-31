#!/usr/bin/env python3
"""Counterexamples to Hanusa-Nath Conjectures 1.1 (Even) and 1.2 (Odd) on
self-conjugate t-core partitions (arXiv:1201.6629v2, JNT 133 (2013) 751-768).

  Even conjecture: sc_{2t+2}(n) > sc_{2t}(n) for n >= 20 and 6 <= 2t <= 2*floor(n/4) - 4.
    Counterexample: n = 40, 2t = 10:  sc_10(40) = sc_12(40) = 16.

  Odd conjecture: sc_{2t+3}(n) > sc_{2t+1}(n) for n >= 56 and 9 <= 2t+1 <= n - 17.
    Counterexample: n = 57, 2t+1 = 39: sc_39(57) = sc_41(57) = 163.
    (More generally, for every odd n >= 57, s = n-18 gives sc_{s+2}(n) = sc_s(n),
     because sc(16) = sc(18) = 5 and sc_s(n) = sc(n) - sc(n-s) for s > n/2.)

Two independent methods are used: (1) brute-force enumeration of all self-conjugate
partitions via their distinct odd diagonal-hook lengths, with explicit Young-diagram
hook lengths; (2) the Olsson/Garvan-Kim-Stanton generating function.
"""
from math import comb

# ---------- method 1: brute force over self-conjugate partitions ----------
def distinct_odd_parts(n):
    res = []
    def rec(rem, mx, cur):
        if rem == 0:
            res.append(tuple(cur)); return
        p = min(mx, rem if rem % 2 == 1 else rem - 1)
        while p >= 1:
            rec(rem - p, p - 2, cur + [p]); p -= 2
    rec(n, n if n % 2 == 1 else n - 1, [])
    return res

def sc_partition_from_hooks(hooks):
    d = len(hooks); a = [(h - 1) // 2 for h in hooks]
    rows = [a[i] + (i + 1) for i in range(d)]
    for i in range(d + 1, a[0] + 2):
        rows.append(sum(1 for j in range(d) if a[j] + (j + 1) >= i))
    return rows

def conjugate(rows):
    return [sum(1 for r in rows if r > j) for j in range(rows[0])] if rows else []

def hook_lengths(rows):
    cols = conjugate(rows); hs = []
    for i, r in enumerate(rows):
        for j in range(r):
            hs.append((r - j) + (cols[j] - i) - 1)
    return hs

def sc_bruteforce(t, n):
    cnt = 0
    for hk in distinct_odd_parts(n):
        rows = sc_partition_from_hooks(hk)
        assert conjugate(rows) == rows
        if all(h % t != 0 for h in hook_lengths(rows)):
            cnt += 1
    return cnt

# ---------- method 2: generating function ----------
def poly_mul(A, B, N):
    C = [0] * (N + 1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B[:N + 1 - i]):
                if b: C[i + j] += a * b
    return C

def mul_factor_pow(A, e, power, sign, N):
    B = [0] * (N + 1)
    for k in range(N // e + 1):
        if power >= 0:
            c = comb(power, k) * (sign ** k) if k <= power else 0
        else:
            c = ((-1) ** k) * comb(-power + k - 1, k) * (sign ** k)
        if c: B[k * e] = c
    return poly_mul(A, B, N)

def sc_gf(t, N):
    A = [0] * (N + 1); A[0] = 1
    if t % 2 == 0:
        for n in range(1, N // (2 * t) + 1):
            A = mul_factor_pow(A, 2 * t * n, t // 2, -1, N)
        for n in range(1, (N + 1) // 2 + 1):
            A = mul_factor_pow(A, 2 * n - 1, 1, 1, N)
    else:
        for n in range(1, N // (2 * t) + 1):
            A = mul_factor_pow(A, 2 * t * n, (t - 1) // 2, -1, N)
        for n in range(1, (N + 1) // 2 + 1):
            A = mul_factor_pow(A, 2 * n - 1, 1, 1, N)
            A = mul_factor_pow(A, t * (2 * n - 1), -1, 1, N)
    return A

if __name__ == "__main__":
    print("=== Even counterexample: n=40, t=5 (2t=10) ===")
    print("range check: n>=20:", 40 >= 20, "| 6 <= 2t <= 2*floor(n/4)-4:", 6 <= 10 <= 2 * (40 // 4) - 4)
    print("brute force  sc_10(40), sc_12(40):", sc_bruteforce(10, 40), sc_bruteforce(12, 40))
    print("generating fn sc_10(40), sc_12(40):", sc_gf(10, 40)[40], sc_gf(12, 40)[40])
    print("conjecture would require sc_10(40) < sc_12(40):", sc_bruteforce(10, 40) < sc_bruteforce(12, 40))
    print()
    print("=== Odd counterexample: n=57, t=19 (2t+1=39) ===")
    print("range check: n>=56:", 57 >= 56, "| 9 <= 2t+1 <= n-17:", 9 <= 39 <= 57 - 17)
    print("brute force  sc_39(57), sc_41(57):", sc_bruteforce(39, 57), sc_bruteforce(41, 57))
    print("generating fn sc_39(57), sc_41(57):", sc_gf(39, 57)[57], sc_gf(41, 57)[57])
    print("conjecture would require sc_39(57) < sc_41(57):", sc_bruteforce(39, 57) < sc_bruteforce(41, 57))
