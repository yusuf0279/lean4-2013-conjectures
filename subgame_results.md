# Additive 3-move subtraction games — verification + linear-regime wall formula
Problem: OpenProblems MATH-CO-COMB-0189 / arXiv:2601.18715, arXiv:2603.10414.
Move set S(m,δ) = {m, m+δ, 2m+δ}; d = δ mod 2m;
p(m,δ) = 3m + 2δ − d if d ≤ m, else m(m + 2δ + d)/gcd(m,d).

## Computational verification (C++: subgame_verify.cpp)
Checked pure periodicity v_wall(x+p)=v_wall(x) from x=0 and the sink–wall duality
  v_wall(x) = sigma(v_sink(p − ((m+δ+x) mod p))),  sigma = (0 2)(1)(3),
for every 1 ≤ m ≤ 300, 1 ≤ δ ≤ 600 (180,000 parameter pairs, max N = 630,301):
  failures: 0 periodicity, 0 duality.
Earlier Python check: all 1 ≤ m ≤ 40, 1 ≤ δ ≤ 80 (3,200 pairs): 0 failures.
Published verification range in the source was m ≤ 9, δ ≤ 19.

## Closed form for the wall nimber in the linear regime (d ≤ m)
Write δ = 2km + d with k ≥ 0, 0 ≤ d ≤ m (δ ≥ 1). Then p = (4k+3)m + d and
v_wall(x) is purely periodic with period p, the period being the block word
  (0^m 1^m)^{k+1} (2^m 3^m)^k 2^m 3^d.
Equivalently, for 0 ≤ x < p:
  x < 2m(k+1):              floor(x/m) mod 2   (0 or 1)
  2m(k+1) ≤ x < 2m(2k+1):   2 + floor((x − 2m(k+1))/m) mod 2  (2 or 3)
  2m(2k+1) ≤ x < p:         2 for x < 2m(2k+1)+m, else 3.
Check: for all 1 ≤ m ≤ 8, 0 ≤ k ≤ 3, 0 ≤ d ≤ m, the formula matches the mex recurrence.
