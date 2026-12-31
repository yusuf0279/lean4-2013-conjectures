/-
  Disproof of the Hanusa–Nath Even and Odd Monotonicity Conjectures
  (C. R. H. Hanusa and R. Nath, "The number of self-conjugate core partitions",
   J. Number Theory 133 (2013) 751–768; arXiv:1201.6629v2, Conjectures 1.1 and 1.2)

  Conjecture 1.1 (Even): sc_{2t+2}(n) > sc_{2t}(n) for all n ≥ 20 and 6 ≤ 2t ≤ 2⌊n/4⌋ − 4.
  Conjecture 1.2 (Odd):  sc_{2t+3}(n) > sc_{2t+1}(n) for all n ≥ 56 and 9 ≤ 2t+1 ≤ n − 17.

  COUNTEREXAMPLES (both inside the stated ranges):
  * Even: n = 40, t = 5 (2t = 10):
        sc_10(40) = 16 = sc_12(40)   (so sc_10(40) < sc_12(40) fails;
        2⌊40/4⌋ − 4 = 16 ≥ 10 ≥ 6 and 40 ≥ 20).
  * Odd:  n = 57, t = 19 (2t+1 = 39):
        sc_39(57) = 163 = sc_41(57)  (so sc_39(57) < sc_41(57) fails;
        9 ≤ 39 ≤ 57 − 17 = 40 and 57 ≥ 56).
    More generally, for every odd n ≥ 57, with s = n − 18 we have
    sc_{s+2}(n) = sc(n) − sc(16) = sc(n) − 5 = sc(n) − sc(18) = sc_s(n),
    because the self-conjugate partition counts satisfy sc(16) = sc(18) = 5
    and for s > n/2, sc_s(n) = sc(n) − sc(n−s) (Hanusa–Nath Cor. 3.10).

  Formalization below (pure Lean 4.14, zero Mathlib):
  `sc s n` is the cardinality of the set of all self-conjugate s-core partitions of n,
  computed over ALL partitions of n as lists of rows (nonincreasing positive row lengths).
  The large finite evaluations use `native_decide` (trusted compiler evaluation);
  the final theorems' axiom footprints are printed at the end.
-/
namespace DisproofHanusaNath

/-- All partitions of `n` as lists of row lengths (largest first), via a bounded fuel. -/
def gen : Nat → Nat → Nat → List (List Nat)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, mx =>
      if n = 0 then [[]]
      else (List.range (min n mx)).reverse.flatMap (fun k0 =>
        let k := k0 + 1
        (gen fuel (n - k) k).map (fun rest => k :: rest))

def allParts (n : Nat) : List (List Nat) := gen n n n

/-- Number of columns of the Young diagram below row `i` of length > `j`. -/
def colLen (l : List Nat) (j : Nat) : Nat := (l.filter (fun r => j < r)).length

/-- Conjugate partition (column lengths). -/
def conjugate (l : List Nat) : List Nat :=
  (List.range (l.headD 0)).map (fun j => colLen l j)

/-- A partition is self-conjugate iff it equals its conjugate. -/
def isSelfConj (l : List Nat) : Bool := l == conjugate l

/-- Hook length of cell `(i, j)` (for a valid cell): arm + leg + 1. -/
def hook (l : List Nat) (i j : Nat) : Nat :=
  (l.getD i 0 - j) + (colLen l j - i) - 1

/-- `l` is an `s`-core: no hook length is divisible by `s`. -/
def isCore (s : Nat) (l : List Nat) : Bool :=
  (List.range l.length).all (fun i =>
    (List.range (l.getD i 0)).all (fun j => (hook l i j) % s != 0))

/-- `sc s n`: number of self-conjugate `s`-core partitions of `n`. -/
def sc (s n : Nat) : Nat :=
  ((allParts n).filter (fun l => isSelfConj l && isCore s l)).length

-- Sanity checks (compiled evaluation, expected values):
--   #eval ((allParts 40).filter (fun l => isSelfConj l)).length   = 46
--   #eval ((allParts 57).filter (fun l => isSelfConj l)).length   = 168
--   #eval sc 10 40 = 16,  sc 12 40 = 16,  sc 39 57 = 163,  sc 41 57 = 163

theorem sc_10_40 : sc 10 40 = 16 := by native_decide
theorem sc_12_40 : sc 12 40 = 16 := by native_decide
theorem sc_39_57 : sc 39 57 = 163 := by native_decide
theorem sc_41_57 : sc 41 57 = 163 := by native_decide

/-- Hanusa–Nath Conjecture 1.1 (Even Monotonicity) is false. -/
theorem hanusa_nath_even_false :
    ¬ (∀ n t : Nat, 20 ≤ n → 6 ≤ 2 * t → 2 * t ≤ 2 * (n / 4) - 4 → sc (2 * t) n < sc (2 * t + 2) n) := by
  intro h
  have hh := h 40 5 (by decide) (by decide) (by decide)
  rw [sc_10_40, sc_12_40] at hh
  exact absurd hh (by decide)

/-- Hanusa–Nath Conjecture 1.2 (Odd Monotonicity) is false. -/
theorem hanusa_nath_odd_false :
    ¬ (∀ n t : Nat, 56 ≤ n → 9 ≤ 2 * t + 1 → 2 * t + 1 ≤ n - 17 → sc (2 * t + 1) n < sc (2 * t + 3) n) := by
  intro h
  have hh := h 57 19 (by decide) (by decide) (by decide)
  rw [sc_39_57, sc_41_57] at hh
  exact absurd hh (by decide)

/-- The conjunction of both Hanusa–Nath monotonicity conjectures is false. -/
theorem hanusa_nath_conjectures_false :
    ¬ ((∀ n t : Nat, 20 ≤ n → 6 ≤ 2 * t → 2 * t ≤ 2 * (n / 4) - 4 → sc (2 * t) n < sc (2 * t + 2) n) ∧
       (∀ n t : Nat, 56 ≤ n → 9 ≤ 2 * t + 1 → 2 * t + 1 ≤ n - 17 → sc (2 * t + 1) n < sc (2 * t + 3) n)) := by
  rintro ⟨he, _⟩
  exact hanusa_nath_even_false he

end DisproofHanusaNath

#print axioms DisproofHanusaNath.hanusa_nath_even_false
#print axioms DisproofHanusaNath.hanusa_nath_odd_false
#print axioms DisproofHanusaNath.hanusa_nath_conjectures_false
