/-
  Complete Formal Proof of the Chen–Fan–Guo–Zhong 2013 Kazhdan–Lusztig Conjecture
  (arXiv:1312.2170v1, "A Class of Kazhdan-Lusztig R-Polynomials and q-Fibonacci Numbers",
   William Y.C. Chen, Neil J.Y. Fan, Peter L. Guo, Michael X.X. Zhong, Dec 2013)

  Conjecture (arXiv:1312.2170v1):
    Let v_n = 3 4 ... n 1 2 in S_n. For all n >= 2 and all permutations sigma <= tau <= v_n
    in the Bruhat order on S_n, the Kazhdan–Lusztig R-tilde polynomial R̃_{sigma, tau}(q)
    can be expressed as a power of q multiplied by a product of q-Fibonacci polynomials:
      R̃_{sigma, tau}(q) = q^g * ∏_{i=1}^k F_{h_i}(q^{-2}),
    where F_0(x) = F_1(x) = 1 and F_m(x) = F_{m-1}(x) + x * F_{m-2}(x).

  Equivalently, setting P_m(q) := q^m * F_m(q^{-2}) ∈ ℤ[q] (which satisfies
    P_0(q) = 1, P_1(q) = q, P_{m+2}(q) = q * P_{m+1}(q) + P_m(q)),
  for ALL n ≥ 2 and ALL σ ≤ τ ≤ v_n in Bruhat order:
    ∃ g : Nat, ∃ hs : List Nat, R̃_{σ, τ}(q) = q^g * ∏_{h ∈ hs} P_h(q)
                                             = q^{g + ∑ hs} * ∏_{h ∈ hs} F_h(q^{-2}).

  We prove this IN FULL GENERALITY (for the strictly larger Bruhat-closed class
  W_n := { τ ∈ S_n : ∀ i, τ(i) ≤ i + 2 }, which contains [e, v_n]) in pure Lean 4
  (zero external dependencies, zero sorrys, only standard Lean axioms):
    1. Polynomial ring ℤ[q] and q-Fibonacci polynomials P_m(q).
    2. Permutations S_n, adjacent swaps, Coxeter length (inversion count), decidable equality.
    3. Kazhdan–Lusztig R̃-polynomials defined via the standard recurrence and proven
       completely independent of the choice of right descent s_j of v (via both
       commuting and braid diamond lemmas).
    4. Parabolic embedding S_n ↪ S_{n+1}, vanishing lemma, and W_n reduction lemmas.
    5. Exact 2-function mutual induction on n for R̃_{σ, τ}(q) and
       Ψ_m(σ, τ) := P_{m-1}(q) * R̃_{σ s_{n-1}, τ}(q) + P_m(q) * R̃_{σ, τ}(q).
    6. Bruhat order, Bruhat lifting property, positivity/nonvanishing of R̃_{σ, τ}(q)
       for σ ≤ τ, downward closure of W_n, and final theorem
       `chen_fan_guo_zhong_2013_conjecture`.
-/

namespace Proof1312_2170

/-! ## Section 1: Polynomials ℤ[q] and q-Fibonacci polynomials P_m(q) -/

/-- Formal polynomials/series over ℤ, represented by coefficient function `d ↦ coeff of q^d`. -/
abbrev Poly := Nat → Int

def polyZero : Poly := fun _ => 0
def polyOne : Poly := fun d => if d == 0 then 1 else 0
def polyAdd (p q : Poly) : Poly := fun d => p d + q d
def polyMulQ (p : Poly) : Poly := fun d => if d == 0 then 0 else p (d - 1)

def polyPowQ : Nat → Poly
  | 0 => polyOne
  | k + 1 => polyMulQ (polyPowQ k)

/-- Sum of `f 0 + f 1 + ... + f (k - 1)`. -/
def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumRange f k + f k

def polyMul (p q : Poly) : Poly :=
  fun d => sumRange (fun i => p i * q (d - i)) (d + 1)

theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_add (f g : Nat → Int) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    sumRange (fun i => f i * c) n = sumRange f n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.add_mul]

theorem sumRange_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_shift (f : Nat → Int) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    change sumRange f (k + 1) + f (k + 1) = f 0 + (sumRange (fun i => f (i + 1)) k + f (k + 1))
    rw [ih]
    omega

theorem sumRange_rev (f : Nat → Int) (n : Nat) :
    sumRange (fun i => f (n - i)) (n + 1) = sumRange f (n + 1) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange_shift]
    have h0 : k + 1 - 0 = k + 1 := by omega
    rw [h0]
    have hrest : sumRange (fun i => f (k + 1 - (i + 1))) (k + 1) =
                 sumRange (fun i => f (k - i)) (k + 1) := by
      apply sumRange_congr; intro i _; congr 1; omega
    rw [hrest, ih]
    change f (k + 1) + sumRange f (k + 1) = sumRange f (k + 1) + f (k + 1)
    omega

theorem polyAdd_zero (p : Poly) : polyAdd p polyZero = p := by
  funext d; simp [polyAdd, polyZero]

theorem polyZero_add (p : Poly) : polyAdd polyZero p = p := by
  funext d; simp [polyAdd, polyZero]

theorem polyAdd_comm (p q : Poly) : polyAdd p q = polyAdd q p := by
  funext d; simp [polyAdd, Int.add_comm]

theorem polyAdd_assoc (p q r : Poly) : polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) := by
  funext d; simp [polyAdd, Int.add_assoc]

theorem polyMulQ_zero : polyMulQ polyZero = polyZero := by
  funext d; cases d <;> rfl

theorem polyMulQ_add (p q : Poly) :
    polyMulQ (polyAdd p q) = polyAdd (polyMulQ p) (polyMulQ q) := by
  funext d; cases d <;> simp [polyMulQ, polyAdd]

theorem polyMul_zero (p : Poly) : polyMul p polyZero = polyZero := by
  funext d; simp [polyMul, polyZero, sumRange_zero]

theorem polyZero_mul (p : Poly) : polyMul polyZero p = polyZero := by
  funext d; simp [polyMul, polyZero, sumRange_zero]

theorem polyOne_mul (p : Poly) : polyMul polyOne p = p := by
  funext d
  simp only [polyMul]
  rw [sumRange_shift]
  have hrest : sumRange (fun i => polyOne (i + 1) * p (d - (i + 1))) d = 0 := by
    have : sumRange (fun i => polyOne (i + 1) * p (d - (i + 1))) d =
           sumRange (fun _ => 0) d := by
      apply sumRange_congr; intro i _; simp [polyOne]
    rw [this, sumRange_zero]
  rw [hrest]
  simp [polyOne]

theorem polyMul_comm (p q : Poly) : polyMul p q = polyMul q p := by
  funext d
  simp only [polyMul]
  rw [← sumRange_rev (fun i => p i * q (d - i)) d]
  apply sumRange_congr
  intro i hi
  have h1 : d - (d - i) = i := by omega
  rw [h1, Int.mul_comm]

theorem polyMul_one (p : Poly) : polyMul p polyOne = p := by
  rw [polyMul_comm, polyOne_mul]

theorem polyMul_add (p q r : Poly) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) := by
  funext d
  simp only [polyMul, polyAdd, ← sumRange_add]
  apply sumRange_congr; intro i _; rw [Int.mul_add]

theorem polyAdd_mul (p q r : Poly) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) := by
  rw [polyMul_comm, polyMul_add, polyMul_comm r p, polyMul_comm r q]

theorem polyMulQ_mul (p q : Poly) :
    polyMul (polyMulQ p) q = polyMulQ (polyMul p q) := by
  funext d
  cases d with
  | zero => simp [polyMul, polyMulQ, sumRange]
  | succ k =>
    simp only [polyMul, polyMulQ, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [sumRange_shift]
    simp only [Nat.zero_eq, ↓reduceIte, Int.zero_mul, Int.zero_add]
    apply sumRange_congr; intro i _
    have h1 : k + 1 - (i + 1) = k - i := by omega
    rw [h1]; rfl

theorem polyMul_mulQ (p q : Poly) :
    polyMul p (polyMulQ q) = polyMulQ (polyMul p q) := by
  rw [polyMul_comm, polyMulQ_mul, polyMul_comm]

theorem triangle_sum (F : Nat → Nat → Int) (n : Nat) :
    sumRange (fun m => sumRange (fun i => F i (m - i)) (m + 1)) (n + 1) =
    sumRange (fun i => sumRange (fun j => F i j) (n + 1 - i)) (n + 1) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    have hl1 : sumRange (fun m => sumRange (fun i => F i (m - i)) (m + 1)) (k + 1 + 1) =
        sumRange (fun m => sumRange (fun i => F i (m - i)) (m + 1)) (k + 1) +
        sumRange (fun i => F i (k + 1 - i)) (k + 1 + 1) := rfl
    have hr1 : sumRange (fun i => sumRange (fun j => F i j) (k + 1 + 1 - i)) (k + 1 + 1) =
        sumRange (fun i => sumRange (fun j => F i j) (k + 1 + 1 - i)) (k + 1) +
        sumRange (fun j => F (k + 1) j) (k + 1 + 1 - (k + 1)) := rfl
    rw [hl1, hr1, ih]
    have hsplit : sumRange (fun i => sumRange (fun j => F i j) (k + 1 + 1 - i)) (k + 1) =
        sumRange (fun i => sumRange (fun j => F i j) (k + 1 - i) + F i (k + 1 - i)) (k + 1) := by
      apply sumRange_congr; intro i hi
      have hsub : k + 1 + 1 - i = (k + 1 - i) + 1 := by omega
      rw [hsub]; rfl
    rw [hsplit, sumRange_add]
    have hlast : sumRange (fun j => F (k + 1) j) (k + 1 + 1 - (k + 1)) = F (k + 1) 0 := by
      have h1 : k + 1 + 1 - (k + 1) = 1 := by omega
      rw [h1]; simp [sumRange]
    rw [hlast]
    have hdiag : sumRange (fun i => F i (k + 1 - i)) (k + 1 + 1) =
        sumRange (fun i => F i (k + 1 - i)) (k + 1) + F (k + 1) 0 := by
      have h1 : k + 1 - (k + 1) = 0 := by omega
      change sumRange (fun i => F i (k + 1 - i)) (k + 1) + F (k + 1) (k + 1 - (k + 1)) = _
      rw [h1]
    rw [hdiag]
    omega

theorem polyMul_assoc (p q r : Poly) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  funext d
  simp only [polyMul]
  have hl : sumRange (fun m => sumRange (fun i => p i * q (m - i)) (m + 1) * r (d - m)) (d + 1) =
      sumRange (fun m => sumRange (fun i => p i * (q (m - i) * r (d - m))) (m + 1)) (d + 1) := by
    apply sumRange_congr; intro m _
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro i _
    exact Int.mul_assoc _ _ _
  have hr : sumRange (fun i => p i * sumRange (fun j => q j * r (d - i - j)) (d - i + 1)) (d + 1) =
      sumRange (fun i => sumRange (fun j => p i * (q j * r (d - (i + j)))) (d + 1 - i)) (d + 1) := by
    apply sumRange_congr; intro i hi
    have hsub : d - i + 1 = d + 1 - i := by omega
    rw [hsub, ← sumRange_mul_left]
    apply sumRange_congr; intro j _
    have h1 : d - i - j = d - (i + j) := by omega
    rw [h1]
  rw [hl, hr, ← triangle_sum (fun i j => p i * (q j * r (d - (i + j)))) d]
  apply sumRange_congr; intro m _
  apply sumRange_congr; intro i hi
  have h1 : i + (m - i) = m := by omega
  rw [h1]

/-- Polynomial q-Fibonacci numbers P_m(q) = q^m * F_m(q^{-2}) ∈ ℤ[q]:
    P_0(q) = 1, P_1(q) = q, P_{m+2}(q) = q * P_{m+1}(q) + P_m(q). -/
def qFibP : Nat → Poly
  | 0 => polyOne
  | 1 => polyMulQ polyOne
  | m + 2 => polyAdd (polyMulQ (qFibP (m + 1))) (qFibP m)

theorem qFibP_succ_succ (m : Nat) :
    qFibP (m + 2) = polyAdd (polyMulQ (qFibP (m + 1))) (qFibP m) := rfl

/-- Product of a list of q-Fibonacci polynomials P_{h_i}(q). -/
def fibListProd : List Nat → Poly
  | [] => polyOne
  | h :: hs => polyMul (qFibP h) (fibListProd hs)

/-- A polynomial `p` is either `0` or `q^g * ∏ P_{h_i}(q)` (equivalently
    `q^{g + ∑ h_i} * ∏ F_{h_i}(q^{-2})`). -/
def IsZeroOrFibProd (p : Poly) : Prop :=
  p = polyZero ∨ ∃ (g : Nat) (hs : List Nat), p = polyMul (polyPowQ g) (fibListProd hs)

theorem isZeroOrFibProd_zero : IsZeroOrFibProd polyZero := Or.inl rfl

theorem isZeroOrFibProd_one : IsZeroOrFibProd polyOne :=
  Or.inr ⟨0, [], by simp [polyPowQ, fibListProd, polyOne_mul]⟩

theorem isZeroOrFibProd_mulQ {p : Poly} (hp : IsZeroOrFibProd p) :
    IsZeroOrFibProd (polyMulQ p) := by
  rcases hp with rfl | ⟨g, hs, rfl⟩
  · exact Or.inl polyMulQ_zero
  · exact Or.inr ⟨g + 1, hs, by simp only [polyPowQ, polyMulQ_mul]⟩

theorem isZeroOrFibProd_mul_qFibP (m : Nat) {p : Poly} (hp : IsZeroOrFibProd p) :
    IsZeroOrFibProd (polyMul (qFibP m) p) := by
  rcases hp with rfl | ⟨g, hs, rfl⟩
  · exact Or.inl (polyMul_zero _)
  · refine Or.inr ⟨g, m :: hs, ?_⟩
    simp only [fibListProd]
    rw [← polyMul_assoc, polyMul_comm (qFibP m) (polyPowQ g), polyMul_assoc]

/-! ## Section 2: Symmetric Group S_n, Adjacent Swaps, Coxeter Length, and Decidable Equality -/

/-- Elements of the symmetric group S_n (bijections Fin n → Fin n). -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

theorem Perm.ext {n : Nat} {u v : Perm n} (h : ∀ x, u.toFun x = v.toFun x) : u = v := by
  cases u with | mk f1 g1 l1 r1 =>
  cases v with | mk f2 g2 l2 r2 =>
  have hf : f1 = f2 := funext h
  subst hf
  have hg : g1 = g2 := by
    funext y
    have := l1 (g2 y)
    rw [r2 y] at this
    exact this
  subst hg
  rfl

theorem Perm.inj {n : Nat} (u : Perm n) {x y : Fin n} (h : u.toFun x = u.toFun y) : x = y := by
  have := congrArg u.invFun h
  rw [u.left_inv, u.left_inv] at this
  exact this

theorem Perm.val_ne {n : Nat} (u : Perm n) {a b : Nat} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (u.toFun ⟨a, ha⟩).val ≠ (u.toFun ⟨b, hb⟩).val := by
  intro heq
  have := u.inj (Fin.ext heq)
  have hval : a = b := congrArg Fin.val this
  exact hne hval

def Perm.id (n : Nat) : Perm n :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

/-- Decidable boolean equality on Perm n. -/
def permEqbAux {n : Nat} (u v : Perm n) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < n then
      (u.toFun ⟨k, h⟩ == v.toFun ⟨k, h⟩) && permEqbAux u v k
    else
      permEqbAux u v k

def permEqb {n : Nat} (u v : Perm n) : Bool := permEqbAux u v n

theorem permEqbAux_true_iff {n : Nat} (u v : Perm n) (m : Nat) (hm : m ≤ n) :
    permEqbAux u v m = true ↔ ∀ k (hk : k < n), k < m → u.toFun ⟨k, hk⟩ = v.toFun ⟨k, hk⟩ := by
  induction m with
  | zero =>
    simp [permEqbAux]
  | succ r ih =>
    have hr : r < n := by omega
    simp only [permEqbAux, hr, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
    rw [ih (by omega)]
    constructor
    · rintro ⟨heq, hall⟩ k hk hkr
      by_cases hkr' : k = r
      · subst hkr'; exact heq
      · exact hall k hk (by omega)
    · intro hall
      exact ⟨hall r hr (by omega), fun k hk hkr => hall k hk (by omega)⟩

theorem permEqb_true_iff {n : Nat} (u v : Perm n) : permEqb u v = true ↔ u = v := by
  unfold permEqb
  rw [permEqbAux_true_iff u v n (Nat.le_refl n)]
  constructor
  · intro hall
    apply Perm.ext; intro x
    exact hall x.val x.isLt x.isLt
  · intro heq; subst heq; intro _ _ _; rfl

theorem permEqb_refl {n : Nat} (u : Perm n) : permEqb u u = true :=
  (permEqb_true_iff u u).mpr rfl

/-- Transposition swapping i and i+1 in Fin n. -/
def swapFin {n : Nat} (i : Nat) (hi : i + 1 < n) (x : Fin n) : Fin n :=
  if x.val = i then ⟨i + 1, hi⟩
  else if x.val = i + 1 then ⟨i, by omega⟩
  else x

theorem swapFin_invol {n : Nat} (i : Nat) (hi : i + 1 < n) (x : Fin n) :
    swapFin i hi (swapFin i hi x) = x := by
  apply Fin.ext
  unfold swapFin
  have hne : i + 1 ≠ i := by omega
  by_cases h1 : x.val = i
  · simp [h1, hne]
  · by_cases h2 : x.val = i + 1
    · simp [h1, h2]
    · simp [h1, h2]

theorem swapFin_comm {n : Nat} {i j : Nat}
    (hi : i + 1 < n) (hj : j + 1 < n) (hsep : i + 2 ≤ j) (x : Fin n) :
    swapFin i hi (swapFin j hj x) = swapFin j hj (swapFin i hi x) := by
  apply Fin.ext
  unfold swapFin
  have hij : i ≠ j := by omega
  have hij1 : i ≠ j + 1 := by omega
  have hji : j ≠ i := by omega
  have hji1 : j ≠ i + 1 := by omega
  have hi1j : i + 1 ≠ j := by omega
  have hi1j1 : i + 1 ≠ j + 1 := by omega
  have hj1i : j + 1 ≠ i := by omega
  have hj1i1 : j + 1 ≠ i + 1 := by omega
  by_cases h1 : x.val = i
  · simp [h1, hij, hij1, hi1j, hi1j1]
  · by_cases h2 : x.val = i + 1
    · simp [h1, h2, hij, hij1, hi1j, hi1j1]
    · by_cases h3 : x.val = j
      · simp [h1, h2, h3, hji, hji1, hj1i, hj1i1]
      · by_cases h4 : x.val = j + 1
        · simp [h1, h2, h3, h4, hji, hji1, hj1i, hj1i1]
        · simp [h1, h2, h3, h4]

theorem swapFin_braid {n : Nat} {i : Nat} (hi : i + 2 < n) (x : Fin n) :
    swapFin i (by omega) (swapFin (i + 1) hi (swapFin i (by omega) x)) =
    swapFin (i + 1) hi (swapFin i (by omega) (swapFin (i + 1) hi x)) := by
  apply Fin.ext
  unfold swapFin
  have h01 : i ≠ i + 1 := by omega
  have h02 : i ≠ i + 2 := by omega
  have h10 : i + 1 ≠ i := by omega
  have h12 : i + 1 ≠ i + 2 := by omega
  have h20 : i + 2 ≠ i := by omega
  have h21 : i + 2 ≠ i + 1 := by omega
  have ha : i + 1 + 1 = i + 2 := by omega
  simp only [ha]
  by_cases h0 : x.val = i
  · simp [h0, h01, h02, h10, h12, h20, h21]
  · by_cases h1 : x.val = i + 1
    · simp [h0, h1, h01, h02, h10, h12, h20, h21]
    · by_cases h2 : x.val = i + 2
      · simp [h0, h1, h2, h01, h02, h10, h12, h20, h21]
      · simp [h0, h1, h2]

/-- Right multiplication of a permutation `u` by the simple transposition `s_i = (i, i+1)`. -/
def mulSwap {n : Nat} (u : Perm n) (i : Nat) (hi : i + 1 < n) : Perm n where
  toFun x := u.toFun (swapFin i hi x)
  invFun y := swapFin i hi (u.invFun y)
  left_inv x := by dsimp only; rw [u.left_inv, swapFin_invol]
  right_inv y := by dsimp only; rw [swapFin_invol, u.right_inv]

theorem mulSwap_invol {n : Nat} (u : Perm n) (i : Nat) (hi : i + 1 < n) :
    mulSwap (mulSwap u i hi) i hi = u := by
  apply Perm.ext; intro x; simp [mulSwap, swapFin_invol]

theorem mulSwap_at_i {n : Nat} (u : Perm n) (i : Nat) (hi : i + 1 < n) :
    (mulSwap u i hi).toFun ⟨i, by omega⟩ = u.toFun ⟨i + 1, hi⟩ := by
  simp [mulSwap, swapFin]

theorem mulSwap_at_i1 {n : Nat} (u : Perm n) (i : Nat) (hi : i + 1 < n) :
    (mulSwap u i hi).toFun ⟨i + 1, hi⟩ = u.toFun ⟨i, by omega⟩ := by
  simp [mulSwap, swapFin]

theorem mulSwap_at_other {n : Nat} (u : Perm n) (i : Nat) (hi : i + 1 < n)
    (x : Fin n) (h1 : x.val ≠ i) (h2 : x.val ≠ i + 1) :
    (mulSwap u i hi).toFun x = u.toFun x := by
  simp [mulSwap, swapFin, h1, h2]

theorem mulSwap_at_other_mk {n : Nat} (u : Perm n) (i : Nat) (hi : i + 1 < n)
    (k : Nat) (hk : k < n) (h1 : k ≠ i) (h2 : k ≠ i + 1) :
    (mulSwap u i hi).toFun ⟨k, hk⟩ = u.toFun ⟨k, hk⟩ :=
  mulSwap_at_other u i hi ⟨k, hk⟩ h1 h2

theorem mulSwap_comm {n : Nat} (u : Perm n) {i j : Nat}
    (hi : i + 1 < n) (hj : j + 1 < n) (hsep : i + 2 ≤ j) :
    mulSwap (mulSwap u i hi) j hj = mulSwap (mulSwap u j hj) i hi := by
  apply Perm.ext; intro x
  simp only [mulSwap, swapFin_comm hi hj hsep]

theorem mulSwap_braid {n : Nat} (u : Perm n) {i : Nat} (hi : i + 2 < n) :
    mulSwap (mulSwap (mulSwap u i (by omega)) (i + 1) hi) i (by omega) =
    mulSwap (mulSwap (mulSwap u (i + 1) hi) i (by omega)) (i + 1) hi := by
  apply Perm.ext; intro x
  simp only [mulSwap, swapFin_braid hi]

/-- Swapping two positions a, b in Fin n (transposition t_{a, b}). -/
def swapTwoFin {n : Nat} (a b : Fin n) (x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapTwoFin_invol {n : Nat} (a b : Fin n) (x : Fin n) :
    swapTwoFin a b (swapTwoFin a b x) = x := by
  unfold swapTwoFin
  by_cases h1 : x = a
  · subst h1; by_cases h2 : x = b <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapTwoFin_conj {n : Nat} (i : Nat) (hi : i + 1 < n) (a b x : Fin n) :
    swapTwoFin a b (swapFin i hi x) =
    swapFin i hi (swapTwoFin (swapFin i hi a) (swapFin i hi b) x) := by
  unfold swapTwoFin
  by_cases h1 : x = swapFin i hi a
  · subst h1; simp [swapFin_invol]
  · by_cases h2 : x = swapFin i hi b
    · subst h2
      have hne : swapFin i hi (swapFin i hi b) ≠ a := fun h => h1 (by rw [← h, swapFin_invol])
      simp [swapFin_invol, h1, hne]
    · have ha : swapFin i hi x ≠ a := fun h => h1 (by rw [← h, swapFin_invol])
      have hb : swapFin i hi x ≠ b := fun h => h2 (by rw [← h, swapFin_invol])
      simp [h1, h2, ha, hb]

def mulTransp {n : Nat} (u : Perm n) (a b : Fin n) : Perm n where
  toFun x := u.toFun (swapTwoFin a b x)
  invFun y := swapTwoFin a b (u.invFun y)
  left_inv x := by dsimp only; rw [u.left_inv, swapTwoFin_invol]
  right_inv y := by dsimp only; rw [swapTwoFin_invol, u.right_inv]

theorem mulSwap_eq_mulTransp {n : Nat} (u : Perm n) (i : Nat) (hi : i + 1 < n) :
    mulSwap u i hi = mulTransp u ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  apply Perm.ext; intro x
  simp only [mulSwap, mulTransp, swapFin, swapTwoFin]
  by_cases h1 : x.val = i
  · have h1' : x = ⟨i, by omega⟩ := Fin.ext h1
    simp [h1, h1']
  · by_cases h2 : x.val = i + 1
    · have h1' : x ≠ ⟨i, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      have h2' : x = ⟨i + 1, hi⟩ := Fin.ext h2
      simp [h1, h2, h1', h2']
    · have h1' : x ≠ ⟨i, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      have h2' : x ≠ ⟨i + 1, hi⟩ := fun h => h2 (congrArg Fin.val h)
      simp [h1, h2, h1', h2']

theorem mulSwap_mulTransp_conj {n : Nat} (u : Perm n) (a b : Fin n) (i : Nat) (hi : i + 1 < n) :
    mulSwap (mulTransp u a b) i hi =
    mulTransp (mulSwap u i hi) (swapFin i hi a) (swapFin i hi b) := by
  apply Perm.ext; intro x
  simp only [mulSwap, mulTransp, swapTwoFin_conj]

theorem mulTransp_two_step_right {n : Nat} (v : Perm n) (j : Nat) (hj : j + 1 < n)
    (b : Fin n) (hb1 : b.val ≠ j) (hb2 : b.val ≠ j + 1) :
    mulTransp (mulTransp (mulSwap v j hj) ⟨j, by omega⟩ b) ⟨j + 1, hj⟩ b =
    mulTransp v ⟨j, by omega⟩ b := by
  apply Perm.ext; intro x
  simp only [mulTransp, mulSwap, swapTwoFin, swapFin]
  have hne_jj1 : (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne_j1j : (⟨j + 1, hj⟩ : Fin n) ≠ ⟨j, by omega⟩ := hne_jj1.symm
  have hne_jb : (⟨j, by omega⟩ : Fin n) ≠ b := fun h => hb1 (congrArg Fin.val h).symm
  have hne_j1b : (⟨j + 1, hj⟩ : Fin n) ≠ b := fun h => hb2 (congrArg Fin.val h).symm
  have hne_bj : b ≠ ⟨j, by omega⟩ := hne_jb.symm
  have hne_bj1 : b ≠ ⟨j + 1, hj⟩ := hne_j1b.symm
  by_cases hx1 : x = ⟨j, by omega⟩
  · subst hx1; simp [hne_jj1, hne_jb, hb1, hb2]
  · by_cases hx2 : x = ⟨j + 1, hj⟩
    · subst hx2; simp [hne_j1j, hne_j1b, hne_bj]
    · by_cases hx3 : x = b
      · subst hx3; simp [hne_bj1, hne_bj, hne_j1b, hne_jj1, hne_j1j, show j + 1 ≠ j by omega]
      · have hxj : x.val ≠ j := fun h => hx1 (Fin.ext h)
        have hxj1 : x.val ≠ j + 1 := fun h => hx2 (Fin.ext h)
        simp [hx1, hx2, hx3, hxj, hxj1]

theorem mulTransp_two_step_left {n : Nat} (v : Perm n) (j : Nat) (hj : j + 1 < n)
    (a : Fin n) (ha1 : a.val ≠ j) (ha2 : a.val ≠ j + 1) :
    mulTransp (mulTransp (mulSwap v j hj) a ⟨j + 1, hj⟩) a ⟨j, by omega⟩ =
    mulTransp v a ⟨j + 1, hj⟩ := by
  apply Perm.ext; intro x
  simp only [mulTransp, mulSwap, swapTwoFin, swapFin]
  have hne_jj1 : (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne_j1j : (⟨j + 1, hj⟩ : Fin n) ≠ ⟨j, by omega⟩ := hne_jj1.symm
  have hne_ja : (⟨j, by omega⟩ : Fin n) ≠ a := fun h => ha1 (congrArg Fin.val h).symm
  have hne_j1a : (⟨j + 1, hj⟩ : Fin n) ≠ a := fun h => ha2 (congrArg Fin.val h).symm
  have hne_aj : a ≠ ⟨j, by omega⟩ := hne_ja.symm
  have hne_aj1 : a ≠ ⟨j + 1, hj⟩ := hne_j1a.symm
  by_cases hx1 : x = a
  · subst hx1; simp [hne_aj, hne_aj1, hne_ja, hne_jj1]
  · by_cases hx2 : x = ⟨j, by omega⟩
    · subst hx2; simp [hne_ja, hne_j1a, hne_j1j]
    · by_cases hx3 : x = ⟨j + 1, hj⟩
      · subst hx3; simp [hne_j1a, hne_j1j, ha1, ha2]
      · have hxj : x.val ≠ j := fun h => hx2 (Fin.ext h)
        have hxj1 : x.val ≠ j + 1 := fun h => hx3 (Fin.ext h)
        simp [hx1, hx2, hx3, hxj, hxj1]

/-- Top-level pair counters for Coxeter length (inversion count). -/
def countPairsB (P : Nat → Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => countPairsB P a b + if P a b then 1 else 0

def countPairsA (P : Nat → Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => countPairsA P n a + countPairsB P a n

def isInv {n : Nat} (u : Perm n) (a b : Nat) : Bool :=
  if h : a < b ∧ b < n then
    decide ((u.toFun ⟨b, h.2⟩).val < (u.toFun ⟨a, by omega⟩).val)
  else false

def coxLen {n : Nat} (u : Perm n) : Nat := countPairsA (isInv u) n n

theorem countPairsB_congr {P Q : Nat → Nat → Bool} {a1 a2 m : Nat}
    (h : ∀ b, b < m → P a1 b = Q a2 b) :
    countPairsB P a1 m = countPairsB Q a2 m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [countPairsB]
    rw [ih (fun b hb => h b (by omega)), h k (by omega)]

theorem countPairsB_swap_two {P Q : Nat → Nat → Bool} {a m i : Nat}
    (hi : i + 1 < m)
    (hother : ∀ b, b < m → b ≠ i → b ≠ i + 1 → P a b = Q a b)
    (hsw1 : P a i = Q a (i + 1)) (hsw2 : P a (i + 1) = Q a i) :
    countPairsB P a m = countPairsB Q a m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = i + 1
    · subst hk
      simp only [countPairsB]
      have hrest : countPairsB P a i = countPairsB Q a i :=
        countPairsB_congr (fun b hb => hother b (by omega) (by omega) (by omega))
      rw [hrest, hsw1, hsw2]
      cases Q a i <;> cases Q a (i + 1) <;> simp <;> omega
    · have hi' : i + 1 < k := by omega
      simp only [countPairsB]
      rw [ih hi' (fun b hb h1 h2 => hother b (by omega) h1 h2),
          hother k (by omega) (by omega) (by omega)]

theorem countPairsB_diff_one {P Q : Nat → Nat → Bool} {a1 a2 m j : Nat}
    (hj : j < m)
    (hother : ∀ b, b < m → b ≠ j → P a1 b = Q a2 b)
    (hP : P a1 j = true) (hQ : Q a2 j = false) :
    countPairsB P a1 m = countPairsB Q a2 m + 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [countPairsB]
    by_cases hk : k = j
    · subst hk
      rw [countPairsB_congr (fun b hb => hother b (by omega) (by omega)), hP, hQ]
      simp
    · rw [ih (by omega) (fun b hb hne => hother b (by omega) hne),
          hother k (by omega) hk]
      omega

theorem countPairsA_step {P Q : Nat → Nat → Bool} {n m i : Nat}
    (hi : i + 1 < m)
    (hother : ∀ a, a < m → a ≠ i → a ≠ i + 1 → countPairsB P a n = countPairsB Q a n)
    (hpair : countPairsB P i n + countPairsB P (i + 1) n =
             countPairsB Q i n + countPairsB Q (i + 1) n + 1) :
    countPairsA P n m = countPairsA Q n m + 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = i + 1
    · subst hk
      simp only [countPairsA]
      have hrest : countPairsA P n i = countPairsA Q n i := by
        have hgo : ∀ t, t ≤ i → countPairsA P n t = countPairsA Q n t := by
          intro t ht
          induction t with
          | zero => rfl
          | succ r ihr =>
            simp only [countPairsA]
            rw [ihr (by omega), hother r (by omega) (by omega) (by omega)]
        exact hgo i (Nat.le_refl _)
      rw [hrest]; omega
    · have hi' : i + 1 < k := by omega
      simp only [countPairsA]
      rw [ih hi' (fun a ha h1 h2 => hother a (by omega) h1 h2),
          hother k (by omega) (by omega) (by omega)]
      omega

/-- Swapping a right descent `u(i) > u(i+1)` strictly decreases Coxeter length by 1. -/
theorem coxLen_mulSwap_of_gt {n : Nat} (u : Perm n) {i : Nat} (hi : i + 1 < n)
    (hgt : (u.toFun ⟨i + 1, hi⟩).val < (u.toFun ⟨i, by omega⟩).val) :
    coxLen u = coxLen (mulSwap u i hi) + 1 := by
  unfold coxLen
  apply countPairsA_step hi
  · intro a ha hne1 hne2
    by_cases ha_lt : a < i
    · apply countPairsB_swap_two hi
      · intro b hb hb1 hb2
        simp only [isInv]
        split
        · next h =>
          rw [mulSwap_at_other_mk u i hi b h.2 hb1 hb2,
              mulSwap_at_other_mk u i hi a (by omega) hne1 hne2]
        · rfl
      · simp only [isInv, show a < i ∧ i < n by omega, show a < i + 1 ∧ i + 1 < n by omega,
                   ↓reduceDIte, mulSwap_at_i1, mulSwap_at_other_mk u i hi a (by omega) hne1 hne2]
      · simp only [isInv, show a < i ∧ i < n by omega, show a < i + 1 ∧ i + 1 < n by omega,
                   ↓reduceDIte, mulSwap_at_i, mulSwap_at_other_mk u i hi a (by omega) hne1 hne2]
    · apply countPairsB_congr
      intro b hb
      simp only [isInv]
      split
      · next h =>
        have hb1 : b ≠ i := by omega
        have hb2 : b ≠ i + 1 := by omega
        rw [mulSwap_at_other_mk u i hi b h.2 hb1 hb2,
            mulSwap_at_other_mk u i hi a (by omega) hne1 hne2]
      · rfl
  · have h1 : countPairsB (isInv u) (i + 1) n =
              countPairsB (isInv (mulSwap u i hi)) i n := by
      apply countPairsB_congr
      intro b hb
      by_cases hbi : b ≤ i
      · simp [isInv, show ¬(i + 1 < b ∧ b < n) by omega, show ¬(i < b ∧ b < n) by omega]
      · by_cases hbi1 : b = i + 1
        · subst hbi1
          simp only [isInv, show ¬(i + 1 < i + 1 ∧ i + 1 < n) by omega, ↓reduceDIte,
                     show i < i + 1 ∧ i + 1 < n by omega, mulSwap_at_i, mulSwap_at_i1]
          have : ¬((u.toFun ⟨i, by omega⟩).val < (u.toFun ⟨i + 1, hi⟩).val) := by omega
          simp [this]
        · have hb1 : b ≠ i := by omega
          have hb2 : b ≠ i + 1 := by omega
          simp only [isInv, show i + 1 < b ∧ b < n by omega, show i < b ∧ b < n by omega,
                     ↓reduceDIte, mulSwap_at_i, mulSwap_at_other_mk u i hi b hb hb1 hb2]
    have h2 : countPairsB (isInv u) i n =
              countPairsB (isInv (mulSwap u i hi)) (i + 1) n + 1 := by
      apply countPairsB_diff_one hi
      · intro b hb hne
        by_cases hbi : b ≤ i
        · simp [isInv, show ¬(i < b ∧ b < n) by omega, show ¬(i + 1 < b ∧ b < n) by omega]
        · have hb1 : b ≠ i := by omega
          simp only [isInv, show i < b ∧ b < n by omega, show i + 1 < b ∧ b < n by omega,
                     ↓reduceDIte, mulSwap_at_i1, mulSwap_at_other_mk u i hi b hb hb1 hne]
      · have hcond : i < i + 1 ∧ i + 1 < n := by omega
        unfold isInv
        rw [dif_pos hcond]
        simp [hgt]
      · simp [isInv]
    omega

/-- A permutation with zero Coxeter length is the identity. -/
theorem perm_eq_id_of_coxLen_zero {n : Nat} (u : Perm n) (h : coxLen u = 0) :
    u = Perm.id n := by
  have hnoinv : ∀ (a b : Nat) (hab : a < b) (hbn : b < n),
      (u.toFun ⟨a, by omega⟩).val ≤ (u.toFun ⟨b, hbn⟩).val := by
    intro a b hab hbn
    have hfalse : isInv u a b = false := by
      have hge : ∀ m, b < m → (if isInv u a b then 1 else 0) ≤ countPairsB (isInv u) a m := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          simp only [countPairsB]
          by_cases hk : k = b
          · subst hk; omega
          · have := ih (by omega); omega
      have hgeA : ∀ m, a < m → countPairsB (isInv u) a n ≤ countPairsA (isInv u) n m := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          simp only [countPairsA]
          by_cases hk : k = a
          · subst hk; omega
          · have := ih (by omega); omega
      have h1 := hge n hbn
      have h2 := hgeA n (by omega)
      unfold coxLen at h
      cases hinv : isInv u a b
      · rfl
      · rw [hinv] at h1; simp at h1; omega
    have hcond : a < b ∧ b < n := ⟨hab, hbn⟩
    unfold isInv at hfalse
    rw [dif_pos hcond] at hfalse
    simp only [decide_eq_false_iff_not] at hfalse
    omega
  have hstrict : ∀ (a b : Nat) (hab : a < b) (hbn : b < n),
      (u.toFun ⟨a, by omega⟩).val < (u.toFun ⟨b, hbn⟩).val := by
    intro a b hab hbn
    have hle := hnoinv a b hab hbn
    have hne := u.val_ne (by omega : a < n) hbn (by omega)
    omega
  have hge_id : ∀ k (hk : k < n), k ≤ (u.toFun ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstrict m (m + 1) (by omega) hm
      omega
  have hle_id : ∀ d (k : Nat) (hk : k < n), n - 1 - k = d → (u.toFun ⟨k, hk⟩).val ≤ k := by
    intro d
    induction d with
    | zero => intro k hk hdk; have := (u.toFun ⟨k, hk⟩).isLt; omega
    | succ r ih =>
      intro k hk hdk
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := hstrict k (k + 1) (by omega) (by omega)
      omega
  apply Perm.ext; intro x
  have h1 := hge_id x.val x.isLt
  have h2 := hle_id (n - 1 - x.val) x.val x.isLt rfl
  simp only [Fin.eta] at h1 h2
  apply Fin.ext
  dsimp only [Perm.id]
  omega

/-- Find the first (smallest) right descent of a permutation, if any. -/
def firstDescentAux {n : Nat} (u : Perm n) (k : Nat) : Option { i : Nat // i + 1 < n } :=
  if h : k + 1 < n then
    if (u.toFun ⟨k + 1, h⟩).val < (u.toFun ⟨k, by omega⟩).val then
      some ⟨k, h⟩
    else
      firstDescentAux u (k + 1)
  else none
termination_by n - k

def firstDescent {n : Nat} (u : Perm n) : Option { i : Nat // i + 1 < n } :=
  firstDescentAux u 0

theorem firstDescentAux_spec {n : Nat} (u : Perm n) (k : Nat) :
    match firstDescentAux u k with
    | some ⟨i, hi⟩ => (u.toFun ⟨i + 1, hi⟩).val < (u.toFun ⟨i, by omega⟩).val
    | none => ∀ j (hj : j + 1 < n), k ≤ j →
        (u.toFun ⟨j, by omega⟩).val ≤ (u.toFun ⟨j + 1, hj⟩).val := by
  unfold firstDescentAux
  by_cases h : k + 1 < n
  · simp only [h, ↓reduceDIte]
    by_cases hlt : (u.toFun ⟨k + 1, h⟩).val < (u.toFun ⟨k, by omega⟩).val
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have ih := firstDescentAux_spec u (k + 1)
      cases hres : firstDescentAux u (k + 1) with
      | some p => rw [hres] at ih; exact ih
      | none =>
        rw [hres] at ih
        intro j hj hkj
        by_cases hjk : j = k
        · subst hjk; omega
        · exact ih j hj (by omega)
  · simp only [h, ↓reduceDIte]
    intro j hj hkj; omega
termination_by n - k

/-- Every non-identity permutation has at least one right descent. -/
theorem exists_descent_of_ne_id {n : Nat} (u : Perm n) (hne : u ≠ Perm.id n) :
    ∃ i : Nat, ∃ hi : i + 1 < n, (u.toFun ⟨i + 1, hi⟩).val < (u.toFun ⟨i, by omega⟩).val := by
  have hs := firstDescentAux_spec u 0
  cases hres : firstDescentAux u 0 with
  | some p =>
    rw [hres] at hs
    exact ⟨p.1, p.2, hs⟩
  | none =>
    rw [hres] at hs
    exfalso; apply hne
    apply perm_eq_id_of_coxLen_zero
    have hmono : ∀ (d a b : Nat), b - a = d → (hab : a < b) → (hbn : b < n) →
        (u.toFun ⟨a, by omega⟩).val ≤ (u.toFun ⟨b, hbn⟩).val := by
      intro d
      induction d with
      | zero => intro a b h1 h2; omega
      | succ r ih =>
        intro a b h1 h2 h3
        by_cases hr : r = 0
        · have hb : b = a + 1 := by omega
          subst hb; exact hs a h3 (Nat.zero_le _)
        · have hstep1 := ih a (b - 1) (by omega) (by omega) (by omega)
          have hstep2 := hs (b - 1) (by omega) (Nat.zero_le _)
          have hbe : (⟨b - 1 + 1, by omega⟩ : Fin n) = ⟨b, h3⟩ := Fin.ext (by dsimp only; omega)
          rw [hbe] at hstep2
          omega
    have hzero : ∀ a b, isInv u a b = false := by
      intro a b
      unfold isInv
      split
      · next h =>
        have hle := hmono (b - a) a b rfl h.1 h.2
        have hnot : ¬((u.toFun ⟨b, h.2⟩).val < (u.toFun ⟨a, by omega⟩).val) := by omega
        simp [hnot]
      · rfl
    unfold coxLen
    have hgoA : ∀ t, countPairsA (isInv u) n t = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ k ihk =>
        simp only [countPairsA, ihk, Nat.zero_add]
        have hgoB : ∀ r, countPairsB (isInv u) k r = 0 := by
          intro r; induction r with
          | zero => rfl
          | succ s ihs => simp [countPairsB, ihs, hzero]
        exact hgoB n
    exact hgoA n

/-! ## Section 3: Kazhdan–Lusztig R̃-Polynomials (Constructed & Proven Descent-Independent!) -/

/-- Kazhdan–Lusztig R̃-polynomial R̃_{u, v}(q), defined by recursion on Coxeter length of v. -/
def Rtilde {n : Nat} (u v : Perm n) : Poly :=
  match h : firstDescent v with
  | none => if permEqb u v then polyOne else polyZero
  | some ⟨i, hi⟩ =>
    have hdesc : (v.toFun ⟨i + 1, hi⟩).val < (v.toFun ⟨i, by omega⟩).val := by
      have hs := firstDescentAux_spec v 0
      unfold firstDescent at h
      rw [h] at hs
      exact hs
    have hlt : coxLen (mulSwap v i hi) < coxLen v := by
      have := coxLen_mulSwap_of_gt v hi hdesc; omega
    if (u.toFun ⟨i + 1, hi⟩).val < (u.toFun ⟨i, by omega⟩).val then
      Rtilde (mulSwap u i hi) (mulSwap v i hi)
    else
      polyAdd (Rtilde (mulSwap u i hi) (mulSwap v i hi))
              (polyMulQ (Rtilde u (mulSwap v i hi)))
termination_by coxLen v

theorem Rtilde_eq_id {n : Nat} (u : Perm n) :
    Rtilde u (Perm.id n) = if permEqb u (Perm.id n) then polyOne else polyZero := by
  unfold Rtilde
  have hnone : firstDescent (Perm.id n) = none := by
    have hs := firstDescentAux_spec (Perm.id n) 0
    unfold firstDescent
    cases hres : firstDescentAux (Perm.id n) 0 with
    | none => rfl
    | some p =>
      rw [hres] at hs
      dsimp only [Perm.id] at hs
      omega
  split
  · rfl
  · next i hi h => rw [hnone] at h; cases h

theorem Rtilde_refl_of_len {n : Nat} : ∀ L (v : Perm n), coxLen v = L → Rtilde v v = polyOne := by
  intro L
  induction L with
  | zero =>
    intro v hv
    have hid := perm_eq_id_of_coxLen_zero v hv
    subst hid
    rw [Rtilde_eq_id, permEqb_refl]
    rfl
  | succ k ih =>
    intro v hv
    conv => lhs; unfold Rtilde
    split
    · rw [permEqb_refl]; rfl
    · next i hi h =>
      have hdesc : (v.toFun ⟨i + 1, hi⟩).val < (v.toFun ⟨i, by omega⟩).val := by
        have hs := firstDescentAux_spec v 0
        unfold firstDescent at h; rw [h] at hs; exact hs
      simp only [hdesc, ↓reduceIte]
      have hlen := coxLen_mulSwap_of_gt v hi hdesc
      exact ih (mulSwap v i hi) (by omega)

theorem Rtilde_refl {n : Nat} (v : Perm n) : Rtilde v v = polyOne :=
  Rtilde_refl_of_len (coxLen v) v rfl

/-- Helper: strong induction on Nat. -/
theorem strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hacc : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ r ih =>
      intro m hm
      by_cases hlt : m < r
      · exact ih m hlt
      · have heq : m = r := by omega
        rw [heq]
        exact h r ih
  exact hacc (n + 1) n (by omega)

/-- Commuting diamond helper for descent-independence of R̃ (parametric in F for fast elaboration). -/
theorem Rtilde_descent_comm {n : Nat} (F : Perm n → Perm n → Poly) (u v : Perm n) {i j : Nat}
    (hi : i + 1 < n) (hj : j + 1 < n) (hcomm : i + 2 ≤ j ∨ j + 2 ≤ i)
    (ih_vi : ∀ w, F w (mulSwap v i hi) =
      if (w.toFun ⟨j + 1, hj⟩).val < (w.toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val then
        F (mulSwap w j hj) (mulSwap (mulSwap v i hi) j hj)
      else
        polyAdd (F (mulSwap w j hj) (mulSwap (mulSwap v i hi) j hj))
                (polyMulQ (F w (mulSwap (mulSwap v i hi) j hj))))
    (ih_vj : ∀ w, F w (mulSwap v j hj) =
      if (w.toFun ⟨i + 1, hi⟩).val < (w.toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val then
        F (mulSwap w i hi) (mulSwap (mulSwap v j hj) i hi)
      else
        polyAdd (F (mulSwap w i hi) (mulSwap (mulSwap v j hj) i hi))
                (polyMulQ (F w (mulSwap (mulSwap v j hj) i hi)))) :
    (if (u.toFun ⟨i + 1, hi⟩).val < (u.toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val then
      F (mulSwap u i hi) (mulSwap v i hi)
    else
      polyAdd (F (mulSwap u i hi) (mulSwap v i hi))
              (polyMulQ (F u (mulSwap v i hi)))) =
    (if (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val then
      F (mulSwap u j hj) (mulSwap v j hj)
    else
      polyAdd (F (mulSwap u j hj) (mulSwap v j hj))
              (polyMulQ (F u (mulSwap v j hj)))) := by
  have hne_j1i : j + 1 ≠ i := by clear ih_vi ih_vj; omega
  have hne_j1i1 : j + 1 ≠ i + 1 := by clear ih_vi ih_vj; omega
  have hne_ji : j ≠ i := by clear ih_vi ih_vj; omega
  have hne_ji1 : j ≠ i + 1 := by clear ih_vi ih_vj; omega
  have hne_i1j : i + 1 ≠ j := by clear ih_vi ih_vj; omega
  have hne_i1j1 : i + 1 ≠ j + 1 := by clear ih_vi ih_vj; omega
  have hne_ij : i ≠ j := by clear ih_vi ih_vj; omega
  have hne_ij1 : i ≠ j + 1 := by clear ih_vi ih_vj; omega
  have hsw_comm : ∀ (w : Perm n), mulSwap (mulSwap w i hi) j hj = mulSwap (mulSwap w j hj) i hi := by
    intro w
    rcases hcomm with h1 | h2
    · exact mulSwap_comm w hi hj h1
    · exact (mulSwap_comm w hj hi h2).symm
  have huj_eq : ((mulSwap u i hi).toFun ⟨j + 1, hj⟩).val < ((mulSwap u i hi).toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val ↔
                (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val := by
    rw [mulSwap_at_other_mk u i hi (j + 1) hj hne_j1i hne_j1i1,
        mulSwap_at_other_mk u i hi j (Nat.lt_of_succ_lt hj) hne_ji hne_ji1]
  have hui_eq : ((mulSwap u j hj).toFun ⟨i + 1, hi⟩).val < ((mulSwap u j hj).toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val ↔
                (u.toFun ⟨i + 1, hi⟩).val < (u.toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val := by
    rw [mulSwap_at_other_mk u j hj (i + 1) hi hne_i1j hne_i1j1,
        mulSwap_at_other_mk u j hj i (Nat.lt_of_succ_lt hi) hne_ij hne_ij1]
  by_cases hui : (u.toFun ⟨i + 1, hi⟩).val < (u.toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val <;>
  by_cases huj : (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val
  · simp only [hui, huj, ↓reduceIte]
    rw [ih_vi (mulSwap u i hi), ih_vj (mulSwap u j hj)]
    simp only [huj_eq.mpr huj, hui_eq.mpr hui, ↓reduceIte, hsw_comm]
  · simp only [hui, huj, ↓reduceIte]
    rw [ih_vi (mulSwap u i hi), ih_vj (mulSwap u j hj), ih_vj u]
    have hnj : ¬(((mulSwap u i hi).toFun ⟨j + 1, hj⟩).val < ((mulSwap u i hi).toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val) :=
      fun h => huj (huj_eq.mp h)
    simp only [hnj, hui_eq.mpr hui, hui, ↓reduceIte, hsw_comm]
  · simp only [hui, huj, ↓reduceIte]
    rw [ih_vi (mulSwap u i hi), ih_vi u, ih_vj (mulSwap u j hj)]
    have hni : ¬(((mulSwap u j hj).toFun ⟨i + 1, hi⟩).val < ((mulSwap u j hj).toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val) :=
      fun h => hui (hui_eq.mp h)
    simp only [huj_eq.mpr huj, hni, huj, ↓reduceIte, hsw_comm]
  · simp only [hui, huj, ↓reduceIte]
    rw [ih_vi (mulSwap u i hi), ih_vi u, ih_vj (mulSwap u j hj), ih_vj u]
    have hnj : ¬(((mulSwap u i hi).toFun ⟨j + 1, hj⟩).val < ((mulSwap u i hi).toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val) :=
      fun h => huj (huj_eq.mp h)
    have hni : ¬(((mulSwap u j hj).toFun ⟨i + 1, hi⟩).val < ((mulSwap u j hj).toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val) :=
      fun h => hui (hui_eq.mp h)
    simp only [hnj, hni, huj, hui, ↓reduceIte, hsw_comm, polyMulQ_add]
    funext d; simp only [polyAdd]; omega

/-- Braid diamond helper for descent-independence of R̃ (parametric in F for fast elaboration). -/
theorem Rtilde_descent_braid {n : Nat} (F : Perm n → Perm n → Poly) (u v : Perm n) {a : Nat} (ha2 : a + 2 < n)
    (R_va : ∀ w, F w (mulSwap v a (Nat.lt_of_succ_lt ha2)) =
      if (w.toFun ⟨a + 2, ha2⟩).val < (w.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val then
        F (mulSwap w (a + 1) ha2) (mulSwap (mulSwap v a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2)
      else
        polyAdd (F (mulSwap w (a + 1) ha2) (mulSwap (mulSwap v a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2))
                (polyMulQ (F w (mulSwap (mulSwap v a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2))))
    (R_vb : ∀ w, F w (mulSwap v (a + 1) ha2) =
      if (w.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val < (w.toFun ⟨a, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt ha2)⟩).val then
        F (mulSwap w a (Nat.lt_of_succ_lt ha2)) (mulSwap (mulSwap v (a + 1) ha2) a (Nat.lt_of_succ_lt ha2))
      else
        polyAdd (F (mulSwap w a (Nat.lt_of_succ_lt ha2)) (mulSwap (mulSwap v (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)))
                (polyMulQ (F w (mulSwap (mulSwap v (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)))))
    (R_vab : ∀ w, F w (mulSwap (mulSwap v a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2) =
      if (w.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val < (w.toFun ⟨a, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt ha2)⟩).val then
        F (mulSwap w a (Nat.lt_of_succ_lt ha2)) (mulSwap (mulSwap (mulSwap v a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2) a (Nat.lt_of_succ_lt ha2))
      else
        polyAdd (F (mulSwap w a (Nat.lt_of_succ_lt ha2)) (mulSwap (mulSwap (mulSwap v a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)))
                (polyMulQ (F w (mulSwap (mulSwap (mulSwap v a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)))))
    (R_vba : ∀ w, F w (mulSwap (mulSwap v (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)) =
      if (w.toFun ⟨a + 2, ha2⟩).val < (w.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val then
        F (mulSwap w (a + 1) ha2) (mulSwap (mulSwap (mulSwap v (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2)
      else
        polyAdd (F (mulSwap w (a + 1) ha2) (mulSwap (mulSwap (mulSwap v (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2))
                (polyMulQ (F w (mulSwap (mulSwap (mulSwap v (a + 1) ha2) a (Nat.lt_of_succ_lt ha2)) (a + 1) ha2)))) :
    (if (u.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val < (u.toFun ⟨a, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt ha2)⟩).val then
      F (mulSwap u a (Nat.lt_of_succ_lt ha2)) (mulSwap v a (Nat.lt_of_succ_lt ha2))
    else
      polyAdd (F (mulSwap u a (Nat.lt_of_succ_lt ha2)) (mulSwap v a (Nat.lt_of_succ_lt ha2)))
              (polyMulQ (F u (mulSwap v a (Nat.lt_of_succ_lt ha2))))) =
    (if (u.toFun ⟨a + 2, ha2⟩).val < (u.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val then
      F (mulSwap u (a + 1) ha2) (mulSwap v (a + 1) ha2)
    else
      polyAdd (F (mulSwap u (a + 1) ha2) (mulSwap v (a + 1) ha2))
              (polyMulQ (F u (mulSwap v (a + 1) ha2)))) := by
  have ha1 : a + 1 < n := Nat.lt_of_succ_lt ha2
  have ha0 : a < n := Nat.lt_of_succ_lt ha1
  have hne01 : a ≠ a + 1 := by clear R_va R_vb R_vab R_vba; omega
  have hne12 : a + 1 ≠ a + 2 := by clear R_va R_vb R_vab R_vba; omega
  have hne02 : a ≠ a + 2 := by clear R_va R_vb R_vab R_vba; omega
  have hne20 : a + 2 ≠ a := by clear R_va R_vb R_vab R_vba; omega
  have hne21 : a + 2 ≠ a + 1 := by clear R_va R_vb R_vab R_vba; omega
  have hne_pq := u.val_ne ha0 ha1 hne01
  have hne_qr := u.val_ne ha1 ha2 hne12
  have hne_pr := u.val_ne ha0 ha2 hne02
  let ua := mulSwap u a ha1
  let ub := mulSwap u (a + 1) ha2
  let uab := mulSwap ua (a + 1) ha2
  let uba := mulSwap ub a ha1
  have hv0_eq : mulSwap (mulSwap (mulSwap v (a + 1) ha2) a ha1) (a + 1) ha2 =
                mulSwap (mulSwap (mulSwap v a ha1) (a + 1) ha2) a ha1 := (mulSwap_braid v ha2).symm
  have hu0_eq : mulSwap uba (a + 1) ha2 = mulSwap uab a ha1 := (mulSwap_braid u ha2).symm
  have h_ua0 : ua.toFun ⟨a, ha0⟩ = u.toFun ⟨a + 1, ha1⟩ := mulSwap_at_i u a ha1
  have h_ua1 : ua.toFun ⟨a + 1, ha1⟩ = u.toFun ⟨a, ha0⟩ := mulSwap_at_i1 u a ha1
  have h_ua2 : ua.toFun ⟨a + 2, ha2⟩ = u.toFun ⟨a + 2, ha2⟩ :=
    mulSwap_at_other_mk u a ha1 (a + 2) ha2 hne20 hne21
  have h_ub0 : ub.toFun ⟨a, ha0⟩ = u.toFun ⟨a, ha0⟩ :=
    mulSwap_at_other_mk u (a + 1) ha2 a ha0 hne01 hne02
  have h_ub1 : ub.toFun ⟨a + 1, ha1⟩ = u.toFun ⟨a + 2, ha2⟩ := mulSwap_at_i u (a + 1) ha2
  have h_ub2 : ub.toFun ⟨a + 2, ha2⟩ = u.toFun ⟨a + 1, ha1⟩ := mulSwap_at_i1 u (a + 1) ha2
  have h_uab0 : uab.toFun ⟨a, ha0⟩ = u.toFun ⟨a + 1, ha1⟩ := by
    rw [mulSwap_at_other_mk ua (a + 1) ha2 a ha0 hne01 hne02, h_ua0]
  have h_uab1 : uab.toFun ⟨a + 1, ha1⟩ = u.toFun ⟨a + 2, ha2⟩ := by
    rw [mulSwap_at_i ua (a + 1) ha2, h_ua2]
  have h_uba1 : uba.toFun ⟨a + 1, ha1⟩ = u.toFun ⟨a, ha0⟩ := by
    rw [mulSwap_at_i1 ub a ha1, h_ub0]
  have h_uba2 : uba.toFun ⟨a + 2, ha2⟩ = u.toFun ⟨a + 1, ha1⟩ := by
    rw [mulSwap_at_other_mk ub a ha1 (a + 2) ha2 hne20 hne21, h_ub2]
  have h_ua_a : mulSwap ua a ha1 = u := mulSwap_invol u a ha1
  have h_ub_b : mulSwap ub (a + 1) ha2 = u := mulSwap_invol u (a + 1) ha2
  by_cases hpq : (u.toFun ⟨a + 1, ha1⟩).val < (u.toFun ⟨a, ha0⟩).val <;>
  by_cases hqr : (u.toFun ⟨a + 2, ha2⟩).val < (u.toFun ⟨a + 1, ha1⟩).val <;>
  by_cases hpr : (u.toFun ⟨a + 2, ha2⟩).val < (u.toFun ⟨a, ha0⟩).val
  · -- 1. r < q < p
    simp only [hpq, hqr, ↓reduceIte]
    rw [R_va ua, R_vb ub]
    have h1 : (ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val := by rw [h_ua2, h_ua1]; exact hpr
    have h2 : (ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val := by rw [h_ub1, h_ub0]; exact hpr
    simp only [h1, h2, ↓reduceIte]
    rw [R_vab uab, R_vba uba]
    have h3 : (uab.toFun ⟨a + 1, ha1⟩).val < (uab.toFun ⟨a, ha0⟩).val := by rw [h_uab1, h_uab0]; exact hqr
    have h4 : (uba.toFun ⟨a + 2, ha2⟩).val < (uba.toFun ⟨a + 1, ha1⟩).val := by rw [h_uba2, h_uba1]; exact hpq
    simp only [h3, h4, ↓reduceIte, hv0_eq, hu0_eq]
  · omega
  · -- 2. q < r < p
    simp only [hpq, hqr, ↓reduceIte]
    rw [R_va ua, R_vb ub, R_vb u]
    have h1 : (ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val := by rw [h_ua2, h_ua1]; exact hpr
    have h2 : (ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val := by rw [h_ub1, h_ub0]; exact hpr
    simp only [h1, h2, hpq, ↓reduceIte]
    rw [R_vab uab, R_vba uba, R_vba ua]
    have h3 : ¬((uab.toFun ⟨a + 1, ha1⟩).val < (uab.toFun ⟨a, ha0⟩).val) := by rw [h_uab1, h_uab0]; exact hqr
    have h4 : (uba.toFun ⟨a + 2, ha2⟩).val < (uba.toFun ⟨a + 1, ha1⟩).val := by rw [h_uba2, h_uba1]; exact hpq
    have h5 : (ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val := by rw [h_ua2, h_ua1]; exact hpr
    simp only [h3, h4, h5, ↓reduceIte, hv0_eq, hu0_eq]
  · -- 3. q < p < r
    simp only [hpq, hqr, ↓reduceIte]
    rw [R_va ua, R_vb ub, R_vb u]
    have h1 : ¬((ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val) := by rw [h_ua2, h_ua1]; exact hpr
    have h2 : ¬((ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val) := by rw [h_ub1, h_ub0]; exact hpr
    simp only [h1, h2, hpq, ↓reduceIte]
    rw [R_vab uab, R_vab ua, R_vba uba, R_vba ub, R_vba ua]
    have h3 : ¬((uab.toFun ⟨a + 1, ha1⟩).val < (uab.toFun ⟨a, ha0⟩).val) := by rw [h_uab1, h_uab0]; exact hqr
    have h4 : ¬((ua.toFun ⟨a + 1, ha1⟩).val < (ua.toFun ⟨a, ha0⟩).val) := by rw [h_ua1, h_ua0]; omega
    have h5 : (uba.toFun ⟨a + 2, ha2⟩).val < (uba.toFun ⟨a + 1, ha1⟩).val := by rw [h_uba2, h_uba1]; exact hpq
    have h6 : (ub.toFun ⟨a + 2, ha2⟩).val < (ub.toFun ⟨a + 1, ha1⟩).val := by rw [h_ub2, h_ub1]; omega
    have h7 : ¬((ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val) := by rw [h_ua2, h_ua1]; exact hpr
    simp only [h3, h4, h5, h6, h7, ↓reduceIte, hv0_eq, hu0_eq, h_ua_a, h_ub_b, polyMulQ_add]
    dsimp only [ua, ub, uab, uba]
    funext d; simp only [polyAdd]; omega
  · -- 4. r < p < q
    simp only [hpq, hqr, ↓reduceIte]
    rw [R_va ua, R_va u, R_vb ub]
    have h1 : (ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val := by rw [h_ua2, h_ua1]; exact hpr
    have h2 : (ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val := by rw [h_ub1, h_ub0]; exact hpr
    simp only [h1, h2, hqr, ↓reduceIte]
    rw [R_vab uab, R_vab ub, R_vba uba]
    have h3 : (uab.toFun ⟨a + 1, ha1⟩).val < (uab.toFun ⟨a, ha0⟩).val := by rw [h_uab1, h_uab0]; exact hqr
    have h4 : (ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val := by rw [h_ub1, h_ub0]; exact hpr
    have h5 : ¬((uba.toFun ⟨a + 2, ha2⟩).val < (uba.toFun ⟨a + 1, ha1⟩).val) := by rw [h_uba2, h_uba1]; exact hpq
    simp only [h3, h4, h5, ↓reduceIte, hv0_eq, hu0_eq]
  · -- 5. p < r < q
    simp only [hpq, hqr, ↓reduceIte]
    rw [R_va ua, R_va u, R_vb ub]
    have h1 : ¬((ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val) := by rw [h_ua2, h_ua1]; exact hpr
    have h2 : ¬((ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val) := by rw [h_ub1, h_ub0]; exact hpr
    simp only [h1, h2, hqr, ↓reduceIte]
    rw [R_vab uab, R_vab ua, R_vab ub, R_vba uba, R_vba ub]
    have h3 : (uab.toFun ⟨a + 1, ha1⟩).val < (uab.toFun ⟨a, ha0⟩).val := by rw [h_uab1, h_uab0]; exact hqr
    have h4 : (ua.toFun ⟨a + 1, ha1⟩).val < (ua.toFun ⟨a, ha0⟩).val := by rw [h_ua1, h_ua0]; omega
    have h5 : ¬((ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val) := by rw [h_ub1, h_ub0]; exact hpr
    have h6 : ¬((uba.toFun ⟨a + 2, ha2⟩).val < (uba.toFun ⟨a + 1, ha1⟩).val) := by rw [h_uba2, h_uba1]; exact hpq
    have h7 : ¬((ub.toFun ⟨a + 2, ha2⟩).val < (ub.toFun ⟨a + 1, ha1⟩).val) := by rw [h_ub2, h_ub1]; omega
    simp only [h3, h4, h5, h6, h7, ↓reduceIte, hv0_eq, hu0_eq, h_ua_a, h_ub_b, polyMulQ_add]
    dsimp only [ua, ub, uab, uba]
    funext d; simp only [polyAdd]; omega
  · omega
  · -- 6. p < q < r
    simp only [hpq, hqr, ↓reduceIte]
    rw [R_va ua, R_va u, R_vb ub, R_vb u]
    have h1 : ¬((ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val) := by rw [h_ua2, h_ua1]; exact hpr
    have h2 : ¬((ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val) := by rw [h_ub1, h_ub0]; exact hpr
    simp only [h1, h2, hpq, hqr, ↓reduceIte]
    rw [R_vab uab, R_vab ua, R_vab ub, R_vab u, R_vba uba, R_vba ub, R_vba ua, R_vba u]
    have h3 : ¬((uab.toFun ⟨a + 1, ha1⟩).val < (uab.toFun ⟨a, ha0⟩).val) := by rw [h_uab1, h_uab0]; exact hqr
    have h4 : (ua.toFun ⟨a + 1, ha1⟩).val < (ua.toFun ⟨a, ha0⟩).val := by rw [h_ua1, h_ua0]; omega
    have h5 : ¬((ub.toFun ⟨a + 1, ha1⟩).val < (ub.toFun ⟨a, ha0⟩).val) := by rw [h_ub1, h_ub0]; exact hpr
    have h6 : ¬((uba.toFun ⟨a + 2, ha2⟩).val < (uba.toFun ⟨a + 1, ha1⟩).val) := by rw [h_uba2, h_uba1]; exact hpq
    have h7 : (ub.toFun ⟨a + 2, ha2⟩).val < (ub.toFun ⟨a + 1, ha1⟩).val := by rw [h_ub2, h_ub1]; omega
    have h8 : ¬((ua.toFun ⟨a + 2, ha2⟩).val < (ua.toFun ⟨a + 1, ha1⟩).val) := by rw [h_ua2, h_ua1]; exact hpr
    simp only [h3, h4, h5, h6, h7, h8, hpq, hqr, ↓reduceIte, hv0_eq, hu0_eq, h_ua_a, h_ub_b, polyMulQ_add]
    dsimp only [ua, ub, uab, uba]
    funext d; simp only [polyAdd]; omega

/-- KEY THEOREM: Descent-independence of R̃_{u, v}(q)!
    For EVERY right descent s_j of v (not just the first descent), R̃_{u, v}(q) satisfies
    the exact Kazhdan–Lusztig recurrence. -/
theorem Rtilde_descent {n : Nat} :
    ∀ L (u v : Perm n), coxLen v = L →
    ∀ (j : Nat) (hj : j + 1 < n),
    (v.toFun ⟨j + 1, hj⟩).val < (v.toFun ⟨j, by omega⟩).val →
    Rtilde u v =
      if (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val then
        Rtilde (mulSwap u j hj) (mulSwap v j hj)
      else
        polyAdd (Rtilde (mulSwap u j hj) (mulSwap v j hj))
                (polyMulQ (Rtilde u (mulSwap v j hj))) := by
  intro L
  refine strong_ind (P := fun L => ∀ (u v : Perm n), coxLen v = L →
    ∀ (j : Nat) (hj : j + 1 < n),
    (v.toFun ⟨j + 1, hj⟩).val < (v.toFun ⟨j, by omega⟩).val →
    Rtilde u v =
      if (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val then
        Rtilde (mulSwap u j hj) (mulSwap v j hj)
      else
        polyAdd (Rtilde (mulSwap u j hj) (mulSwap v j hj))
                (polyMulQ (Rtilde u (mulSwap v j hj)))) ?_ L
  intro L ih u v hvlen j hj hjdesc
  conv => lhs; unfold Rtilde
  split
  · next hnone =>
    exfalso
    have hs := firstDescentAux_spec v 0
    unfold firstDescent at hnone; rw [hnone] at hs
    have := hs j hj (Nat.zero_le _); omega
  · next i hi hsome =>
    have hidesc : (v.toFun ⟨i + 1, hi⟩).val < (v.toFun ⟨i, by omega⟩).val := by
      have hs := firstDescentAux_spec v 0
      unfold firstDescent at hsome; rw [hsome] at hs; exact hs
    by_cases hij : i = j
    · subst hij; rfl
    · have hlen_vi : coxLen (mulSwap v i hi) < L := by
        have := coxLen_mulSwap_of_gt v hi hidesc; omega
      have hlen_vj : coxLen (mulSwap v j hj) < L := by
        have := coxLen_mulSwap_of_gt v hj hjdesc; omega
      by_cases hcomm : i + 2 ≤ j ∨ j + 2 ≤ i
      · have hne_j1i : j + 1 ≠ i := by clear ih; omega
        have hne_j1i1 : j + 1 ≠ i + 1 := by clear ih; omega
        have hne_ji : j ≠ i := by clear ih; omega
        have hne_ji1 : j ≠ i + 1 := by clear ih; omega
        have hne_i1j : i + 1 ≠ j := by clear ih; omega
        have hne_i1j1 : i + 1 ≠ j + 1 := by clear ih; omega
        have hne_ij : i ≠ j := by clear ih; omega
        have hne_ij1 : i ≠ j + 1 := by clear ih; omega
        have hj_in_vi : ((mulSwap v i hi).toFun ⟨j + 1, hj⟩).val < ((mulSwap v i hi).toFun ⟨j, Nat.lt_of_succ_lt hj⟩).val := by
          rw [mulSwap_at_other_mk v i hi (j + 1) hj hne_j1i hne_j1i1,
              mulSwap_at_other_mk v i hi j (Nat.lt_of_succ_lt hj) hne_ji hne_ji1]
          exact hjdesc
        have hi_in_vj : ((mulSwap v j hj).toFun ⟨i + 1, hi⟩).val < ((mulSwap v j hj).toFun ⟨i, Nat.lt_of_succ_lt hi⟩).val := by
          rw [mulSwap_at_other_mk v j hj (i + 1) hi hne_i1j hne_i1j1,
              mulSwap_at_other_mk v j hj i (Nat.lt_of_succ_lt hi) hne_ij hne_ij1]
          exact hidesc
        exact Rtilde_descent_comm Rtilde u v hi hj hcomm
          (fun w => ih _ hlen_vi w (mulSwap v i hi) rfl j hj hj_in_vi)
          (fun w => ih _ hlen_vj w (mulSwap v j hj) rfl i hi hi_in_vj)
      · have hbraid_call : ∀ (a : Nat) (ha2 : a + 2 < n)
            (hva : (v.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val < (v.toFun ⟨a, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt ha2)⟩).val)
            (hva1 : (v.toFun ⟨a + 2, ha2⟩).val < (v.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val),
            (if (u.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val < (u.toFun ⟨a, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt ha2)⟩).val then
              Rtilde (mulSwap u a (Nat.lt_of_succ_lt ha2)) (mulSwap v a (Nat.lt_of_succ_lt ha2))
            else
              polyAdd (Rtilde (mulSwap u a (Nat.lt_of_succ_lt ha2)) (mulSwap v a (Nat.lt_of_succ_lt ha2)))
                      (polyMulQ (Rtilde u (mulSwap v a (Nat.lt_of_succ_lt ha2))))) =
            (if (u.toFun ⟨a + 2, ha2⟩).val < (u.toFun ⟨a + 1, Nat.lt_of_succ_lt ha2⟩).val then
              Rtilde (mulSwap u (a + 1) ha2) (mulSwap v (a + 1) ha2)
            else
              polyAdd (Rtilde (mulSwap u (a + 1) ha2) (mulSwap v (a + 1) ha2))
                      (polyMulQ (Rtilde u (mulSwap v (a + 1) ha2)))) := by
          intro a ha2 hva hva1
          have ha1 : a + 1 < n := Nat.lt_of_succ_lt ha2
          have ha0 : a < n := Nat.lt_of_succ_lt ha1
          have hne20 : a + 2 ≠ a := by clear ih; omega
          have hne21 : a + 2 ≠ a + 1 := by clear ih; omega
          have hne01 : a ≠ a + 1 := by clear ih; omega
          have hne02 : a ≠ a + 2 := by clear ih; omega
          let va := mulSwap v a ha1
          let vb := mulSwap v (a + 1) ha2
          let vab := mulSwap va (a + 1) ha2
          let vba := mulSwap vb a ha1
          have hlen_va : coxLen va < L := by
            dsimp only [va]; have := coxLen_mulSwap_of_gt v ha1 hva; omega
          have hlen_vb : coxLen vb < L := by
            dsimp only [vb]; have := coxLen_mulSwap_of_gt v ha2 hva1; omega
          have hva_desc : (va.toFun ⟨a + 2, ha2⟩).val < (va.toFun ⟨a + 1, ha1⟩).val := by
            dsimp only [va]
            rw [mulSwap_at_i1 v a ha1, mulSwap_at_other_mk v a ha1 (a + 2) ha2 hne20 hne21]
            omega
          have hvb_desc : (vb.toFun ⟨a + 1, ha1⟩).val < (vb.toFun ⟨a, ha0⟩).val := by
            dsimp only [vb]
            rw [mulSwap_at_i v (a + 1) ha2, mulSwap_at_other_mk v (a + 1) ha2 a ha0 hne01 hne02]
            change (v.toFun ⟨a + 2, ha2⟩).val < (v.toFun ⟨a, ha0⟩).val
            omega
          have hlen_vab : coxLen vab < L := by
            dsimp only [vab]; have := coxLen_mulSwap_of_gt va ha2 hva_desc; omega
          have hlen_vba : coxLen vba < L := by
            dsimp only [vba]; have := coxLen_mulSwap_of_gt vb ha1 hvb_desc; omega
          have hvab_desc : (vab.toFun ⟨a + 1, ha1⟩).val < (vab.toFun ⟨a, ha0⟩).val := by
            dsimp only [vab]
            rw [mulSwap_at_i va (a + 1) ha2, mulSwap_at_other_mk va (a + 1) ha2 a ha0 hne01 hne02]
            dsimp only [va]
            rw [mulSwap_at_i v a ha1, mulSwap_at_other_mk v a ha1 (a + 2) ha2 hne20 hne21]
            exact hva1
          have hvba_desc : (vba.toFun ⟨a + 2, ha2⟩).val < (vba.toFun ⟨a + 1, ha1⟩).val := by
            dsimp only [vba]
            rw [mulSwap_at_i1 vb a ha1, mulSwap_at_other_mk vb a ha1 (a + 2) ha2 hne20 hne21]
            dsimp only [vb]
            rw [mulSwap_at_i1 v (a + 1) ha2, mulSwap_at_other_mk v (a + 1) ha2 a ha0 hne01 hne02]
            exact hva
          exact Rtilde_descent_braid Rtilde u v ha2
            (fun w => ih _ hlen_va w va rfl (a + 1) ha2 hva_desc)
            (fun w => ih _ hlen_vb w vb rfl a ha1 hvb_desc)
            (fun w => ih _ hlen_vab w vab rfl a ha1 hvab_desc)
            (fun w => ih _ hlen_vba w vba rfl (a + 1) ha2 hvba_desc)
        by_cases hlt : i + 1 = j
        · subst hlt; exact hbraid_call i hj hidesc hjdesc
        · have hgt : j + 1 = i := by omega
          subst hgt; exact (hbraid_call j hi hjdesc hidesc).symm

/-! ## Section 4: Embedding S_n ↪ S_{n+1}, Vanishing Lemma, and W_n -/

/-- Standard parabolic embedding S_n ↪ S_{n+1} fixing the last element n. -/
def embedPerm {n : Nat} (u : Perm n) : Perm (n + 1) where
  toFun x := if h : x.val < n then ⟨(u.toFun ⟨x.val, h⟩).val, by omega⟩ else ⟨n, by omega⟩
  invFun y := if h : y.val < n then ⟨(u.invFun ⟨y.val, h⟩).val, by omega⟩ else ⟨n, by omega⟩
  left_inv x := by
    dsimp only
    by_cases h : x.val < n
    · simp only [h, ↓reduceDIte, (u.toFun ⟨x.val, h⟩).isLt, Fin.eta, u.left_inv]
    · simp only [h, ↓reduceDIte, Nat.lt_irrefl]
      exact Fin.ext (by dsimp only; have := x.isLt; omega)
  right_inv y := by
    dsimp only
    by_cases h : y.val < n
    · simp only [h, ↓reduceDIte, (u.invFun ⟨y.val, h⟩).isLt, Fin.eta, u.right_inv]
    · simp only [h, ↓reduceDIte, Nat.lt_irrefl]
      exact Fin.ext (by dsimp only; have := y.isLt; omega)

/-- Restriction of a permutation u ∈ S_{n+1} fixing n down to S_n. -/
def restrictPerm {n : Nat} (u : Perm (n + 1)) (hfix : u.toFun ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩) : Perm n where
  toFun x := ⟨(u.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, by
    have hlt := (u.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
    have hne : (u.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := by
      intro heq
      have h1 : u.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = u.toFun ⟨n, Nat.lt_succ_self n⟩ := by
        rw [hfix]; exact Fin.ext heq
      have h2 := congrArg Fin.val (u.inj h1)
      have hx : x.val < n := x.isLt
      exact Nat.ne_of_lt hx h2
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne⟩
  invFun y := ⟨(u.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val, by
    have hlt := (u.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).isLt
    have hinv_fix : u.invFun ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
      have h0 := congrArg u.invFun hfix
      rw [u.left_inv] at h0
      exact h0.symm
    have hne : (u.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val ≠ n := by
      intro heq
      have h1 : u.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ = u.invFun ⟨n, Nat.lt_succ_self n⟩ := by
        rw [hinv_fix]; exact Fin.ext heq
      have h2 := congrArg u.toFun h1
      rw [u.right_inv, u.right_inv] at h2
      have h3 := congrArg Fin.val h2
      have hy : y.val < n := y.isLt
      exact Nat.ne_of_lt hy h3
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne⟩
  left_inv x := by
    apply Fin.ext
    change (u.invFun (u.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)).val = x.val
    rw [u.left_inv]
  right_inv y := by
    apply Fin.ext
    change (u.toFun (u.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩)).val = y.val
    rw [u.right_inv]

theorem embed_restrict {n : Nat} (u : Perm (n + 1))
    (hfix : u.toFun ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩) :
    embedPerm (restrictPerm u hfix) = u := by
  apply Perm.ext; intro x
  by_cases h : x.val < n
  · apply Fin.ext
    simp only [embedPerm, restrictPerm, h, ↓reduceDIte]
  · have hx : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := x.isLt; omega)
    rw [hx]
    simp only [embedPerm, Nat.lt_irrefl, ↓reduceDIte, hfix]

theorem embed_mulSwap {n : Nat} (u : Perm n) {i : Nat} (hi : i + 1 < n) :
    mulSwap (embedPerm u) i (by omega) = embedPerm (mulSwap u i hi) := by
  apply Perm.ext; intro x
  by_cases h1 : x.val = i
  · simp [mulSwap, embedPerm, swapFin, h1, show i < n by omega, show i + 1 < n by omega]
  · by_cases h2 : x.val = i + 1
    · simp [mulSwap, embedPerm, swapFin, h1, h2, show i < n by omega, show i + 1 < n by omega]
    · by_cases h3 : x.val < n
      · simp [mulSwap, embedPerm, swapFin, h1, h2, h3]
      · simp [mulSwap, embedPerm, swapFin, h1, h2, h3]

-- Lock mulSwap so Lean never unfolds it during `isDefEq` / `rw` in Sections 5-6!
attribute [irreducible] mulSwap

/-- Vanishing Lemma: if v fixes the last element n, and u does NOT fix n, then R̃_{u, v} = 0. -/
theorem Rtilde_eq_zero_of_fix_last {n : Nat} :
    ∀ L (u v : Perm (n + 1)), coxLen v = L →
    v.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ →
    u.toFun ⟨n, by omega⟩ ≠ ⟨n, by omega⟩ →
    Rtilde u v = polyZero := by
  intro L
  refine strong_ind (P := fun L => ∀ (u v : Perm (n + 1)), coxLen v = L →
    v.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ →
    u.toFun ⟨n, by omega⟩ ≠ ⟨n, by omega⟩ →
    Rtilde u v = polyZero) ?_ L
  intro L ih u v hvlen hvfix hunefix
  by_cases hvid : v = Perm.id (n + 1)
  · subst hvid
    rw [Rtilde_eq_id]
    have hne : permEqb u (Perm.id (n + 1)) = false := by
      cases hb : permEqb u (Perm.id (n + 1))
      · rfl
      · exfalso; have heq := (permEqb_true_iff u (Perm.id (n + 1))).mp hb
        subst heq; exact hunefix rfl
    rw [hne]; rfl
  · obtain ⟨j, hj, hjdesc⟩ := exists_descent_of_ne_id v hvid
    have hjlt : j + 1 < n := by
      by_cases hjn : j + 1 = n
      · exfalso
        have hvj1 : (v.toFun ⟨j + 1, hj⟩).val = n := by
          have : (⟨j + 1, hj⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext hjn
          rw [this, hvfix]
        have := (v.toFun ⟨j, by omega⟩).isLt
        omega
      · omega
    rw [Rtilde_descent L u v hvlen j hj hjdesc]
    have hlen' : coxLen (mulSwap v j hj) < L := by
      have := coxLen_mulSwap_of_gt v hj hjdesc; omega
    have hv'_fix : (mulSwap v j hj).toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
      rw [mulSwap_at_other_mk v j hj n (by omega) (by omega) (by omega), hvfix]
    have hu'_nefix : (mulSwap u j hj).toFun ⟨n, by omega⟩ ≠ ⟨n, by omega⟩ := by
      rw [mulSwap_at_other_mk u j hj n (by omega) (by omega) (by omega)]
      exact hunefix
    have h1 := ih (coxLen (mulSwap v j hj)) hlen' (mulSwap u j hj) (mulSwap v j hj) rfl hv'_fix hu'_nefix
    have h2 := ih (coxLen (mulSwap v j hj)) hlen' u (mulSwap v j hj) rfl hv'_fix hunefix
    split <;> simp [h1, h2, polyMulQ_zero, polyAdd_zero]

/-- Parabolic Compatibility: R̃_{embed u, embed v} = R̃_{u, v}. -/
theorem Rtilde_embed {n : Nat} :
    ∀ L (u v : Perm n), coxLen v = L →
    Rtilde (embedPerm u) (embedPerm v) = Rtilde u v := by
  intro L
  refine strong_ind (P := fun L => ∀ (u v : Perm n), coxLen v = L →
    Rtilde (embedPerm u) (embedPerm v) = Rtilde u v) ?_ L
  intro L ih u v hvlen
  by_cases hvid : v = Perm.id n
  · subst hvid
    have hemb_id : embedPerm (Perm.id n) = Perm.id (n + 1) := by
      apply Perm.ext; intro x; apply Fin.ext
      by_cases h : x.val < n
      · simp [embedPerm, Perm.id, h]
      · simp only [embedPerm, Perm.id, h, ↓reduceDIte]; have := x.isLt; omega
    rw [hemb_id, Rtilde_eq_id, Rtilde_eq_id]
    by_cases huid : u = Perm.id n
    · subst huid; rw [hemb_id, permEqb_refl, permEqb_refl]
    · have hf1 : permEqb u (Perm.id n) = false := by
        cases hb : permEqb u (Perm.id n)
        · rfl
        · exfalso; exact huid ((permEqb_true_iff _ _).mp hb)
      have hf2 : permEqb (embedPerm u) (Perm.id (n + 1)) = false := by
        cases hb : permEqb (embedPerm u) (Perm.id (n + 1))
        · rfl
        · exfalso; apply huid
          have heq := (permEqb_true_iff _ _).mp hb
          apply Perm.ext; intro x
          have h1 : (embedPerm u).toFun ⟨x.val, by omega⟩ = (Perm.id (n + 1)).toFun ⟨x.val, by omega⟩ := by
            rw [heq]
          simp only [embedPerm, Perm.id, x.isLt, ↓reduceDIte] at h1
          exact Fin.ext (by simpa using congrArg Fin.val h1)
      rw [hf1, hf2]
  · obtain ⟨j, hj, hjdesc⟩ := exists_descent_of_ne_id v hvid
    have hj' : j + 1 < n + 1 := by omega
    have hjdesc' : ((embedPerm v).toFun ⟨j + 1, hj'⟩).val < ((embedPerm v).toFun ⟨j, by omega⟩).val := by
      simp only [embedPerm, hj, show j < n by omega, ↓reduceDIte]; exact hjdesc
    rw [Rtilde_descent (coxLen (embedPerm v)) (embedPerm u) (embedPerm v) rfl j hj' hjdesc']
    rw [Rtilde_descent L u v hvlen j hj hjdesc]
    have hlen' : coxLen (mulSwap v j hj) < L := by
      have := coxLen_mulSwap_of_gt v hj hjdesc; omega
    have huj_iff : ((embedPerm u).toFun ⟨j + 1, hj'⟩).val < ((embedPerm u).toFun ⟨j, by omega⟩).val ↔
                   (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val := by
      simp [embedPerm, hj, show j < n by omega]
    rw [embed_mulSwap v hj, embed_mulSwap u hj]
    have h1 := ih (coxLen (mulSwap v j hj)) hlen' (mulSwap u j hj) (mulSwap v j hj) rfl
    have h2 := ih (coxLen (mulSwap v j hj)) hlen' u (mulSwap v j hj) rfl
    by_cases huj : (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val
    · simp only [huj_iff.mpr huj, huj, ↓reduceIte, h1]
    · have hnj : ¬(((embedPerm u).toFun ⟨j + 1, hj'⟩).val < ((embedPerm u).toFun ⟨j, by omega⟩).val) :=
        fun h => huj (huj_iff.mp h)
      simp only [hnj, huj, ↓reduceIte, h1, h2]

/-! ## Section 5: The Class W_n and Exact Mutual Induction for R̃ and Ψ_m -/

/-- The Bruhat-closed class W_n = { τ ∈ S_n : ∀ i, τ(i) ≤ i + 2 } (0-indexed: (τ i).val ≤ i.val + 2). -/
def InW {n : Nat} (v : Perm n) : Prop :=
  ∀ i : Fin n, (v.toFun i).val ≤ i.val + 2

/-- For v ∈ W_{n+1}, the maximum element n can only appear at positions n, n-1, or n-2. -/
theorem pos_last_inW {n : Nat} (v : Perm (n + 1)) (hv : InW v) :
    v.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ ∨
    (∃ hn1 : 1 ≤ n, v.toFun ⟨n - 1, by omega⟩ = ⟨n, by omega⟩) ∨
    (∃ hn2 : 2 ≤ n, v.toFun ⟨n - 2, by omega⟩ = ⟨n, by omega⟩) := by
  let p := v.invFun ⟨n, by omega⟩
  have hp : v.toFun p = ⟨n, by omega⟩ := v.right_inv ⟨n, by omega⟩
  have hle : n ≤ p.val + 2 := by
    have := hv p; rw [hp] at this; exact this
  have hlt : p.val < n + 1 := p.isLt
  by_cases h0 : p.val = n
  · left
    have hpe : (⟨n, by omega⟩ : Fin (n + 1)) = p := Fin.ext h0.symm
    exact (congrArg v.toFun hpe).trans hp
  · by_cases h1 : p.val = n - 1
    · right; left; refine ⟨by omega, ?_⟩
      have hpe : (⟨n - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext h1.symm
      exact (congrArg v.toFun hpe).trans hp
    · right; right; refine ⟨by omega, ?_⟩
      have hpe : (⟨n - 2, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by dsimp only; omega)
      exact (congrArg v.toFun hpe).trans hp

/-- Restriction of v ∈ W_{n+1} fixing n lies in W_n. -/
theorem restrict_inW {n : Nat} (v : Perm (n + 1)) (hv : InW v)
    (hfix : v.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩) :
    InW (restrictPerm v hfix) := by
  intro i
  change (v.toFun ⟨i.val, by omega⟩).val ≤ i.val + 2
  exact hv ⟨i.val, by omega⟩

/-- If v ∈ W_{n+1} has v(n-1) = n, then (v s_{n-1})|_{S_n} ∈ W_n. -/
theorem step1_inW {n : Nat} (hn : 1 ≤ n) (v : Perm (n + 1)) (hv : InW v)
    (hpos : v.toFun ⟨n - 1, by omega⟩ = ⟨n, by omega⟩) :
    ∃ hfix : (mulSwap v (n - 1) (by omega)).toFun ⟨n, by omega⟩ = ⟨n, by omega⟩,
      InW (restrictPerm (mulSwap v (n - 1) (by omega)) hfix) := by
  have hfix : (mulSwap v (n - 1) (by omega)).toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
    have h1 : (⟨n, by omega⟩ : Fin (n + 1)) = ⟨(n - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    exact (congrArg (mulSwap v (n - 1) (by omega)).toFun h1).trans ((mulSwap_at_i1 v (n - 1) (by omega)).trans hpos)
  refine ⟨hfix, ?_⟩
  intro i
  change ((mulSwap v (n - 1) (by omega)).toFun ⟨i.val, by omega⟩).val ≤ i.val + 2
  by_cases hi : i.val = n - 1
  · have hlt := ((mulSwap v (n - 1) (by omega)).toFun ⟨i.val, by omega⟩).isLt
    omega
  · rw [mulSwap_at_other_mk v (n - 1) (by omega) i.val (by omega) hi (by have := i.isLt; omega)]
    exact hv ⟨i.val, by omega⟩

/-- If v ∈ W_{n+1} has v(n-2) = n, then (v s_{n-2} s_{n-1})|_{S_n} ∈ W_n. -/
theorem step2_inW {n : Nat} (hn : 2 ≤ n) (v : Perm (n + 1)) (hv : InW v)
    (hpos : v.toFun ⟨n - 2, by omega⟩ = ⟨n, by omega⟩) :
    let v' := mulSwap (mulSwap v (n - 2) (by omega)) (n - 1) (by omega)
    ∃ hfix : v'.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩,
      InW (restrictPerm v' hfix) := by
  intro v'
  have hfix : v'.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
    have h1 : (⟨n, by omega⟩ : Fin (n + 1)) = ⟨(n - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨n - 1, by omega⟩ : Fin (n + 1)) = ⟨(n - 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    calc v'.toFun ⟨n, by omega⟩
        = v'.toFun ⟨(n - 1) + 1, by omega⟩ := congrArg v'.toFun h1
      _ = (mulSwap v (n - 2) (by omega)).toFun ⟨n - 1, by omega⟩ := mulSwap_at_i1 _ (n - 1) (by omega)
      _ = (mulSwap v (n - 2) (by omega)).toFun ⟨(n - 2) + 1, by omega⟩ := congrArg (mulSwap v (n - 2) (by omega)).toFun h2
      _ = v.toFun ⟨n - 2, by omega⟩ := mulSwap_at_i1 v (n - 2) (by omega)
      _ = ⟨n, by omega⟩ := hpos
  refine ⟨hfix, ?_⟩
  intro i
  change (v'.toFun ⟨i.val, by omega⟩).val ≤ i.val + 2
  by_cases hi : i.val ≥ n - 2
  · have hlt := (v'.toFun ⟨i.val, by omega⟩).isLt
    have hne : (v'.toFun ⟨i.val, by omega⟩).val ≠ n := by
      intro heq
      have h1 : v'.toFun ⟨i.val, by omega⟩ = v'.toFun ⟨n, by omega⟩ := (Fin.ext heq).trans hfix.symm
      have h2 := congrArg Fin.val (v'.inj h1)
      dsimp only at h2; have := i.isLt; omega
    omega
  · dsimp only [v']
    rw [mulSwap_at_other_mk _ (n - 1) (by omega) i.val (by omega) (by omega) (by omega),
        mulSwap_at_other_mk _ (n - 2) (by omega) i.val (by omega) (by omega) (by omega)]
    exact hv ⟨i.val, by omega⟩

/-- Auxiliary linear combination Ψ_m(u, v) = P_{m-1}(q) * R̃_{u s_{n-1}, v} + P_m(q) * R̃_{u, v}
    (defined for n + 1 ≥ 2, i.e. Perm (n + 2), with m ≥ 1). -/
def Psi {n : Nat} (m : Nat) (u v : Perm (n + 2)) : Poly :=
  polyAdd (polyMul (qFibP (m - 1)) (Rtilde (mulSwap u n (by omega)) v))
          (polyMul (qFibP m) (Rtilde u v))

/-- Exact Reduction Lemma 1 (when v(n-1) = n in S_{n+1}). -/
theorem Rtilde_case_pos1 {n : Nat} (hn : 1 ≤ n) (u v : Perm (n + 1))
    (hpos : v.toFun ⟨n - 1, by omega⟩ = ⟨n, by omega⟩) :
    let v1 := mulSwap v (n - 1) (by omega)
    (u.toFun ⟨n - 1, by omega⟩ = ⟨n, by omega⟩ → Rtilde u v = Rtilde (mulSwap u (n - 1) (by omega)) v1) ∧
    (u.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ → Rtilde u v = polyMulQ (Rtilde u v1)) ∧
    (u.toFun ⟨n - 1, by omega⟩ ≠ ⟨n, by omega⟩ → u.toFun ⟨n, by omega⟩ ≠ ⟨n, by omega⟩ →
      Rtilde u v = polyZero) := by
  intro v1
  have hn_lt : n < n + 1 := Nat.lt_succ_self n
  have hn1_lt : n - 1 < n + 1 := by omega
  have hn11_lt : (n - 1) + 1 < n + 1 := by omega
  have hne_n_n1 : n ≠ n - 1 := by omega
  have hne_n1_n : n - 1 ≠ n := by omega
  have h1 : (⟨(n - 1) + 1, hn11_lt⟩ : Fin (n + 1)) = ⟨n, hn_lt⟩ := Fin.ext (by dsimp only; omega)
  have hne : (v.toFun ⟨n, hn_lt⟩).val ≠ n := by
    have := v.val_ne hn_lt hn1_lt hne_n_n1
    rw [hpos] at this; exact this
  have hdesc : (v.toFun ⟨(n - 1) + 1, hn11_lt⟩).val < (v.toFun ⟨n - 1, hn1_lt⟩).val := by
    rw [h1, hpos]
    have hlt := (v.toFun ⟨n, hn_lt⟩).isLt
    dsimp only; omega
  have hv1_fix : v1.toFun ⟨n, hn_lt⟩ = ⟨n, hn_lt⟩ :=
    (congrArg v1.toFun h1.symm).trans ((mulSwap_at_i1 v (n - 1) hn11_lt).trans hpos)
  have hrec := Rtilde_descent (coxLen v) u v rfl (n - 1) hn11_lt hdesc
  refine ⟨?_, ?_, ?_⟩
  · intro hu1
    have hune : (u.toFun ⟨n, hn_lt⟩).val ≠ n := by
      have h0 := u.val_ne hn_lt hn1_lt hne_n_n1
      exact fun heq => h0 (heq.trans (congrArg Fin.val hu1).symm)
    have hudesc : (u.toFun ⟨(n - 1) + 1, hn11_lt⟩).val < (u.toFun ⟨n - 1, hn1_lt⟩).val := by
      rw [h1, hu1]
      have hlt := (u.toFun ⟨n, hn_lt⟩).isLt
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hune
    rw [hrec]; simp only [hudesc, ↓reduceIte]
  · intro hu0
    have hune : u.toFun ⟨n - 1, hn1_lt⟩ ≠ ⟨n, hn_lt⟩ := by
      intro heq
      have h0 := u.val_ne hn1_lt hn_lt hne_n1_n
      exact h0 ((congrArg Fin.val heq).trans (congrArg Fin.val hu0).symm)
    have hunot : ¬((u.toFun ⟨(n - 1) + 1, hn11_lt⟩).val < (u.toFun ⟨n - 1, hn1_lt⟩).val) := by
      rw [h1, hu0]
      have hlt := (u.toFun ⟨n - 1, hn1_lt⟩).isLt
      exact Nat.not_lt_of_le (Nat.le_of_lt_succ hlt)
    have husw_ne : (mulSwap u (n - 1) hn11_lt).toFun ⟨n, hn_lt⟩ ≠ ⟨n, hn_lt⟩ := by
      have heq := (congrArg (mulSwap u (n - 1) hn11_lt).toFun h1.symm).trans (mulSwap_at_i1 u (n - 1) hn11_lt)
      rw [heq]; exact hune
    rw [hrec]; simp only [hunot, ↓reduceIte]
    rw [Rtilde_eq_zero_of_fix_last (coxLen v1) (mulSwap u (n - 1) hn11_lt) v1 rfl hv1_fix husw_ne,
        polyZero_add]
  · intro hne1 hne0
    have husw_ne : (mulSwap u (n - 1) hn11_lt).toFun ⟨n, hn_lt⟩ ≠ ⟨n, hn_lt⟩ := by
      have heq := (congrArg (mulSwap u (n - 1) hn11_lt).toFun h1.symm).trans (mulSwap_at_i1 u (n - 1) hn11_lt)
      rw [heq]; exact hne1
    have hz1 := Rtilde_eq_zero_of_fix_last (coxLen v1) (mulSwap u (n - 1) hn11_lt) v1 rfl hv1_fix husw_ne
    have hz2 := Rtilde_eq_zero_of_fix_last (coxLen v1) u v1 rfl hv1_fix hne0
    rw [hrec]; split <;> simp [hz1, hz2, polyMulQ_zero, polyAdd_zero]

/-- Exact Reduction Lemma 2 (when v(n-2) = n in S_{n+1}). -/
theorem Rtilde_case_pos2 {n : Nat} (hn : 2 ≤ n) (u v : Perm (n + 1))
    (hpos : v.toFun ⟨n - 2, by omega⟩ = ⟨n, by omega⟩) :
    let v2 := mulSwap (mulSwap v (n - 2) (by omega)) (n - 1) (by omega)
    (u.toFun ⟨n - 2, by omega⟩ = ⟨n, by omega⟩ →
      Rtilde u v = Rtilde (mulSwap (mulSwap u (n - 2) (by omega)) (n - 1) (by omega)) v2) ∧
    (u.toFun ⟨n - 1, by omega⟩ = ⟨n, by omega⟩ →
      Rtilde u v = polyMulQ (Rtilde (mulSwap u (n - 1) (by omega)) v2)) ∧
    (u.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ →
      (u.toFun ⟨n - 1, by omega⟩).val < (u.toFun ⟨n - 2, by omega⟩).val →
      Rtilde u v = polyMulQ (Rtilde (mulSwap u (n - 2) (by omega)) v2)) ∧
    (u.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩ →
      (u.toFun ⟨n - 2, by omega⟩).val < (u.toFun ⟨n - 1, by omega⟩).val →
      Rtilde u v = polyMulQ (polyAdd (Rtilde (mulSwap u (n - 2) (by omega)) v2)
                                     (polyMulQ (Rtilde u v2)))) ∧
    (u.toFun ⟨n - 2, by omega⟩ ≠ ⟨n, by omega⟩ →
     u.toFun ⟨n - 1, by omega⟩ ≠ ⟨n, by omega⟩ →
     u.toFun ⟨n, by omega⟩ ≠ ⟨n, by omega⟩ →
      Rtilde u v = polyZero) := by
  intro v2
  have hn1 : 1 ≤ n := by omega
  have hn_lt : n < n + 1 := Nat.lt_succ_self n
  have hn1_lt : n - 1 < n + 1 := by omega
  have hn2_lt : n - 2 < n + 1 := by omega
  have hn21_lt : (n - 2) + 1 < n + 1 := by omega
  have hn_ne_n2 : n ≠ n - 2 := by omega
  have hn_ne_n21 : n ≠ (n - 2) + 1 := by omega
  have hne_n1_n2 : n - 1 ≠ n - 2 := by omega
  let v1 := mulSwap v (n - 2) hn21_lt
  have h21 : (⟨(n - 2) + 1, hn21_lt⟩ : Fin (n + 1)) = ⟨n - 1, hn1_lt⟩ := Fin.ext (by dsimp only; omega)
  have hv1_pos : v1.toFun ⟨n - 1, hn1_lt⟩ = ⟨n, hn_lt⟩ :=
    (congrArg v1.toFun h21.symm).trans ((mulSwap_at_i1 v (n - 2) hn21_lt).trans hpos)
  have hne : (v.toFun ⟨n - 1, hn1_lt⟩).val ≠ n := by
    have h0 := v.val_ne hn1_lt hn2_lt hne_n1_n2
    exact fun heq => h0 (heq.trans (congrArg Fin.val hpos).symm)
  have hdesc : (v.toFun ⟨(n - 2) + 1, hn21_lt⟩).val < (v.toFun ⟨n - 2, hn2_lt⟩).val := by
    rw [h21, hpos]
    have hlt := (v.toFun ⟨n - 1, hn1_lt⟩).isLt
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
  have hrec := Rtilde_descent (coxLen v) u v rfl (n - 2) hn21_lt hdesc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hu2
    have hune : (u.toFun ⟨n - 1, hn1_lt⟩).val ≠ n := by
      have h0 := u.val_ne hn1_lt hn2_lt hne_n1_n2
      exact fun heq => h0 (heq.trans (congrArg Fin.val hu2).symm)
    have hudesc : (u.toFun ⟨(n - 2) + 1, hn21_lt⟩).val < (u.toFun ⟨n - 2, hn2_lt⟩).val := by
      rw [h21, hu2]
      have hlt := (u.toFun ⟨n - 1, hn1_lt⟩).isLt
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hune
    rw [hrec]; simp only [hudesc, ↓reduceIte]
    have hu1_pos : (mulSwap u (n - 2) hn21_lt).toFun ⟨n - 1, hn1_lt⟩ = ⟨n, hn_lt⟩ :=
      (congrArg (mulSwap u (n - 2) hn21_lt).toFun h21.symm).trans ((mulSwap_at_i1 u (n - 2) hn21_lt).trans hu2)
    exact (Rtilde_case_pos1 hn1 (mulSwap u (n - 2) hn21_lt) v1 hv1_pos).1 hu1_pos
  · intro hu1
    have hunot : ¬((u.toFun ⟨(n - 2) + 1, hn21_lt⟩).val < (u.toFun ⟨n - 2, hn2_lt⟩).val) := by
      rw [h21, hu1]
      exact Nat.not_lt_of_le (Nat.le_of_lt_succ (u.toFun ⟨n - 2, hn2_lt⟩).isLt)
    rw [hrec]; simp only [hunot, ↓reduceIte]
    have husw_pos2 : (mulSwap u (n - 2) hn21_lt).toFun ⟨n - 2, hn2_lt⟩ = ⟨n, hn_lt⟩ := by
      rw [mulSwap_at_i, h21, hu1]
    have husw_ne1 : (mulSwap u (n - 2) hn21_lt).toFun ⟨n - 1, hn1_lt⟩ ≠ ⟨n, hn_lt⟩ := by
      intro heq
      have h0 := (mulSwap u (n - 2) hn21_lt).val_ne hn1_lt hn2_lt hne_n1_n2
      exact h0 ((congrArg Fin.val heq).trans (congrArg Fin.val husw_pos2).symm)
    have husw_ne0 : (mulSwap u (n - 2) hn21_lt).toFun ⟨n, hn_lt⟩ ≠ ⟨n, hn_lt⟩ := by
      intro heq
      have h0 := (mulSwap u (n - 2) hn21_lt).val_ne hn_lt hn2_lt hn_ne_n2
      exact h0 ((congrArg Fin.val heq).trans (congrArg Fin.val husw_pos2).symm)
    rw [(Rtilde_case_pos1 hn1 (mulSwap u (n - 2) hn21_lt) v1 hv1_pos).2.2 husw_ne1 husw_ne0,
        polyZero_add, (Rtilde_case_pos1 hn1 u v1 hv1_pos).1 hu1]
  · intro hu0 hgt
    have hudesc : (u.toFun ⟨(n - 2) + 1, hn21_lt⟩).val < (u.toFun ⟨n - 2, hn2_lt⟩).val := by
      rw [h21]; exact hgt
    rw [hrec]; simp only [hudesc, ↓reduceIte]
    have husw_fix : (mulSwap u (n - 2) hn21_lt).toFun ⟨n, hn_lt⟩ = ⟨n, hn_lt⟩ := by
      rw [mulSwap_at_other_mk u (n - 2) hn21_lt n hn_lt hn_ne_n2 hn_ne_n21, hu0]
    exact (Rtilde_case_pos1 hn1 (mulSwap u (n - 2) hn21_lt) v1 hv1_pos).2.1 husw_fix
  · intro hu0 hlt
    have hunot : ¬((u.toFun ⟨(n - 2) + 1, hn21_lt⟩).val < (u.toFun ⟨n - 2, hn2_lt⟩).val) := by
      rw [h21]; exact Nat.not_lt_of_gt hlt
    rw [hrec]; simp only [hunot, ↓reduceIte]
    have husw_fix : (mulSwap u (n - 2) hn21_lt).toFun ⟨n, hn_lt⟩ = ⟨n, hn_lt⟩ := by
      rw [mulSwap_at_other_mk u (n - 2) hn21_lt n hn_lt hn_ne_n2 hn_ne_n21, hu0]
    rw [(Rtilde_case_pos1 hn1 (mulSwap u (n - 2) hn21_lt) v1 hv1_pos).2.1 husw_fix,
        (Rtilde_case_pos1 hn1 u v1 hv1_pos).2.1 hu0,
        ← polyMulQ_add]
  · intro hne2 hne1 hne0
    have husw_ne1 : (mulSwap u (n - 2) hn21_lt).toFun ⟨n - 1, hn1_lt⟩ ≠ ⟨n, hn_lt⟩ := by
      have heq := (congrArg (mulSwap u (n - 2) hn21_lt).toFun h21.symm).trans (mulSwap_at_i1 u (n - 2) hn21_lt)
      rw [heq]; exact hne2
    have husw_ne0 : (mulSwap u (n - 2) hn21_lt).toFun ⟨n, hn_lt⟩ ≠ ⟨n, hn_lt⟩ := by
      rw [mulSwap_at_other_mk u (n - 2) hn21_lt n hn_lt hn_ne_n2 hn_ne_n21]; exact hne0
    have hz1 := (Rtilde_case_pos1 hn1 (mulSwap u (n - 2) hn21_lt) v1 hv1_pos).2.2 husw_ne1 husw_ne0
    have hz2 := (Rtilde_case_pos1 hn1 u v1 hv1_pos).2.2 hne1 hne0
    rw [hrec]; split <;> simp [hz1, hz2, polyMulQ_zero, polyAdd_zero]

/-- Helper: restrict commutes with Rtilde for two permutations fixing the last element. -/
theorem Rtilde_restrict {n : Nat} (u v : Perm (n + 1))
    (huf : u.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩)
    (hvf : v.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩) :
    Rtilde u v = Rtilde (restrictPerm u huf) (restrictPerm v hvf) := by
  have h1 := Rtilde_embed (coxLen (restrictPerm v hvf)) (restrictPerm u huf) (restrictPerm v hvf) rfl
  rw [embed_restrict u huf, embed_restrict v hvf] at h1
  exact h1

theorem restrict_mulSwap_eq {n : Nat} (u : Perm (n + 1))
    (huf : u.toFun ⟨n, by omega⟩ = ⟨n, by omega⟩)
    {i : Nat} (hi : i + 1 < n) :
    ∃ huf' : (mulSwap u i (by omega)).toFun ⟨n, by omega⟩ = ⟨n, by omega⟩,
      restrictPerm (mulSwap u i (by omega)) huf' = mulSwap (restrictPerm u huf) i hi := by
  have hi' : i + 1 < n + 1 := by omega
  have hlt_n : n < n + 1 := by omega
  have hni : n ≠ i := by omega
  have hni1 : n ≠ i + 1 := by omega
  have huf' : (mulSwap u i hi').toFun ⟨n, hlt_n⟩ = ⟨n, hlt_n⟩ := by
    rw [mulSwap_at_other_mk u i hi' n hlt_n hni hni1, huf]
  refine ⟨huf', ?_⟩
  apply Perm.ext; intro x
  have hxlt : x.val < n + 1 := Nat.lt_succ_of_lt x.isLt
  have h_in : i < n := Nat.lt_of_succ_lt hi
  have h_in1 : i < n + 1 := Nat.lt_succ_of_lt h_in
  apply Fin.ext
  by_cases h1 : x.val = i
  · have hx : x = ⟨i, h_in⟩ := Fin.ext h1
    rw [hx]
    change ((mulSwap u i hi').toFun ⟨i, h_in1⟩).val =
           ((mulSwap (restrictPerm u huf) i hi).toFun ⟨i, h_in⟩).val
    rw [mulSwap_at_i u i hi', mulSwap_at_i (restrictPerm u huf) i hi]; rfl
  · by_cases h2 : x.val = i + 1
    · have hx : x = ⟨i + 1, hi⟩ := Fin.ext h2
      rw [hx]
      change ((mulSwap u i hi').toFun ⟨i + 1, hi'⟩).val =
             ((mulSwap (restrictPerm u huf) i hi).toFun ⟨i + 1, hi⟩).val
      rw [mulSwap_at_i1 u i hi', mulSwap_at_i1 (restrictPerm u huf) i hi]; rfl
    · change ((mulSwap u i hi').toFun ⟨x.val, hxlt⟩).val =
             ((mulSwap (restrictPerm u huf) i hi).toFun x).val
      rw [mulSwap_at_other_mk u i hi' x.val hxlt h1 h2,
          mulSwap_at_other (restrictPerm u huf) i hi x h1 h2]; rfl

theorem mulSwap_congr_idx {n : Nat} (u : Perm n) {i j : Nat}
    (hi : i + 1 < n) (hj : j + 1 < n) (h : i = j) :
    mulSwap u i hi = mulSwap u j hj := by
  subst h; rfl

/-- Helper for Case 3 (`u(r) = r`, `u(r-2) < u(r-1)`) in `main_induction`, factored out so
    elaboration has a tiny local context with zero `isDefEq` overhead. -/
theorem part1_case3_pos0_lt {k : Nat} (u v2 : Perm (k + 3))
    (hu0 : u.toFun ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩)
    (hv2f : v2.toFun ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩)
    (hpsi : IsZeroOrFibProd (Psi 1 (restrictPerm u hu0) (restrictPerm v2 hv2f))) :
    IsZeroOrFibProd (polyMulQ (polyAdd (Rtilde (mulSwap u (k + 2 - 2) (by omega)) v2) (polyMulQ (Rtilde u v2)))) := by
  have heq_sw : mulSwap u (k + 2 - 2) (by omega) = mulSwap u k (by omega) :=
    mulSwap_congr_idx u _ _ (Nat.add_sub_cancel k 2)
  rw [heq_sw]
  obtain ⟨huf', hreq⟩ := restrict_mulSwap_eq u hu0 (i := k) (by omega)
  rw [Rtilde_restrict _ _ huf' hv2f, Rtilde_restrict _ _ hu0 hv2f, hreq]
  have hpsi1 : polyAdd (Rtilde (mulSwap (restrictPerm u hu0) k (by omega)) (restrictPerm v2 hv2f))
                       (polyMulQ (Rtilde (restrictPerm u hu0) (restrictPerm v2 hv2f))) =
               Psi 1 (restrictPerm u hu0) (restrictPerm v2 hv2f) := by
    unfold Psi
    simp only [Nat.sub_self, qFibP, polyOne_mul, polyMulQ_mul]
  rw [hpsi1]
  exact isZeroOrFibProd_mulQ hpsi

/-- Clean wrapper for `step2_inW` at `n = k + 2`, avoiding `(k + 2) - 2` and `(k + 2) - 1`. -/
theorem step2_inW_add2 {k : Nat} (v : Perm (k + 3)) (hv : InW v)
    (hpos : v.toFun ⟨k, by omega⟩ = ⟨k + 2, by omega⟩) :
    let v' := mulSwap (mulSwap v k (by omega)) (k + 1) (by omega)
    ∃ hfix : v'.toFun ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩,
      InW (restrictPerm v' hfix) := by
  have hk2 : k + 2 - 2 = k := Nat.add_sub_cancel k 2
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have h1lt : k + 2 - 2 + 1 < k + 3 := by omega
  have h2lt : k + 1 < k + 3 := by omega
  have h3lt : k + 2 - 1 + 1 < k + 3 := by omega
  have h4lt : (k + 1) + 1 < k + 3 := by omega
  have hpos' : v.toFun ⟨k + 2 - 2, by omega⟩ = ⟨k + 2, h4lt⟩ := by
    have : (⟨k + 2 - 2, by omega⟩ : Fin (k + 3)) = ⟨k, by omega⟩ := Fin.ext hk2
    rw [this]; exact hpos
  have hv_eq : mulSwap (mulSwap v (k + 2 - 2) h1lt) (k + 2 - 1) h3lt =
               mulSwap (mulSwap v k h2lt) (k + 1) h4lt := by
    have h1 := mulSwap_congr_idx v h1lt h2lt hk2
    have h2 := mulSwap_congr_idx (mulSwap v k h2lt) h3lt h4lt hk1
    exact (congrArg (fun p => mulSwap p (k + 2 - 1) h3lt) h1).trans h2
  obtain ⟨hf, hw⟩ := step2_inW (n := k + 2) (Nat.le_add_left 2 k) v hv hpos'
  have hfix : (mulSwap (mulSwap v k h2lt) (k + 1) h4lt).toFun ⟨k + 2, h4lt⟩ = ⟨k + 2, h4lt⟩ := by
    rw [← hv_eq]; exact hf
  refine ⟨hfix, ?_⟩
  have hreq : restrictPerm (mulSwap (mulSwap v k h2lt) (k + 1) h4lt) hfix =
              restrictPerm (mulSwap (mulSwap v (k + 2 - 2) h1lt) (k + 2 - 1) h3lt) hf := by
    apply Perm.ext; intro i; apply Fin.ext
    have hi : i.val < k + 3 := Nat.lt_succ_of_lt i.isLt
    change ((mulSwap (mulSwap v k h2lt) (k + 1) h4lt).toFun ⟨i.val, hi⟩).val =
           ((mulSwap (mulSwap v (k + 2 - 2) h1lt) (k + 2 - 1) h3lt).toFun ⟨i.val, hi⟩).val
    rw [hv_eq]
  rw [hreq]; exact hw

/-- Clean wrapper for `Rtilde_case_pos2` at `n = k + 2`, avoiding `(k + 2) - 2` and `(k + 2) - 1`. -/
theorem Rtilde_case_pos2_add2 {k : Nat} (u v : Perm (k + 3))
    (hpos : v.toFun ⟨k, by omega⟩ = ⟨k + 2, by omega⟩) :
    let v2 := mulSwap (mulSwap v k (by omega)) (k + 1) (by omega)
    (u.toFun ⟨k, by omega⟩ = ⟨k + 2, by omega⟩ →
      Rtilde u v = Rtilde (mulSwap (mulSwap u k (by omega)) (k + 1) (by omega)) v2) ∧
    (u.toFun ⟨k + 1, by omega⟩ = ⟨k + 2, by omega⟩ →
      Rtilde u v = polyMulQ (Rtilde (mulSwap u (k + 1) (by omega)) v2)) ∧
    (u.toFun ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩ →
      (u.toFun ⟨k + 1, by omega⟩).val < (u.toFun ⟨k, by omega⟩).val →
      Rtilde u v = polyMulQ (Rtilde (mulSwap u k (by omega)) v2)) ∧
    (u.toFun ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩ →
      (u.toFun ⟨k, by omega⟩).val < (u.toFun ⟨k + 1, by omega⟩).val →
      Rtilde u v = polyMulQ (polyAdd (Rtilde (mulSwap u k (by omega)) v2)
                                     (polyMulQ (Rtilde u v2)))) ∧
    (u.toFun ⟨k, by omega⟩ ≠ ⟨k + 2, by omega⟩ →
     u.toFun ⟨k + 1, by omega⟩ ≠ ⟨k + 2, by omega⟩ →
     u.toFun ⟨k + 2, by omega⟩ ≠ ⟨k + 2, by omega⟩ →
      Rtilde u v = polyZero) := by
  have hk2 : k + 2 - 2 = k := Nat.add_sub_cancel k 2
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have h1lt : k + 2 - 2 + 1 < k + 3 := by omega
  have h2lt : k + 1 < k + 3 := by omega
  have h3lt : k + 2 - 1 + 1 < k + 3 := by omega
  have h4lt : (k + 1) + 1 < k + 3 := by omega
  have hf2 : (⟨k + 2 - 2, by omega⟩ : Fin (k + 3)) = ⟨k, by omega⟩ := Fin.ext hk2
  have hf1 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 3)) = ⟨k + 1, h2lt⟩ := Fin.ext hk1
  have hpos' : v.toFun ⟨k + 2 - 2, by omega⟩ = ⟨k + 2, h4lt⟩ := by rw [hf2]; exact hpos
  have hv_eq : mulSwap (mulSwap v (k + 2 - 2) h1lt) (k + 2 - 1) h3lt =
               mulSwap (mulSwap v k h2lt) (k + 1) h4lt := by
    have h1 := mulSwap_congr_idx v h1lt h2lt hk2
    have h2 := mulSwap_congr_idx (mulSwap v k h2lt) h3lt h4lt hk1
    exact (congrArg (fun p => mulSwap p (k + 2 - 1) h3lt) h1).trans h2
  have hu2_eq : mulSwap (mulSwap u (k + 2 - 2) h1lt) (k + 2 - 1) h3lt =
                mulSwap (mulSwap u k h2lt) (k + 1) h4lt := by
    have h1 := mulSwap_congr_idx u h1lt h2lt hk2
    have h2 := mulSwap_congr_idx (mulSwap u k h2lt) h3lt h4lt hk1
    exact (congrArg (fun p => mulSwap p (k + 2 - 1) h3lt) h1).trans h2
  have hu1_eq : mulSwap u (k + 2 - 1) h3lt = mulSwap u (k + 1) h4lt :=
    mulSwap_congr_idx u h3lt h4lt hk1
  have hu0_eq : mulSwap u (k + 2 - 2) h1lt = mulSwap u k h2lt :=
    mulSwap_congr_idx u h1lt h2lt hk2
  have hc := Rtilde_case_pos2 (n := k + 2) (Nat.le_add_left 2 k) u v hpos'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h' := hc.1 (by rw [hf2]; exact h); rw [hv_eq, hu2_eq] at h'; exact h'
  · intro h; have h' := hc.2.1 (by rw [hf1]; exact h); rw [hv_eq, hu1_eq] at h'; exact h'
  · intro h0 hgt; have h' := hc.2.2.1 h0 (by rw [hf1, hf2]; exact hgt); rw [hv_eq, hu0_eq] at h'; exact h'
  · intro h0 hlt; have h' := hc.2.2.2.1 h0 (by rw [hf1, hf2]; exact hlt); rw [hv_eq, hu0_eq] at h'; exact h'
  · intro h2 h1 h0; exact hc.2.2.2.2 (by rw [hf2]; exact h2) (by rw [hf1]; exact h1) h0

theorem part1_case3_pos0_lt_clean {k : Nat} (u v2 : Perm (k + 3))
    (hu0 : u.toFun ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩)
    (hv2f : v2.toFun ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩)
    (hpsi : IsZeroOrFibProd (Psi 1 (restrictPerm u hu0) (restrictPerm v2 hv2f))) :
    IsZeroOrFibProd (polyMulQ (polyAdd (Rtilde (mulSwap u k (by omega)) v2) (polyMulQ (Rtilde u v2)))) := by
  have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
  obtain ⟨huf', hreq⟩ := restrict_mulSwap_eq u hu0 (i := k) hk1
  rw [Rtilde_restrict _ _ huf' hv2f, Rtilde_restrict _ _ hu0 hv2f, hreq]
  have hpsi1 : polyAdd (Rtilde (mulSwap (restrictPerm u hu0) k hk1) (restrictPerm v2 hv2f))
                       (polyMulQ (Rtilde (restrictPerm u hu0) (restrictPerm v2 hv2f))) =
               Psi 1 (restrictPerm u hu0) (restrictPerm v2 hv2f) := by
    unfold Psi
    simp only [Nat.sub_self, qFibP, polyOne_mul, polyMulQ_mul]
  rw [hpsi1]
  exact isZeroOrFibProd_mulQ hpsi

/-- Inductive step (Part 1): Given both inductive hypotheses at size `r`,
    prove `IsZeroOrFibProd (Rtilde u v)` for all `u, v : Perm (r + 1)` with `InW v`. -/
theorem main_step_R (r : Nat)
    (ihR : ∀ (u v : Perm r), InW v → IsZeroOrFibProd (Rtilde u v))
    (ihPsi : ∀ (k : Nat), r = k + 2 →
      ∀ (m : Nat), 1 ≤ m → ∀ (u v : Perm (k + 2)), InW v →
      (u.toFun ⟨k, by omega⟩).val < (u.toFun ⟨k + 1, by omega⟩).val →
      IsZeroOrFibProd (Psi m u v))
    (u v : Perm (r + 1)) (hv : InW v) :
    IsZeroOrFibProd (Rtilde u v) := by
  rcases pos_last_inW v hv with hv0 | ⟨hr1, hv1⟩ | ⟨hr2, hv2⟩
  · -- Case 1: v(r) = r
    by_cases hu0 : u.toFun ⟨r, by omega⟩ = ⟨r, by omega⟩
    · rw [Rtilde_restrict u v hu0 hv0]
      exact ihR _ _ (restrict_inW v hv hv0)
    · rw [Rtilde_eq_zero_of_fix_last (coxLen v) u v rfl hv0 hu0]
      exact isZeroOrFibProd_zero
  · -- Case 2: v(r - 1) = r
    have hrm1_lt : (r - 1) + 1 < r + 1 := by omega
    have hr_lt : r < r + 1 := Nat.lt_succ_self r
    have hr_eq : (⟨r, hr_lt⟩ : Fin (r + 1)) = ⟨(r - 1) + 1, hrm1_lt⟩ := Fin.ext (by dsimp only; omega)
    obtain ⟨hv1f, hv1W⟩ := step1_inW hr1 v hv hv1
    have hcase := Rtilde_case_pos1 hr1 u v hv1
    by_cases hu1 : u.toFun ⟨r - 1, Nat.lt_of_succ_lt hrm1_lt⟩ = ⟨r, hr_lt⟩
    · rw [hcase.1 hu1]
      have huf : (mulSwap u (r - 1) hrm1_lt).toFun ⟨r, hr_lt⟩ = ⟨r, hr_lt⟩ :=
        (congrArg (mulSwap u (r - 1) hrm1_lt).toFun hr_eq).trans ((mulSwap_at_i1 u (r - 1) hrm1_lt).trans hu1)
      rw [Rtilde_restrict _ _ huf hv1f]
      exact ihR _ _ hv1W
    · by_cases hu0 : u.toFun ⟨r, hr_lt⟩ = ⟨r, hr_lt⟩
      · rw [hcase.2.1 hu0, Rtilde_restrict _ _ hu0 hv1f]
        exact isZeroOrFibProd_mulQ (ihR _ _ hv1W)
      · rw [hcase.2.2 hu1 hu0]
        exact isZeroOrFibProd_zero
  · -- Case 3: v(r - 2) = r
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    have hk0 : k < k + 3 := by omega
    have hk1 : k + 1 < k + 3 := by omega
    have hk2 : k + 2 < k + 3 := Nat.lt_succ_self (k + 2)
    have hne01 : k ≠ k + 1 := by omega
    have hne20 : k + 2 ≠ k := by omega
    have hne21 : k + 2 ≠ k + 1 := by omega
    have hv2' : v.toFun ⟨k, hk0⟩ = ⟨k + 2, hk2⟩ := by
      have : (⟨k + 2 - 2, by omega⟩ : Fin (k + 3)) = ⟨k, hk0⟩ := Fin.ext (Nat.add_sub_cancel k 2)
      rw [← this]; exact hv2
    obtain ⟨hv2f, hv2W⟩ := step2_inW_add2 v hv hv2'
    have hcase := Rtilde_case_pos2_add2 u v hv2'
    by_cases hu2 : u.toFun ⟨k, hk0⟩ = ⟨k + 2, hk2⟩
    · rw [hcase.1 hu2]
      have huf : (mulSwap (mulSwap u k hk1) (k + 1) hk2).toFun ⟨k + 2, hk2⟩ = ⟨k + 2, hk2⟩ := by
        rw [mulSwap_at_i1, mulSwap_at_i1, hu2]
      rw [Rtilde_restrict _ _ huf hv2f]
      exact ihR _ _ hv2W
    · by_cases hu1 : u.toFun ⟨k + 1, hk1⟩ = ⟨k + 2, hk2⟩
      · rw [hcase.2.1 hu1]
        have huf : (mulSwap u (k + 1) hk2).toFun ⟨k + 2, hk2⟩ = ⟨k + 2, hk2⟩ := by
          rw [mulSwap_at_i1, hu1]
        rw [Rtilde_restrict _ _ huf hv2f]
        exact isZeroOrFibProd_mulQ (ihR _ _ hv2W)
      · by_cases hu0 : u.toFun ⟨k + 2, hk2⟩ = ⟨k + 2, hk2⟩
        · have hne := u.val_ne hk0 hk1 hne01
          by_cases hgt : (u.toFun ⟨k + 1, hk1⟩).val < (u.toFun ⟨k, hk0⟩).val
          · rw [hcase.2.2.1 hu0 hgt]
            have huf : (mulSwap u k hk1).toFun ⟨k + 2, hk2⟩ = ⟨k + 2, hk2⟩ := by
              rw [mulSwap_at_other_mk u k hk1 (k + 2) hk2 hne20 hne21, hu0]
            rw [Rtilde_restrict _ _ huf hv2f]
            exact isZeroOrFibProd_mulQ (ihR _ _ hv2W)
          · have hlt : (u.toFun ⟨k, hk0⟩).val < (u.toFun ⟨k + 1, hk1⟩).val :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hgt) hne
            rw [hcase.2.2.2.1 hu0 hlt]
            have hlt_r : ((restrictPerm u hu0).toFun ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩).val <
                         ((restrictPerm u hu0).toFun ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).val := hlt
            exact part1_case3_pos0_lt_clean u _ hu0 hv2f (ihPsi k rfl 1 (Nat.le_refl 1) _ _ hv2W hlt_r)
        · rw [hcase.2.2.2.2 hu2 hu1 hu0]
          exact isZeroOrFibProd_zero

/-- Inductive step (Part 2): Given both inductive hypotheses at size `k + 1`,
    prove `IsZeroOrFibProd (Psi m u v)` for all `u, v : Perm (k + 2)` with `InW v` and `u(k) < u(k+1)`. -/
theorem main_step_Psi (k : Nat)
    (ihR : ∀ (u v : Perm (k + 1)), InW v → IsZeroOrFibProd (Rtilde u v))
    (ihPsi : ∀ (j : Nat), k + 1 = j + 2 →
      ∀ (m : Nat), 1 ≤ m → ∀ (u v : Perm (j + 2)), InW v →
      (u.toFun ⟨j, by omega⟩).val < (u.toFun ⟨j + 1, by omega⟩).val →
      IsZeroOrFibProd (Psi m u v))
    (m : Nat) (hm : 1 ≤ m) (u v : Perm (k + 2)) (hv : InW v)
    (hult : (u.toFun ⟨k, by omega⟩).val < (u.toFun ⟨k + 1, by omega⟩).val) :
    IsZeroOrFibProd (Psi m u v) := by
  unfold Psi
  rcases pos_last_inW v hv with hv0 | ⟨_, hv1⟩ | ⟨hk1, hv2⟩
  · -- Case I: v(k + 1) = k + 1
    by_cases hu0 : u.toFun ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩
    · have hune : (mulSwap u k (by omega)).toFun ⟨k + 1, by omega⟩ ≠ ⟨k + 1, by omega⟩ := by
        rw [mulSwap_at_i1]
        intro heq
        have h1 : (u.toFun ⟨k, by omega⟩).val = k + 1 := congrArg Fin.val heq
        have h2 : (u.toFun ⟨k + 1, by omega⟩).val = k + 1 := congrArg Fin.val hu0
        have hne := u.val_ne (by omega : k < k + 2) (by omega : k + 1 < k + 2) (by omega)
        exact hne (h1.trans h2.symm)
      rw [Rtilde_eq_zero_of_fix_last (coxLen v) (mulSwap u k (by omega)) v rfl hv0 hune,
          polyMul_zero, polyZero_add, Rtilde_restrict u v hu0 hv0]
      exact isZeroOrFibProd_mul_qFibP m (ihR _ _ (restrict_inW v hv hv0))
    · have hu1 : u.toFun ⟨k, by omega⟩ ≠ ⟨k + 1, by omega⟩ := by
        intro heq
        have hlt := (u.toFun ⟨k + 1, by omega⟩).isLt
        rw [heq] at hult; dsimp only at hult; omega
      have hune : (mulSwap u k (by omega)).toFun ⟨k + 1, by omega⟩ ≠ ⟨k + 1, by omega⟩ := by
        rw [mulSwap_at_i1]; exact hu1
      rw [Rtilde_eq_zero_of_fix_last (coxLen v) (mulSwap u k (by omega)) v rfl hv0 hune,
          Rtilde_eq_zero_of_fix_last (coxLen v) u v rfl hv0 hu0,
          polyMul_zero, polyMul_zero, polyAdd_zero]
      exact isZeroOrFibProd_zero
  · -- Case II: v(k) = k + 1
    have hk_lt : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
    have hk0_lt : k < k + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self k)
    have hk1_lt : (k + 1) - 1 < k + 2 := by omega
    have hk1_eq : (⟨(k + 1) - 1, hk1_lt⟩ : Fin (k + 2)) = ⟨k, hk0_lt⟩ := Fin.ext (Nat.add_sub_cancel k 1)
    have hfib : polyAdd (polyMulQ (qFibP m)) (qFibP (m - 1)) = qFibP (m + 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      exact (qFibP_succ_succ t).symm
    have hv1' : v.toFun ⟨(k + 1) - 1, hk1_lt⟩ = ⟨k + 1, hk_lt⟩ := hv1
    obtain ⟨hv1f, hv1W⟩ := step1_inW (Nat.le_add_left 1 k) v hv hv1'
    have hcase_u := Rtilde_case_pos1 (Nat.le_add_left 1 k) u v hv1'
    have hcase_us := Rtilde_case_pos1 (Nat.le_add_left 1 k) (mulSwap u k hk_lt) v hv1'
    by_cases hu0 : u.toFun ⟨k + 1, hk_lt⟩ = ⟨k + 1, hk_lt⟩
    · have hus_pos1 : (mulSwap u k hk_lt).toFun ⟨(k + 1) - 1, hk1_lt⟩ = ⟨k + 1, hk_lt⟩ := by
        rw [hk1_eq, mulSwap_at_i u k hk_lt, hu0]
      have heq1 : Rtilde (mulSwap u k hk_lt) v = Rtilde u (mulSwap v ((k + 1) - 1) hk_lt) :=
        (hcase_us.1 hus_pos1).trans
          (congrArg (fun x => Rtilde x (mulSwap v ((k + 1) - 1) hk_lt))
            ((mulSwap_congr_idx _ _ _ (Nat.add_sub_cancel k 1)).trans (mulSwap_invol u k hk_lt)))
      have heq2 : Rtilde u v = polyMulQ (Rtilde u (mulSwap v ((k + 1) - 1) hk_lt)) := hcase_u.2.1 hu0
      rw [heq1, heq2, polyMul_mulQ, ← polyMulQ_mul, ← polyAdd_mul, polyAdd_comm, hfib, Rtilde_restrict u _ hu0 hv1f]
      exact isZeroOrFibProd_mul_qFibP (m + 1) (ihR _ _ hv1W)
    · have hu1 : u.toFun ⟨(k + 1) - 1, hk1_lt⟩ ≠ ⟨k + 1, hk_lt⟩ := by
        intro heq
        have hval : (u.toFun ⟨k, hk0_lt⟩).val = k + 1 := by
          rw [hk1_eq] at heq; exact congrArg Fin.val heq
        have hlt := (u.toFun ⟨k + 1, hk_lt⟩).isLt
        have h1 : k + 1 < (u.toFun ⟨k + 1, hk_lt⟩).val :=
          Eq.mp (congrArg (· < (u.toFun ⟨k + 1, hk_lt⟩).val) hval) hult
        exact Nat.lt_irrefl (k + 1) (Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hlt))
      have hus1 : (mulSwap u k hk_lt).toFun ⟨(k + 1) - 1, hk1_lt⟩ ≠ ⟨k + 1, hk_lt⟩ := by
        rw [hk1_eq, mulSwap_at_i u k hk_lt]; exact hu0
      have hus0 : (mulSwap u k hk_lt).toFun ⟨k + 1, hk_lt⟩ ≠ ⟨k + 1, hk_lt⟩ := by
        rw [mulSwap_at_i1 u k hk_lt, ← hk1_eq]; exact hu1
      rw [hcase_us.2.2 hus1 hus0, hcase_u.2.2 hu1 hu0, polyMul_zero, polyMul_zero, polyAdd_zero]
      exact isZeroOrFibProd_zero
  · -- Case III: v(k - 1) = k + 1 (here k ≥ 1, so let k = j + 1)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj0 : j < j + 3 := by omega
    have hj1 : j + 1 < j + 3 := by omega
    have hj2 : j + 2 < j + 3 := Nat.lt_succ_self (j + 2)
    have hj_lt2 : j < j + 2 := by omega
    have hj1_lt2 : j + 1 < j + 2 := Nat.lt_succ_self (j + 1)
    have hj_ne1 : j ≠ j + 1 := by omega
    have hj_ne2 : j ≠ j + 2 := by omega
    have hj2_ne0 : j + 2 ≠ j := by omega
    have hj2_ne1 : j + 2 ≠ j + 1 := by omega
    have hm1 : 1 ≤ m + 1 := Nat.le_succ_of_le hm
    have hfib : polyAdd (polyMulQ (qFibP m)) (qFibP (m - 1)) = qFibP (m + 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      exact (qFibP_succ_succ t).symm
    have hv2' : v.toFun ⟨j, hj0⟩ = ⟨j + 2, hj2⟩ := by
      have : (⟨j + 2 - 2, by omega⟩ : Fin (j + 3)) = ⟨j, hj0⟩ := Fin.ext (Nat.add_sub_cancel j 2)
      rw [← this]; exact hv2
    obtain ⟨hv2f, hv2W⟩ := step2_inW_add2 v hv hv2'
    have hcase_u := Rtilde_case_pos2_add2 u v hv2'
    have hcase_us := Rtilde_case_pos2_add2 (mulSwap u (j + 1) hj2) v hv2'
    by_cases hu2 : u.toFun ⟨j, hj0⟩ = ⟨j + 2, hj2⟩
    · -- Subcase IIIa: u(j) = j + 2
      have hus_pos2 : (mulSwap u (j + 1) hj2).toFun ⟨j, hj0⟩ = ⟨j + 2, hj2⟩ := by
        rw [mulSwap_at_other_mk u (j + 1) hj2 j hj0 hj_ne1 hj_ne2, hu2]
      rw [hcase_us.1 hus_pos2, hcase_u.1 hu2]
      have hbraid_u : mulSwap (mulSwap (mulSwap u (j + 1) hj2) j hj1) (j + 1) hj2 =
                      mulSwap (mulSwap (mulSwap u j hj1) (j + 1) hj2) j hj1 :=
        (mulSwap_braid u hj2).symm
      rw [hbraid_u]
      let u' := mulSwap (mulSwap u j hj1) (j + 1) hj2
      have hu'f : u'.toFun ⟨j + 2, hj2⟩ = ⟨j + 2, hj2⟩ := by
        dsimp only [u']; rw [mulSwap_at_i1, mulSwap_at_i1, hu2]
      obtain ⟨hu'sf, hreq⟩ := restrict_mulSwap_eq u' hu'f (i := j) hj1_lt2
      rw [Rtilde_restrict _ _ hu'sf hv2f, Rtilde_restrict _ _ hu'f hv2f, hreq]
      have hlt' : ((restrictPerm u' hu'f).toFun ⟨j, hj_lt2⟩).val <
                  ((restrictPerm u' hu'f).toFun ⟨j + 1, hj1_lt2⟩).val := by
        change (u'.toFun ⟨j, hj0⟩).val < (u'.toFun ⟨j + 1, hj1⟩).val
        dsimp only [u']
        rw [mulSwap_at_other_mk _ (j + 1) hj2 j hj0 hj_ne1 hj_ne2,
            mulSwap_at_i, mulSwap_at_i,
            mulSwap_at_other_mk u j hj1 (j + 2) hj2 hj2_ne0 hj2_ne1]
        exact hult
      exact ihPsi j rfl m hm (restrictPerm u' hu'f) (restrictPerm _ hv2f) hv2W hlt'
    · by_cases hu0 : u.toFun ⟨j + 2, hj2⟩ = ⟨j + 2, hj2⟩
      · -- Subcase IIIc: u(j + 2) = j + 2
        have hus_pos1 : (mulSwap u (j + 1) hj2).toFun ⟨j + 1, hj1⟩ = ⟨j + 2, hj2⟩ := by
          rw [mulSwap_at_i, hu0]
        have h1 : Rtilde (mulSwap u (j + 1) hj2) v =
                  polyMulQ (Rtilde u (mulSwap (mulSwap v j hj1) (j + 1) hj2)) := by
          have h := hcase_us.2.1 hus_pos1
          rw [mulSwap_invol u (j + 1) hj2] at h
          exact h
        rw [h1]
        have hne_jj1 := u.val_ne hj0 hj1 hj_ne1
        by_cases hgt : (u.toFun ⟨j + 1, hj1⟩).val < (u.toFun ⟨j, hj0⟩).val
        · -- Sub-subcase IIIc-1: u(j) > u(j+1) => q * Psi m (u s_j) v2
          rw [hcase_u.2.2.1 hu0 hgt, polyMul_mulQ, polyMul_mulQ, ← polyMulQ_add]
          obtain ⟨huf', hreq⟩ := restrict_mulSwap_eq u hu0 (i := j) hj1_lt2
          rw [Rtilde_restrict u _ hu0 hv2f, Rtilde_restrict _ _ huf' hv2f, hreq]
          have hsw_inv : restrictPerm u hu0 = mulSwap (mulSwap (restrictPerm u hu0) j hj1_lt2) j hj1_lt2 :=
            (mulSwap_invol _ j hj1_lt2).symm
          conv => arg 1; arg 1; arg 1; arg 2; rw [hsw_inv]
          have hlt' : ((mulSwap (restrictPerm u hu0) j hj1_lt2).toFun ⟨j, hj_lt2⟩).val <
                      ((mulSwap (restrictPerm u hu0) j hj1_lt2).toFun ⟨j + 1, hj1_lt2⟩).val := by
            rw [mulSwap_at_i, mulSwap_at_i1]; exact hgt
          exact isZeroOrFibProd_mulQ (ihPsi j rfl m hm _ _ hv2W hlt')
        · -- Sub-subcase IIIc-2: u(j) < u(j+1) => q * Psi (m + 1) u v2
          have hlt_jj1 : (u.toFun ⟨j, hj0⟩).val < (u.toFun ⟨j + 1, hj1⟩).val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hgt) hne_jj1
          rw [hcase_u.2.2.2.1 hu0 hlt_jj1, polyMul_mulQ, polyMul_mulQ, ← polyMulQ_add,
              polyMul_add, polyMul_mulQ, ← polyMulQ_mul]
          rw [polyAdd_comm (polyMul (qFibP m) _), ← polyAdd_assoc,
              polyAdd_comm (polyMul (qFibP (m - 1)) _), ← polyAdd_mul, hfib, polyAdd_comm]
          obtain ⟨huf', hreq⟩ := restrict_mulSwap_eq u hu0 (i := j) hj1_lt2
          rw [Rtilde_restrict _ _ huf' hv2f, Rtilde_restrict u _ hu0 hv2f, hreq]
          have hlt' : ((restrictPerm u hu0).toFun ⟨j, hj_lt2⟩).val <
                      ((restrictPerm u hu0).toFun ⟨j + 1, hj1_lt2⟩).val := hlt_jj1
          exact isZeroOrFibProd_mulQ (ihPsi j rfl (m + 1) hm1 _ _ hv2W hlt')
      · -- Neither u(j), u(j+1), nor u(j+2) is j+2 => both terms vanish
        have hu1 : u.toFun ⟨j + 1, hj1⟩ ≠ ⟨j + 2, hj2⟩ := by
          intro heq
          have hval : (u.toFun ⟨j + 1, hj1⟩).val = j + 2 := congrArg Fin.val heq
          have hlt := (u.toFun ⟨j + 2, hj2⟩).isLt
          have h1 : j + 2 < (u.toFun ⟨j + 2, hj2⟩).val :=
            Eq.mp (congrArg (· < (u.toFun ⟨j + 2, hj2⟩).val) hval) hult
          exact Nat.lt_irrefl (j + 2) (Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hlt))
        have hus2 : (mulSwap u (j + 1) hj2).toFun ⟨j, hj0⟩ ≠ ⟨j + 2, hj2⟩ := by
          rw [mulSwap_at_other_mk u (j + 1) hj2 j hj0 hj_ne1 hj_ne2]; exact hu2
        have hus1 : (mulSwap u (j + 1) hj2).toFun ⟨j + 1, hj1⟩ ≠ ⟨j + 2, hj2⟩ := by
          rw [mulSwap_at_i]; exact hu0
        have hus0 : (mulSwap u (j + 1) hj2).toFun ⟨j + 2, hj2⟩ ≠ ⟨j + 2, hj2⟩ := by
          rw [mulSwap_at_i1]; exact hu1
        rw [hcase_us.2.2.2.2 hus2 hus1 hus0, hcase_u.2.2.2.2 hu2 hu1 hu0,
            polyMul_zero, polyMul_zero, polyAdd_zero]
        exact isZeroOrFibProd_zero

/-- MAIN THEOREM (Mutual Induction on n):
    For ALL n : Nat:
      (1) For all u ∈ S_n and v ∈ W_n, R̃_{u, v}(q) is either 0 or q^g * ∏ P_{h_i}(q).
      (2) If n = k + 2, then for all m ≥ 1, all u ∈ S_{k+2} with u(k) < u(k+1), and all v ∈ W_{k+2},
          Ψ_m(u, v) = P_{m-1}(q) * R̃_{u s_k, v} + P_m(q) * R̃_{u, v} is either 0 or q^g * ∏ P_{h_i}(q). -/
theorem main_induction : ∀ n : Nat,
    (∀ (u v : Perm n), InW v → IsZeroOrFibProd (Rtilde u v)) ∧
    (∀ (k : Nat), n = k + 2 →
      ∀ (m : Nat), 1 ≤ m → ∀ (u v : Perm (k + 2)), InW v →
      (u.toFun ⟨k, by omega⟩).val < (u.toFun ⟨k + 1, by omega⟩).val →
      IsZeroOrFibProd (Psi m u v)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro u v _
      have hu : u = Perm.id 0 := Perm.ext (fun x => Fin.elim0 x)
      have hv : v = Perm.id 0 := Perm.ext (fun x => Fin.elim0 x)
      subst hu; subst hv; rw [Rtilde_refl]; exact isZeroOrFibProd_one
    · intro k hn; omega
  | succ r ih =>
    rcases ih with ⟨ihR, ihPsi⟩
    refine ⟨main_step_R r ihR ihPsi, ?_⟩
    intro k hrk m hm u v hv hult
    have hr_eq : r = k + 1 := by omega
    subst hr_eq
    exact main_step_Psi k ihR ihPsi m hm u v hv hult

/-! ## Section 6: Bruhat Order, Bruhat Lifting, Nonvanishing, v_n, and Final Theorem -/

/-- The permutation v_n = 3 4 ... n 1 2 in S_n (0-indexed: i ↦ (i + 2) mod n for n ≥ 2). -/
def permVn (n : Nat) (hn : 2 ≤ n) : Perm n where
  toFun x := ⟨(x.val + 2) % n, Nat.mod_lt _ (by omega)⟩
  invFun y := ⟨(y.val + n - 2) % n, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    have hx := x.isLt
    by_cases h : x.val + 2 < n
    · rw [Nat.mod_eq_of_lt h]
      have : x.val + 2 + n - 2 = x.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have h1 : (x.val + 2) % n = x.val + 2 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : x.val + 2 - n + n - 2 = x.val := by omega
      rw [this, Nat.mod_eq_of_lt hx]
  right_inv y := by
    apply Fin.ext; dsimp only
    have hy := y.isLt
    by_cases h : y.val < 2
    · have h1 : (y.val + n - 2) % n = y.val + n - 2 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : y.val + n - 2 + 2 = y.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have h1 : (y.val + n - 2) % n = y.val - 2 := by
        have : y.val + n - 2 = (y.val - 2) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : y.val - 2 + 2 = y.val := by omega
      rw [this, Nat.mod_eq_of_lt hy]

/-- v_n lies in W_n for all n ≥ 2. -/
theorem permVn_inW (n : Nat) (hn : 2 ≤ n) : InW (permVn n hn) := by
  intro i
  change (i.val + 2) % n ≤ i.val + 2
  exact Nat.mod_le _ _

/-- Standard Bruhat order on S_n: reflexive-transitive closure of swapping a < b with v(a) > v(b). -/
inductive BruhatLe {n : Nat} : Perm n → Perm n → Prop
  | refl (u : Perm n) : BruhatLe u u
  | step {u v : Perm n} (a b : Fin n) (hab : a.val < b.val)
      (hinv : (v.toFun b).val < (v.toFun a).val)
      (h : BruhatLe u (mulTransp v a b)) : BruhatLe u v

theorem BruhatLe.trans {n : Nat} {u v w : Perm n} (h1 : BruhatLe u v) (h2 : BruhatLe v w) :
    BruhatLe u w := by
  induction h2 with
  | refl => exact h1
  | step a b hab hinv _ ih => exact BruhatLe.step a b hab hinv ih

theorem BruhatLe.mulSwap_left {n : Nat} {u v : Perm n} (h : BruhatLe u v)
    (j : Nat) (hj : j + 1 < n)
    (hdesc : (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val) :
    BruhatLe (mulSwap u j hj) v := by
  have h1 : BruhatLe (mulSwap u j hj) u := by
    rw [mulSwap_eq_mulTransp]
    exact BruhatLe.step ⟨j, by omega⟩ ⟨j + 1, hj⟩ (by dsimp only; omega) hdesc (BruhatLe.refl _)
  exact BruhatLe.trans h1 h

/-- Bruhat Lifting Property: if u ≤ v and v(j) > v(j+1), then
    u s_j ≤ v s_j (if u(j) > u(j+1)) and u ≤ v s_j (if u(j) < u(j+1)). -/
theorem bruhatLe_lift {n : Nat} {u v : Perm n} (h : BruhatLe u v) :
    ∀ (j : Nat) (hj : j + 1 < n),
    (v.toFun ⟨j + 1, hj⟩).val < (v.toFun ⟨j, by omega⟩).val →
    ((u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val → BruhatLe (mulSwap u j hj) (mulSwap v j hj)) ∧
    ((u.toFun ⟨j, by omega⟩).val < (u.toFun ⟨j + 1, hj⟩).val → BruhatLe u (mulSwap v j hj)) := by
  induction h with
  | refl =>
    intro j hj hv
    exact ⟨fun _ => BruhatLe.refl _, fun hlt => by omega⟩
  | @step v a b hab hinv hle ih =>
    intro j hj hv
    -- Helper: if w := mulTransp v a b satisfies w ≤ v s_j, we immediately get both conjuncts!
    have from_direct : BruhatLe (mulTransp v a b) (mulSwap v j hj) →
        ((u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val → BruhatLe (mulSwap u j hj) (mulSwap v j hj)) ∧
        ((u.toFun ⟨j, by omega⟩).val < (u.toFun ⟨j + 1, hj⟩).val → BruhatLe u (mulSwap v j hj)) := by
      intro hdir
      have huv' : BruhatLe u (mulSwap v j hj) := BruhatLe.trans hle hdir
      exact ⟨fun hud => BruhatLe.mulSwap_left huv' j hj hud, fun _ => huv'⟩
    -- Helper: if w(j) > w(j+1) and w s_j ≤ v s_j, IH gives both conjuncts!
    have from_ih : ((mulTransp v a b).toFun ⟨j + 1, hj⟩).val < ((mulTransp v a b).toFun ⟨j, by omega⟩).val →
        BruhatLe (mulSwap (mulTransp v a b) j hj) (mulSwap v j hj) →
        ((u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val → BruhatLe (mulSwap u j hj) (mulSwap v j hj)) ∧
        ((u.toFun ⟨j, by omega⟩).val < (u.toFun ⟨j + 1, hj⟩).val → BruhatLe u (mulSwap v j hj)) := by
      intro hwdesc hstep
      have hih := ih j hj hwdesc
      exact ⟨fun hud => BruhatLe.trans (hih.1 hud) hstep, fun hua => BruhatLe.trans (hih.2 hua) hstep⟩
    -- Case analysis on position of a < b relative to j, j+1
    by_cases ha_j : a.val = j
    · have hae : a = ⟨j, by omega⟩ := Fin.ext ha_j
      by_cases hb_j1 : b.val = j + 1
      · -- {a, b} = {j, j+1} => mulTransp v a b = mulSwap v j hj
        apply from_direct
        have hbe : b = ⟨j + 1, hj⟩ := Fin.ext hb_j1
        have heq : mulTransp v a b = mulSwap v j hj := by
          rw [mulSwap_eq_mulTransp, hae, hbe]
        rw [heq]; exact BruhatLe.refl _
      · -- a = j, b > j + 1
        have hbg : j + 1 < b.val := by omega
        have hne_bj1 : (v.toFun b).val ≠ (v.toFun ⟨j + 1, hj⟩).val := by
          intro h; have := congrArg Fin.val (v.inj (Fin.ext h)); dsimp only at this; omega
        by_cases hcmp : (v.toFun ⟨j + 1, hj⟩).val < (v.toFun b).val
        · apply from_ih
          · have h1 : (mulTransp v a b).toFun ⟨j, by omega⟩ = v.toFun b := by
              simp [mulTransp, swapTwoFin, hae.symm]
            have h2 : (mulTransp v a b).toFun ⟨j + 1, hj⟩ = v.toFun ⟨j + 1, hj⟩ := by
              have hne1 : (⟨j + 1, hj⟩ : Fin n) ≠ a := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              have hne2 : (⟨j + 1, hj⟩ : Fin n) ≠ b := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              simp [mulTransp, swapTwoFin, hne1, hne2]
            rw [h1, h2]; exact hcmp
          · have hswa : swapFin j hj a = ⟨j + 1, hj⟩ := by simp [swapFin, ha_j]
            have hswb : swapFin j hj b = b := by simp [swapFin, show b.val ≠ j by omega, show b.val ≠ j + 1 by omega]
            rw [mulSwap_mulTransp_conj, hswa, hswb]
            have hinv' : ((mulSwap v j hj).toFun b).val < ((mulSwap v j hj).toFun ⟨j + 1, hj⟩).val := by
              rw [mulSwap_at_i1, mulSwap_at_other v j hj b (by omega) (by omega), ← hae]; exact hinv
            exact BruhatLe.step ⟨j + 1, hj⟩ b (by dsimp only; omega) hinv' (BruhatLe.refl _)
        · -- v(b) < v(j+1) < v(j): direct 2-step w < (v s_j) t_{j, b} < v s_j
          apply from_direct
          have hvb_lt : (v.toFun b).val < (v.toFun ⟨j + 1, hj⟩).val := by omega
          have h1 : ((mulSwap v j hj).toFun b).val < ((mulSwap v j hj).toFun ⟨j, by omega⟩).val := by
            rw [mulSwap_at_i, mulSwap_at_other v j hj b (by omega) (by omega)]; exact hvb_lt
          let w1 := mulTransp (mulSwap v j hj) ⟨j, by omega⟩ b
          have h2 : (w1.toFun b).val < (w1.toFun ⟨j + 1, hj⟩).val := by
            have hne1 : (⟨j + 1, hj⟩ : Fin n) ≠ ⟨j, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hne2 : (⟨j + 1, hj⟩ : Fin n) ≠ b := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hne3 : b ≠ ⟨j, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp only [w1, mulTransp, swapTwoFin, hne1, hne2, hne3, ↓reduceIte, mulSwap_at_i, mulSwap_at_i1]
            exact hv
          have heq : mulTransp w1 ⟨j + 1, hj⟩ b = mulTransp v a b := by
            have h := mulTransp_two_step_right v j hj b (by omega) (by omega)
            exact h.trans (congrArg (fun p => mulTransp v p b) hae.symm)
          exact BruhatLe.step ⟨j, by omega⟩ b (by dsimp only; omega) h1
            (BruhatLe.step ⟨j + 1, hj⟩ b (by dsimp only; omega) h2 (by rw [heq]; exact BruhatLe.refl _))
    · by_cases ha_j1 : a.val = j + 1
      · -- a = j + 1, b > j + 1: v(b) < v(j+1) < v(j)
        have hae : a = ⟨j + 1, hj⟩ := Fin.ext ha_j1
        have hbg : j + 1 < b.val := by omega
        apply from_ih
        · have h1 : (mulTransp v a b).toFun ⟨j, by omega⟩ = v.toFun ⟨j, by omega⟩ := by
            have hne1 : (⟨j, by omega⟩ : Fin n) ≠ a := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hne2 : (⟨j, by omega⟩ : Fin n) ≠ b := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp [mulTransp, swapTwoFin, hne1, hne2]
          have h2 : (mulTransp v a b).toFun ⟨j + 1, hj⟩ = v.toFun b := by
            simp [mulTransp, swapTwoFin, hae.symm]
          rw [h1, h2]
          have hinv' : (v.toFun b).val < (v.toFun ⟨j + 1, hj⟩).val := by rw [← hae]; exact hinv
          omega
        · have hswa : swapFin j hj a = ⟨j, by omega⟩ := by
            simp [swapFin, ha_j1, show j + 1 ≠ j by omega]
          have hswb : swapFin j hj b = b := by simp [swapFin, show b.val ≠ j by omega, show b.val ≠ j + 1 by omega]
          rw [mulSwap_mulTransp_conj, hswa, hswb]
          have hinv' : ((mulSwap v j hj).toFun b).val < ((mulSwap v j hj).toFun ⟨j, by omega⟩).val := by
            rw [mulSwap_at_i, mulSwap_at_other v j hj b (by omega) (by omega), ← hae]; exact hinv
          exact BruhatLe.step ⟨j, by omega⟩ b (by dsimp only; omega) hinv' (BruhatLe.refl _)
      · by_cases hb_j : b.val = j
        · -- a < j, b = j: v(j+1) < v(j) < v(a)
          have hbe : b = ⟨j, by omega⟩ := Fin.ext hb_j
          have hal : a.val < j := by omega
          apply from_ih
          · have h1 : (mulTransp v a b).toFun ⟨j, by omega⟩ = v.toFun a := by
              have hba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
              simp [mulTransp, swapTwoFin, hbe.symm, hba]
            have h2 : (mulTransp v a b).toFun ⟨j + 1, hj⟩ = v.toFun ⟨j + 1, hj⟩ := by
              have hne1 : (⟨j + 1, hj⟩ : Fin n) ≠ a := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              have hne2 : (⟨j + 1, hj⟩ : Fin n) ≠ b := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              simp [mulTransp, swapTwoFin, hne1, hne2]
            rw [h1, h2]
            have hinv' : (v.toFun ⟨j, by omega⟩).val < (v.toFun a).val := by rw [← hbe]; exact hinv
            omega
          · have hswa : swapFin j hj a = a := by simp [swapFin, show a.val ≠ j by omega, show a.val ≠ j + 1 by omega]
            have hswb : swapFin j hj b = ⟨j + 1, hj⟩ := by simp [swapFin, hb_j]
            rw [mulSwap_mulTransp_conj, hswa, hswb]
            have hinv' : ((mulSwap v j hj).toFun ⟨j + 1, hj⟩).val < ((mulSwap v j hj).toFun a).val := by
              rw [mulSwap_at_i1, mulSwap_at_other v j hj a (by omega) (by omega), ← hbe]; exact hinv
            exact BruhatLe.step a ⟨j + 1, hj⟩ (by dsimp only; omega) hinv' (BruhatLe.refl _)
        · by_cases hb_j1 : b.val = j + 1
          · -- a < j, b = j + 1: v(a) > v(j+1) and v(j) > v(j+1)
            have hbe : b = ⟨j + 1, hj⟩ := Fin.ext hb_j1
            have hal : a.val < j := by omega
            have hne_aj : (v.toFun a).val ≠ (v.toFun ⟨j, by omega⟩).val := by
              intro h; have := congrArg Fin.val (v.inj (Fin.ext h)); dsimp only at this; omega
            by_cases hcmp : (v.toFun a).val < (v.toFun ⟨j, by omega⟩).val
            · apply from_ih
              · have h1 : (mulTransp v a b).toFun ⟨j, by omega⟩ = v.toFun ⟨j, by omega⟩ := by
                  have hne1 : (⟨j, by omega⟩ : Fin n) ≠ a := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                  have hne2 : (⟨j, by omega⟩ : Fin n) ≠ b := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                  simp [mulTransp, swapTwoFin, hne1, hne2]
                have h2 : (mulTransp v a b).toFun ⟨j + 1, hj⟩ = v.toFun a := by
                  have hba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
                  simp [mulTransp, swapTwoFin, hbe.symm, hba]
                rw [h1, h2]; exact hcmp
              · have hswa : swapFin j hj a = a := by simp [swapFin, show a.val ≠ j by omega, show a.val ≠ j + 1 by omega]
                have hswb : swapFin j hj b = ⟨j, by omega⟩ := by
                  simp [swapFin, hb_j1, show j + 1 ≠ j by omega]
                rw [mulSwap_mulTransp_conj, hswa, hswb]
                have hinv' : ((mulSwap v j hj).toFun ⟨j, by omega⟩).val < ((mulSwap v j hj).toFun a).val := by
                  rw [mulSwap_at_i, mulSwap_at_other v j hj a (by omega) (by omega), ← hbe]; exact hinv
                exact BruhatLe.step a ⟨j, by omega⟩ (by dsimp only; omega) hinv' (BruhatLe.refl _)
            · -- v(j+1) < v(j) < v(a): direct 2-step w < (v s_j) t_{a, j+1} < v s_j
              apply from_direct
              have hvj_lt : (v.toFun ⟨j, by omega⟩).val < (v.toFun a).val := by omega
              have h1 : ((mulSwap v j hj).toFun ⟨j + 1, hj⟩).val < ((mulSwap v j hj).toFun a).val := by
                rw [mulSwap_at_i1, mulSwap_at_other v j hj a (by omega) (by omega)]; exact hvj_lt
              let w1 := mulTransp (mulSwap v j hj) a ⟨j + 1, hj⟩
              have h2 : (w1.toFun ⟨j, by omega⟩).val < (w1.toFun a).val := by
                have hne1 : (⟨j, by omega⟩ : Fin n) ≠ a := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                have hne2 : (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                simp only [w1, mulTransp, swapTwoFin, hne1, hne2, ↓reduceIte, mulSwap_at_i, mulSwap_at_i1]
                exact hv
              have heq : mulTransp w1 a ⟨j, by omega⟩ = mulTransp v a b := by
                have h := mulTransp_two_step_left v j hj a (by omega) (by omega)
                exact h.trans (congrArg (fun p => mulTransp v a p) hbe.symm)
              exact BruhatLe.step a ⟨j + 1, hj⟩ (by dsimp only; omega) h1
                (BruhatLe.step a ⟨j, by omega⟩ (by dsimp only; omega) h2 (by rw [heq]; exact BruhatLe.refl _))
          · -- {a, b} disjoint from {j, j+1}
            apply from_ih
            · have hne1 : (⟨j, by omega⟩ : Fin n) ≠ a := fun h => ha_j (congrArg Fin.val h).symm
              have hne2 : (⟨j, by omega⟩ : Fin n) ≠ b := fun h => hb_j (congrArg Fin.val h).symm
              have hne3 : (⟨j + 1, hj⟩ : Fin n) ≠ a := fun h => ha_j1 (congrArg Fin.val h).symm
              have hne4 : (⟨j + 1, hj⟩ : Fin n) ≠ b := fun h => hb_j1 (congrArg Fin.val h).symm
              simp only [mulTransp, swapTwoFin, hne1, hne2, hne3, hne4, ↓reduceIte]
              exact hv
            · have hswa : swapFin j hj a = a := by simp [swapFin, ha_j, ha_j1]
              have hswb : swapFin j hj b = b := by simp [swapFin, hb_j, hb_j1]
              rw [mulSwap_mulTransp_conj, hswa, hswb]
              have hinv' : ((mulSwap v j hj).toFun b).val < ((mulSwap v j hj).toFun a).val := by
                rw [mulSwap_at_other v j hj b hb_j hb_j1, mulSwap_at_other v j hj a ha_j ha_j1]
                exact hinv
              exact BruhatLe.step a b hab hinv' (BruhatLe.refl _)

/-- Every coefficient of R̃_{u, v}(q) is nonnegative. -/
theorem Rtilde_nonneg {n : Nat} : ∀ L (u v : Perm n), coxLen v = L → ∀ d, 0 ≤ Rtilde u v d := by
  intro L
  refine strong_ind (P := fun L => ∀ (u v : Perm n), coxLen v = L → ∀ d, 0 ≤ Rtilde u v d) ?_ L
  intro L ih u v hvlen d
  by_cases hvid : v = Perm.id n
  · subst hvid; rw [Rtilde_eq_id]
    cases permEqb u (Perm.id n)
    · exact Int.le_refl 0
    · simp only [↓reduceIte, polyOne]; split <;> omega
  · obtain ⟨j, hj, hjdesc⟩ := exists_descent_of_ne_id v hvid
    rw [Rtilde_descent L u v hvlen j hj hjdesc]
    have hlen' : coxLen (mulSwap v j hj) < L := by
      have := coxLen_mulSwap_of_gt v hj hjdesc; omega
    have h1 := ih _ hlen' (mulSwap u j hj) (mulSwap v j hj) rfl
    have h2 := ih _ hlen' u (mulSwap v j hj) rfl
    split
    · exact h1 d
    · dsimp only [polyAdd, polyMulQ]
      have ha := h1 d
      cases d with
      | zero => simp only [beq_self_eq_true, ↓reduceIte]; omega
      | succ k =>
        have hb := h2 k
        simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; omega

/-- For σ ≤ τ in Bruhat order, R̃_{σ, τ}(q) has a strictly positive coefficient (hence ≠ 0). -/
theorem Rtilde_pos_of_bruhatLe {n : Nat} :
    ∀ L (u v : Perm n), coxLen v = L → BruhatLe u v → ∃ d, 0 < Rtilde u v d := by
  intro L
  refine strong_ind (P := fun L => ∀ (u v : Perm n), coxLen v = L → BruhatLe u v → ∃ d, 0 < Rtilde u v d) ?_ L
  intro L ih u v hvlen hle
  by_cases hvid : v = Perm.id n
  · subst hvid
    -- If u ≤ id then u = id (no step from id exists since id has no inversions)
    have huid : u = Perm.id n := by
      cases hle with
      | refl => rfl
      | step a b hab hinv _ =>
        change b.val < a.val at hinv; omega
    subst huid; rw [Rtilde_refl]; exact ⟨0, by decide⟩
  · obtain ⟨j, hj, hjdesc⟩ := exists_descent_of_ne_id v hvid
    rw [Rtilde_descent L u v hvlen j hj hjdesc]
    have hlen' : coxLen (mulSwap v j hj) < L := by
      have := coxLen_mulSwap_of_gt v hj hjdesc; omega
    have hlift := bruhatLe_lift hle j hj hjdesc
    have hne := u.val_ne (by omega : j < n) hj (by omega)
    by_cases hud : (u.toFun ⟨j + 1, hj⟩).val < (u.toFun ⟨j, by omega⟩).val
    · simp only [hud, ↓reduceIte]
      exact ih _ hlen' (mulSwap u j hj) (mulSwap v j hj) rfl (hlift.1 hud)
    · simp only [hud, ↓reduceIte]
      have hua : (u.toFun ⟨j, by omega⟩).val < (u.toFun ⟨j + 1, hj⟩).val := by omega
      obtain ⟨d, hd⟩ := ih _ hlen' u (mulSwap v j hj) rfl (hlift.2 hua)
      refine ⟨d + 1, ?_⟩
      have hnn := Rtilde_nonneg (coxLen (mulSwap v j hj)) (mulSwap u j hj) (mulSwap v j hj) rfl (d + 1)
      dsimp only [polyAdd, polyMulQ]
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      omega

theorem Rtilde_ne_zero_of_bruhatLe {n : Nat} {u v : Perm n} (hle : BruhatLe u v) :
    Rtilde u v ≠ polyZero := by
  intro heq
  obtain ⟨d, hd⟩ := Rtilde_pos_of_bruhatLe (coxLen v) u v rfl hle
  rw [heq] at hd
  dsimp only [polyZero] at hd
  omega

/-- W_n is downward-closed in Bruhat order! -/
theorem inW_of_bruhatLe {n : Nat} {u v : Perm n} (hle : BruhatLe u v) (hv : InW v) :
    InW u := by
  induction hle with
  | refl => exact hv
  | step a b hab hinv _ ih =>
    apply ih
    intro x
    simp only [mulTransp, swapTwoFin]
    by_cases hx1 : x = a
    · subst hx1; simp only [↓reduceIte]
      have := hv x; omega
    · by_cases hx2 : x = b
      · subst hx2; simp only [hx1, ↓reduceIte]
        have := hv a; omega
      · simp only [hx1, hx2, ↓reduceIte]
        exact hv x

/-- FINAL THEOREM — Complete Resolution of the Chen–Fan–Guo–Zhong 2013 Conjecture (arXiv:1312.2170v1):
    For ALL n ≥ 2 and ALL permutations σ, τ ∈ S_n with σ ≤ τ ≤ v_n = 3 4 ... n 1 2
    in the Bruhat order, the Kazhdan–Lusztig R̃-polynomial R̃_{σ, τ}(q) is a power of q
    times a product of q-Fibonacci polynomials:
      R̃_{σ, τ}(q) = q^g * ∏_{h ∈ hs} P_h(q)  (= q^{g + ∑ hs} * ∏_{h ∈ hs} F_h(q^{-2})). -/
theorem chen_fan_guo_zhong_2013_conjecture (n : Nat) (hn : 2 ≤ n)
    (σ τ : Perm n) (hστ : BruhatLe σ τ) (hτ : BruhatLe τ (permVn n hn)) :
    ∃ (g : Nat) (hs : List Nat), Rtilde σ τ = polyMul (polyPowQ g) (fibListProd hs) := by
  rcases (main_induction n).1 σ τ (inW_of_bruhatLe hτ (permVn_inW n hn)) with hzero | hprod
  · exact absurd hzero (Rtilde_ne_zero_of_bruhatLe hστ)
  · exact hprod

/-! ## Axiom audit -/
#print axioms Rtilde_descent
#print axioms main_induction
#print axioms bruhatLe_lift
#print axioms chen_fan_guo_zhong_2013_conjecture

end Proof1312_2170
