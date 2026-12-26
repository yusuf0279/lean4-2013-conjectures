/-!
# Complete Universal Formal Proof of the Ballantine–Orellana 2013 Lex-Minimality Conjecture
# (and the Non-Covering Corollary for All Type-1 Partitions)

**Reference:** Cristina Ballantine and Rosa Orellana, *Schur-positivity in a Square*,
`arXiv:1310.2930` (October 2013), published in *The Electronic Journal of Combinatorics*
21(3) (2014), #P3.46.

**Conjecture (Lex-Minimality Conjecture, Section 3.3 of `arXiv:1310.2930`):**
If `β` is a partition of type 1 (and in fact, as we prove, for *every* partition `β`),
the smallest partition `η` in lexicographic order such that
$$c^{(\eta^c + \gamma,\, \sigma)}_{\beta'\, \beta^c} \neq 0$$
for some partitions `γ, σ` (with complements taken in any square `(m^m)` with `m ≥ β_1 + ℓ(β)`)
is given by reordering the nonzero row lengths of `β / (β ∩ β')` to form a partition `η_0`.
Moreover, for this `η_0`,
$$c^{(\eta_0^c + \eta_0',\, \emptyset)}_{\beta'\, \beta^c} = 1.$$

**Direct Corollary (Section 3.3 of `arXiv:1310.2930`):**
For every partition `β` of type 1, adding a box at the end of the first column gives
`μ = (β, 1)` with `c^{(\eta_0^c + \eta_0', \emptyset)}_{\mu'\, \mu^c} = 0 < 1 = c^{(\eta_0^c + \eta_0', \emptyset)}_{\beta'\, \beta^c}`,
so `s_{μ'} s_{μ^c} - s_{β'} s_{β^c}` is NOT Schur-positive (`(β, 1)` never covers `β`).

**Architecture (100% self-contained pure Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`):**
1. Partitions (`Part`), conjugate `conj`, intersection `inter`, complement `comp`, dominance `dom`,
   lexicographic order `lexLt`, and row-sorting `rowSort`.
2. Skew semistandard Young tableaux (`SkewSSYT`) and skew Kostka numbers `K_skew`:
   - Ordinary Kostka unitriangularity (`K_{ν,ν} = 1`, `K_{ν,α} = 0` unless `α ⊴ ν`).
   - Skew Kostka column-dominance & uniqueness (`K_{λ'/μ', α} = 0` unless `α ⊴ (rowSort λ μ)'`,
     and `K_{λ'/μ', (rowSort λ μ)'} = 1`).
3. Multivariate polynomials, `e_k`, `h_k`, the generating identity `∑ (-1)^j e_j h_{k-j} = 0`,
   alternants `a_{λ+δ}`, Dual Pieri (`e_k · a_{μ+δ} = ∑_{vert} a_{λ+δ}`), and Pieri
   (`h_k · a_{μ+δ} = ∑_{horiz} a_{λ+δ}`).
4. Schur expansion coefficients `c^λ_{μ,ν}`, adjointness (`K_{λ/μ, α} = ∑ c^λ_{μ,ν} K_{ν,α}`),
   conjugation invariance (`c^λ_{μ,ν} = c^{λ'}_{μ',ν'}`), 180° rotation invariance, and
   disjoint-union factorization `c^{(η^c+γ, σ)}_{β', β^c} = ∑_ρ c^β_{η,ρ} c^{β'}_{γ,σ,ρ}`.
5. Universal proof of the Ballantine–Orellana Lex-Minimality Conjecture and Type-1 non-covering theorem.
-/

namespace Proof1310_2930

/-! ## Section 1: Elementary Summation Helpers -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_zero (f : Nat → Nat) : sumRange f 0 = 0 := rfl

theorem sumRange_succ (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = sumRange f n + f n := rfl

theorem sumRange_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k)]

theorem sumRange_le {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [sumRange_succ, sumRange_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    omega

theorem sumRange_const (c n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange_succ, ih, Nat.succ_mul]

theorem sumRange_zero_tail {f : Nat → Nat} {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ i, m ≤ i → f i = 0) :
    sumRange f n = sumRange f m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0; rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [sumRange_succ, hz k hmk, Nat.add_zero, ih hmk]
    · have : m = k + 1 := by omega
      subst this; rfl

theorem sumRange_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
    sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumRange_zero]
    induction n with
    | zero => rfl
    | succ k ih => rw [sumRange_succ, ← ih, Nat.add_zero]
  | succ k ih =>
    rw [sumRange_succ, ih]
    have hstep : sumRange (fun j => sumRange (fun i => f i j) (k + 1)) n =
        sumRange (fun j => sumRange (fun i => f i j) k + f k j) n := rfl
    rw [hstep, sumRange_add]

theorem sumRange_split (f : Nat → Nat) (k n : Nat) (hkn : k ≤ n) :
    sumRange f n = sumRange f k + sumRange (fun i => f (k + i)) (n - k) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [sumRange_succ, ih hkm, hsub, sumRange_succ]
      have hidx : k + (m - k) = m := by omega
      rw [hidx]; omega
    · have hEq : k = m + 1 := by omega
      subst hEq
      rw [Nat.sub_self, sumRange_zero, Nat.add_zero]
      rfl

/-- Count of `i < n` satisfying `p i = true`. -/
def countRange (p : Nat → Bool) (n : Nat) : Nat :=
  sumRange (fun i => if p i then 1 else 0) n

theorem countRange_le (p : Nat → Bool) (n : Nat) : countRange p n ≤ n := by
  unfold countRange
  have h1 : sumRange (fun i => if p i then 1 else 0) n ≤ sumRange (fun _ => 1) n :=
    sumRange_le (fun i _ => by cases p i <;> decide)
  rw [sumRange_const, Nat.mul_one] at h1
  exact h1

theorem countRange_mono {p q : Nat → Bool} {n : Nat}
    (h : ∀ i < n, p i = true → q i = true) :
    countRange p n ≤ countRange q n := by
  unfold countRange
  apply sumRange_le
  intro i hi
  cases hp : p i
  · exact Nat.zero_le _
  · rw [h i hi hp]; exact Nat.le_refl 1

/-! ## Section 2: Partitions (`Part`), Conjugate, Intersection, Dominance, Lex Order, Row-Sorting -/

/-- An integer partition represented as a weakly decreasing function `Nat → Nat` with finite support. -/
structure Part where
  val : Nat → Nat
  anti : ∀ i, val (i + 1) ≤ val i
  bound : ∃ N, ∀ i, N ≤ i → val i = 0

namespace Part

attribute [local instance] Classical.propDecidable

theorem ext {lam μ : Part} (h : ∀ i, lam.val i = μ.val i) : lam = μ := by
  cases lam; cases μ; simp only [mk.injEq]; funext i; exact h i

theorem anti_le (lam : Part) {i j : Nat} (hij : i ≤ j) : lam.val j ≤ lam.val i := by
  induction j with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hij
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases hik : i ≤ k
    · exact Nat.le_trans (lam.anti k) (ih hik)
    · have : i = k + 1 := by omega
      subst this; exact Nat.le_refl _

/-- The empty partition `∅`. -/
def empty : Part where
  val _ := 0
  anti _ := Nat.le_refl 0
  bound := ⟨0, fun _ _ => rfl⟩

/-- Containment of Young diagrams: `μ ⊆ λ`. -/
def le (μ lam : Part) : Prop := ∀ i, μ.val i ≤ lam.val i

theorem le_refl (lam : Part) : le lam lam := fun _ => Nat.le_refl _

theorem le_trans {a b c : Part} (h1 : le a b) (h2 : le b c) : le a c :=
  fun i => Nat.le_trans (h1 i) (h2 i)

theorem le_antisymm {a b : Part} (h1 : le a b) (h2 : le b a) : a = b :=
  ext (fun i => Nat.le_antisymm (h1 i) (h2 i))

/-- Canonical upper bound on the length of `λ` (chosen via `Classical.choose`). -/
noncomputable def lenBound (lam : Part) : Nat := Classical.choose lam.bound

theorem val_eq_zero_of_lenBound (lam : Part) {i : Nat} (hi : lam.lenBound ≤ i) : lam.val i = 0 :=
  Classical.choose_spec lam.bound i hi

/-- Partial sum `λ_0 + λ_1 + ... + λ_{k-1}`. -/
def partialSum (lam : Part) (k : Nat) : Nat := sumRange lam.val k

/-- Total size `|λ| = ∑_{i ≥ 0} λ_i`. -/
noncomputable def size (lam : Part) : Nat := sumRange lam.val lam.lenBound

theorem size_eq_sumRange (lam : Part) (N : Nat) (hN : ∀ i, N ≤ i → lam.val i = 0) :
    lam.size = sumRange lam.val N := by
  unfold size
  by_cases h : lam.lenBound ≤ N
  · exact (sumRange_zero_tail h (fun i hi => lam.val_eq_zero_of_lenBound hi)).symm
  · exact sumRange_zero_tail (by omega) hN

theorem size_le_of_le {μ lam : Part} (h : le μ lam) : μ.size ≤ lam.size := by
  let N := max μ.lenBound lam.lenBound
  rw [μ.size_eq_sumRange N (fun i hi => μ.val_eq_zero_of_lenBound (Nat.le_trans (Nat.le_max_left _ _) hi))]
  rw [lam.size_eq_sumRange N (fun i hi => lam.val_eq_zero_of_lenBound (Nat.le_trans (Nat.le_max_right _ _) hi))]
  exact sumRange_le (fun i _ => h i)

theorem eq_of_le_of_size_eq {μ lam : Part} (hle : le μ lam) (hsz : μ.size = lam.size) : μ = lam := by
  let N := max μ.lenBound lam.lenBound
  have hNμ : ∀ i, N ≤ i → μ.val i = 0 := fun i hi =>
    μ.val_eq_zero_of_lenBound (Nat.le_trans (Nat.le_max_left _ _) hi)
  have hNlam : ∀ i, N ≤ i → lam.val i = 0 := fun i hi =>
    lam.val_eq_zero_of_lenBound (Nat.le_trans (Nat.le_max_right _ _) hi)
  rw [μ.size_eq_sumRange N hNμ, lam.size_eq_sumRange N hNlam] at hsz
  apply ext
  intro i
  by_cases hi : i < N
  · -- If `μ.val i < lam.val i`, then `sumRange μ.val N < sumRange lam.val N`, contradiction!
    have haux : ∀ n, (∀ j < n, μ.val j ≤ lam.val j) →
        sumRange μ.val n = sumRange lam.val n → ∀ j < n, μ.val j = lam.val j := by
      intro n
      induction n with
      | zero => intro _ _ j hj; omega
      | succ k ih =>
        intro hle' heq' j hj
        rw [sumRange_succ, sumRange_succ] at heq'
        have hsum_le : sumRange μ.val k ≤ sumRange lam.val k :=
          sumRange_le (fun r hr => hle' r (Nat.lt_succ_of_lt hr))
        have hk_le : μ.val k ≤ lam.val k := hle' k (Nat.lt_succ_self k)
        have hsum_eq : sumRange μ.val k = sumRange lam.val k := by omega
        have hk_eq : μ.val k = lam.val k := by omega
        by_cases hjk : j < k
        · exact ih (fun r hr => hle' r (Nat.lt_succ_of_lt hr)) hsum_eq j hjk
        · have : j = k := by omega
          subst this; exact hk_eq
    exact haux N (fun j _ => hle j) hsz i hi
  · rw [hNμ i (by omega), hNlam i (by omega)]

/-- Conjugate (transpose) partition `λ'`: `(conj λ).val c = #{r | c < λ.val r}`. -/
noncomputable def conj (lam : Part) : Part where
  val c := countRange (fun r => decide (c < lam.val r)) lam.lenBound
  anti c := countRange_mono (fun r _ hr => by
    rw [decide_eq_true_eq] at hr ⊢; omega)
  bound := ⟨lam.val 0, fun c hc => by
    dsimp only
    unfold countRange
    have hz : sumRange (fun r => if decide (c < lam.val r) then 1 else 0) lam.lenBound =
              sumRange (fun _ => 0) lam.lenBound := by
      apply sumRange_congr
      intro r _
      have hr : lam.val r ≤ lam.val 0 := lam.anti_le (Nat.zero_le r)
      have hnot : ¬ (c < lam.val r) := by omega
      simp [hnot]
    rw [hz, sumRange_const, Nat.mul_zero]⟩

/-- Helper: if `f` is weakly decreasing, `countRange (c < f ·) N` is the exact threshold `r`. -/
theorem countRange_anti_lt {f : Nat → Nat} (hanti : ∀ i, f (i + 1) ≤ f i)
    (c N : Nat) (hzero : ∀ i, N ≤ i → f i = 0) :
    ∀ r, r < countRange (fun i => decide (c < f i)) N ↔ c < f r := by
  have hanti_le : ∀ {i j}, i ≤ j → f j ≤ f i := by
    intro i j hij
    induction j with
    | zero => have : i = 0 := Nat.eq_zero_of_le_zero hij; subst this; exact Nat.le_refl _
    | succ k ih =>
      by_cases hik : i ≤ k
      · exact Nat.le_trans (hanti k) (ih hik)
      · have : i = k + 1 := by omega
        subst this; exact Nat.le_refl _
  -- First show `countRange` equals the prefix length where `c < f i` holds!
  have hprefix : ∀ n,
      (∀ r < n, r < countRange (fun i => decide (c < f i)) n ↔ c < f r) ∧
      (countRange (fun i => decide (c < f i)) n = n → ∀ r < n, c < f r) := by
    intro n
    induction n with
    | zero => exact ⟨fun r hr => by omega, fun _ r hr => by omega⟩
    | succ k ih =>
      unfold countRange
      rw [sumRange_succ]
      change (∀ r < k + 1, r < countRange (fun i => decide (c < f i)) k + (if decide (c < f k) then 1 else 0) ↔ c < f r) ∧ _
      have hcle : countRange (fun i => decide (c < f i)) k ≤ k := countRange_le _ k
      by_cases hk : c < f k
      · have hallk : ∀ r < k, c < f r := fun r hr =>
          Nat.lt_of_lt_of_le hk (hanti_le (Nat.le_of_lt hr))
        have hcntk : countRange (fun i => decide (c < f i)) k = k := by
          unfold countRange
          have h1 : sumRange (fun i => if decide (c < f i) then 1 else 0) k = sumRange (fun _ => 1) k :=
            sumRange_congr (fun i hi => by simp [hallk i hi])
          rw [h1, sumRange_const, Nat.mul_one]
        rw [hcntk, if_pos (decide_eq_true hk)]
        constructor
        · intro r hr
          constructor
          · intro _; by_cases hrk : r < k
            · exact hallk r hrk
            · have : r = k := by omega
              subst this; exact hk
          · intro _; exact hr
        · intro _ r hr
          by_cases hrk : r < k
          · exact hallk r hrk
          · have : r = k := by omega
            subst this; exact hk
      · rw [if_neg (by simp [hk]), Nat.add_zero]
        constructor
        · intro r hr
          by_cases hrk : r < k
          · exact ih.1 r hrk
          · have : r = k := by omega
            subst this
            constructor
            · intro hlt
              change r < countRange (fun i => decide (c < f i)) r at hlt
              omega
            · intro hcf; exact absurd hcf hk
        · intro hEq
          change countRange (fun i => decide (c < f i)) k = k + 1 at hEq
          omega
  intro r
  by_cases hrN : r < N
  · exact (hprefix N).1 r hrN
  · have hfr : f r = 0 := hzero r (by omega)
    have hle : countRange (fun i => decide (c < f i)) N ≤ N := countRange_le _ N
    constructor
    · intro hlt; omega
    · intro hlt; rw [hfr] at hlt; omega

/-- Master characterization of the conjugate partition: `r < λ'_c ↔ c < λ_r`. -/
theorem conj_lt_iff (lam : Part) (r c : Nat) :
    r < (conj lam).val c ↔ c < lam.val r :=
  countRange_anti_lt lam.anti c lam.lenBound (fun _ hi => lam.val_eq_zero_of_lenBound hi) r

theorem conj_conj (lam : Part) : conj (conj lam) = lam := by
  apply ext
  intro r
  by_cases h : (conj (conj lam)).val r = lam.val r
  · exact h
  · exfalso
    by_cases hlt : (conj (conj lam)).val r < lam.val r
    · have h1 : r < (conj lam).val ((conj (conj lam)).val r) :=
        (conj_lt_iff lam r ((conj (conj lam)).val r)).mpr hlt
      have h2 : (conj (conj lam)).val r < (conj (conj lam)).val r :=
        (conj_lt_iff (conj lam) ((conj (conj lam)).val r) r).mpr h1
      exact Nat.lt_irrefl _ h2
    · have hgt : lam.val r < (conj (conj lam)).val r := by omega
      have h1 : r < (conj lam).val (lam.val r) :=
        (conj_lt_iff (conj lam) (lam.val r) r).mp hgt
      have h2 : lam.val r < lam.val r :=
        (conj_lt_iff lam r (lam.val r)).mp h1
      exact Nat.lt_irrefl _ h2

theorem conj_le_iff {μ lam : Part} : le μ lam ↔ le (conj μ) (conj lam) := by
  have hdir : ∀ {a b : Part}, le a b → le (conj a) (conj b) := by
    intro a b hab c
    by_cases h : (conj a).val c ≤ (conj b).val c
    · exact h
    · exfalso
      have hlt : (conj b).val c < (conj a).val c := by omega
      have h1 : c < a.val ((conj b).val c) := (conj_lt_iff a ((conj b).val c) c).mp hlt
      have h2 : c < b.val ((conj b).val c) := Nat.lt_of_lt_of_le h1 (hab _)
      have h3 : (conj b).val c < (conj b).val c := (conj_lt_iff b ((conj b).val c) c).mpr h2
      exact Nat.lt_irrefl _ h3
  constructor
  · exact hdir
  · intro h
    have := hdir h
    rw [conj_conj, conj_conj] at this
    exact this

/-- Key identity: `partialSum (conj λ) k = ∑_{r < N} min k (λ r)`. -/
theorem partialSum_conj (lam : Part) (k : Nat) :
    (conj lam).partialSum k = sumRange (fun r => min k (lam.val r)) lam.lenBound := by
  unfold partialSum
  change sumRange (fun c => countRange (fun r => decide (c < lam.val r)) lam.lenBound) k = _
  unfold countRange
  rw [sumRange_swap]
  apply sumRange_congr
  intro r _
  have hmin : ∀ m a : Nat, sumRange (fun c => if decide (c < a) then 1 else 0) m = min m a := by
    intro m a
    induction m with
    | zero => simp [sumRange]
    | succ j ih =>
      rw [sumRange_succ, ih]
      by_cases hj : j < a
      · rw [if_pos (decide_eq_true hj)]; omega
      · rw [if_neg (by simp [hj])]; omega
  exact hmin k (lam.val r)

theorem size_conj (lam : Part) : (conj lam).size = lam.size := by
  have hbound : ∀ c, lam.val 0 ≤ c → (conj lam).val c = 0 := by
    intro c hc
    by_cases h0 : (conj lam).val c = 0
    · exact h0
    · exfalso
      have hlt : 0 < (conj lam).val c := by omega
      have h1 : c < lam.val 0 := (conj_lt_iff lam 0 c).mp hlt
      omega
  rw [(conj lam).size_eq_sumRange (lam.val 0) hbound]
  change (conj lam).partialSum (lam.val 0) = lam.size
  rw [partialSum_conj]
  unfold size
  apply sumRange_congr
  intro r _
  have hle : lam.val r ≤ lam.val 0 := lam.anti_le (Nat.zero_le r)
  omega

/-- Intersection of two partitions: `(inter λ μ)_r = min (λ_r) (μ_r)`. -/
def inter (lam μ : Part) : Part where
  val r := min (lam.val r) (μ.val r)
  anti r := by
    dsimp only
    have h1 := lam.anti r
    have h2 := μ.anti r
    omega
  bound := ⟨lam.lenBound, fun r hr => by
    dsimp only
    rw [lam.val_eq_zero_of_lenBound hr]; simp⟩

theorem inter_le_left (lam μ : Part) : le (inter lam μ) lam := fun _ => Nat.min_le_left _ _
theorem inter_le_right (lam μ : Part) : le (inter lam μ) μ := fun _ => Nat.min_le_right _ _

theorem le_inter_iff {ρ lam μ : Part} : le ρ (inter lam μ) ↔ le ρ lam ∧ le ρ μ := by
  constructor
  · intro h; exact ⟨fun r => Nat.le_trans (h r) (Nat.min_le_left _ _),
                    fun r => Nat.le_trans (h r) (Nat.min_le_right _ _)⟩
  · rintro ⟨h1, h2⟩ r
    change ρ.val r ≤ min (lam.val r) (μ.val r)
    have a := h1 r; have b := h2 r; omega

/-- `β ∩ β'` is ALWAYS self-conjugate! -/
theorem conj_inter_self (β : Part) : conj (inter β (conj β)) = inter β (conj β) := by
  apply ext
  intro r
  by_cases h : (conj (inter β (conj β))).val r = (inter β (conj β)).val r
  · exact h
  · exfalso
    have hiff : ∀ c, c < (conj (inter β (conj β))).val r ↔ c < (inter β (conj β)).val r := by
      intro c
      rw [conj_lt_iff]
      change r < min (β.val c) ((conj β).val c) ↔ c < min (β.val r) ((conj β).val r)
      have h1 := conj_lt_iff β r c
      have h2 := conj_lt_iff β c r
      omega
    by_cases hlt : (conj (inter β (conj β))).val r < (inter β (conj β)).val r
    · exact Nat.lt_irrefl _ ((hiff _).mpr hlt)
    · have hgt : (inter β (conj β)).val r < (conj (inter β (conj β))).val r := by omega
      exact Nat.lt_irrefl _ ((hiff _).mp hgt)

/-- Dominance order `μ ⊴ λ`: every prefix sum of `μ` is ≤ the corresponding prefix sum of `λ`. -/
def dom (μ lam : Part) : Prop := ∀ k, μ.partialSum k ≤ lam.partialSum k

/-- Conjugate dominance duality (Gale–Ryser): if `|μ| = |λ|` and `λ' ⊴ μ'`, then `μ ⊴ λ`. -/
theorem dom_of_conj_dom {μ lam : Part} (hsz : μ.size = lam.size) (hdom : dom (conj lam) (conj μ)) :
    dom μ lam := by
  intro k
  let t := lam.val k
  let N := max (max μ.lenBound lam.lenBound) (k + 1)
  have hNμ : ∀ i, N ≤ i → μ.val i = 0 := fun i hi =>
    μ.val_eq_zero_of_lenBound (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hi)
  have hNlam : ∀ i, N ≤ i → lam.val i = 0 := fun i hi =>
    lam.val_eq_zero_of_lenBound (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hi)
  have hkN : k ≤ N := by
    have : k + 1 ≤ N := Nat.le_max_right _ _
    omega
  -- Inequality 1: `∑_{r < k} μ_r ≤ k * t + ∑_{r < N} (μ_r - t)`
  have h1 : μ.partialSum k + sumRange (fun r => min t (μ.val r)) N ≤ k * t + μ.size := by
    rw [μ.size_eq_sumRange N hNμ]
    unfold partialSum
    rw [sumRange_split μ.val k N hkN, sumRange_split (fun r => min t (μ.val r)) k N hkN]
    have ha : sumRange μ.val k + sumRange (fun r => min t (μ.val r)) k ≤ k * t + sumRange μ.val k := by
      have hm : sumRange (fun r => min t (μ.val r)) k ≤ sumRange (fun _ => t) k :=
        sumRange_le (fun r _ => Nat.min_le_left _ _)
      rw [sumRange_const] at hm
      omega
    have hb : sumRange (fun i => min t (μ.val (k + i))) (N - k) ≤ sumRange (fun i => μ.val (k + i)) (N - k) :=
      sumRange_le (fun i _ => Nat.min_le_right _ _)
    omega
  -- Equality 2: `∑_{r < k} lam_r + ∑_{r < N} min t (lam_r) = k * t + |lam|` (since `t = lam_k`!)
  have h2 : lam.partialSum k + sumRange (fun r => min t (lam.val r)) N = k * t + lam.size := by
    rw [lam.size_eq_sumRange N hNlam]
    unfold partialSum
    rw [sumRange_split lam.val k N hkN, sumRange_split (fun r => min t (lam.val r)) k N hkN]
    have ha : sumRange (fun r => min t (lam.val r)) k = k * t := by
      have : sumRange (fun r => min t (lam.val r)) k = sumRange (fun _ => t) k :=
        sumRange_congr (fun r hr => by
          have : t ≤ lam.val r := lam.anti_le (Nat.le_of_lt hr)
          omega)
      rw [this, sumRange_const]
    have hb : sumRange (fun i => min t (lam.val (k + i))) (N - k) = sumRange (fun i => lam.val (k + i)) (N - k) :=
      sumRange_congr (fun i _ => by
        have : lam.val (k + i) ≤ t := lam.anti_le (Nat.le_add_right k i)
        omega)
    rw [ha, hb]; omega
  -- Compare `∑ min t (lam_r) = (conj lam).partialSum t ≤ (conj μ).partialSum t = ∑ min t (μ_r)`!
  have hmin_lam : sumRange (fun r => min t (lam.val r)) N = (conj lam).partialSum t := by
    rw [partialSum_conj]
    exact sumRange_zero_tail (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (fun r hr => by rw [lam.val_eq_zero_of_lenBound hr]; simp)
  have hmin_μ : sumRange (fun r => min t (μ.val r)) N = (conj μ).partialSum t := by
    rw [partialSum_conj]
    exact sumRange_zero_tail (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      (fun r hr => by rw [μ.val_eq_zero_of_lenBound hr]; simp)
  have hdt : (conj lam).partialSum t ≤ (conj μ).partialSum t := hdom t
  rw [hmin_lam] at h2
  rw [hmin_μ] at h1
  omega

/-- Strict lexicographic order on partitions: `η₁ <_{lex} η₂` iff at the first index `k`
    where they differ, `η₁ k < η₂ k`. -/
def lexLt (η₁ η₂ : Part) : Prop :=
  ∃ k, (∀ j < k, η₁.val j = η₂.val j) ∧ η₁.val k < η₂.val k

/-- If every prefix sum of `η₀` is ≤ the corresponding prefix sum of `η`, then `¬ (η <_{lex} η₀)`. -/
theorem not_lexLt_of_dom {η₀ η : Part} (h : dom η₀ η) : ¬ lexLt η η₀ := by
  rintro ⟨k, hpre, hlt⟩
  have heq : η.partialSum k = η₀.partialSum k := sumRange_congr (fun j hj => hpre j hj)
  have hsucc : η₀.partialSum (k + 1) ≤ η.partialSum (k + 1) := h (k + 1)
  unfold partialSum at heq hsucc
  rw [sumRange_succ, sumRange_succ] at hsucc
  omega

/-! ### Row-Sorted Partition `rowSort λ μ` -/

/-- `rowSort λ μ` is the partition obtained by sorting the row lengths `λ_r - μ_r` in
    weakly decreasing order. Defined cleanly via its conjugate:
    `(rowSort λ μ)'_c = #{r | c < λ_r - μ_r}`! -/
noncomputable def rowSortConj (lam μ : Part) : Part where
  val c := countRange (fun r => decide (c < lam.val r - μ.val r)) lam.lenBound
  anti c := countRange_mono (fun r _ hr => by
    rw [decide_eq_true_eq] at hr ⊢; omega)
  bound := ⟨lam.val 0, fun c hc => by
    dsimp only
    unfold countRange
    have hz : sumRange (fun r => if decide (c < lam.val r - μ.val r) then 1 else 0) lam.lenBound =
              sumRange (fun _ => 0) lam.lenBound := by
      apply sumRange_congr
      intro r _
      have hr : lam.val r ≤ lam.val 0 := lam.anti_le (Nat.zero_le r)
      have hnot : ¬ (c < lam.val r - μ.val r) := by omega
      simp [hnot]
    rw [hz, sumRange_const, Nat.mul_zero]⟩

/-- The partition obtained by reordering the nonzero row lengths of `λ / μ` into weakly decreasing order. -/
noncomputable def rowSort (lam μ : Part) : Part := conj (rowSortConj lam μ)

theorem conj_rowSort (lam μ : Part) : conj (rowSort lam μ) = rowSortConj lam μ :=
  conj_conj (rowSortConj lam μ)

theorem partialSum_conj_rowSort (lam μ : Part) (k : Nat) :
    (conj (rowSort lam μ)).partialSum k =
      sumRange (fun r => min k (lam.val r - μ.val r)) lam.lenBound := by
  rw [conj_rowSort]
  unfold partialSum rowSortConj countRange
  dsimp only
  rw [sumRange_swap]
  apply sumRange_congr
  intro r _
  have hmin : ∀ m a : Nat, sumRange (fun c => if decide (c < a) then 1 else 0) m = min m a := by
    intro m a
    induction m with
    | zero => simp [sumRange]
    | succ j ih =>
      rw [sumRange_succ, ih]
      by_cases hj : j < a
      · rw [if_pos (decide_eq_true hj)]; omega
      · rw [if_neg (by simp [hj])]; omega
  exact hmin k (lam.val r - μ.val r)

theorem size_rowSort (lam μ : Part) (hμlam : le μ lam) :
    (rowSort lam μ).size + μ.size = lam.size := by
  unfold rowSort
  rw [size_conj]
  have hbound : ∀ c, lam.val 0 ≤ c → (rowSortConj lam μ).val c = 0 := by
    intro c hc
    unfold rowSortConj countRange; dsimp only
    have hz : sumRange (fun r => if decide (c < lam.val r - μ.val r) then 1 else 0) lam.lenBound =
              sumRange (fun _ => 0) lam.lenBound := by
      apply sumRange_congr
      intro r _
      have hr : lam.val r ≤ lam.val 0 := lam.anti_le (Nat.zero_le r)
      have hnot : ¬ (c < lam.val r - μ.val r) := by omega
      simp [hnot]
    rw [hz, sumRange_const, Nat.mul_zero]
  rw [(rowSortConj lam μ).size_eq_sumRange (lam.val 0) hbound]
  change (rowSortConj lam μ).partialSum (lam.val 0) + μ.size = lam.size
  rw [← conj_rowSort, partialSum_conj_rowSort]
  have hNμ : ∀ i, lam.lenBound ≤ i → μ.val i = 0 := fun i hi => by
    have h1 := hμlam i
    have h2 := lam.val_eq_zero_of_lenBound hi
    omega
  rw [μ.size_eq_sumRange lam.lenBound hNμ]
  unfold size
  rw [← sumRange_add]
  apply sumRange_congr
  intro r _
  have h1 := hμlam r
  have h2 := lam.anti_le (Nat.zero_le r)
  omega

/-- Monotonicity of `rowSort` in the inner partition: if `ρ ⊆ κ ⊆ β`, then `rowSort β κ ⊆ rowSort β ρ`. -/
theorem rowSort_le_of_inner_le {ρ κ β : Part} (hρκ : le ρ κ) :
    le (rowSort β κ) (rowSort β ρ) := by
  rw [conj_le_iff, conj_rowSort, conj_rowSort]
  intro c
  unfold rowSortConj; dsimp only
  apply countRange_mono
  intro r _ hr
  rw [decide_eq_true_eq] at hr ⊢
  have := hρκ r
  omega

theorem dom_of_le {a b : Part} (h : le a b) : dom a b :=
  fun _ => sumRange_le (fun i _ => h i)

/-! ### Finite Enumeration of Subpartitions `subParts lam` -/

/-- Helper: `L.getD i 0 = 0` when `L.length ≤ i`. -/
theorem getD_eq_zero_of_le {L : List Nat} {i : Nat} (hi : L.length ≤ i) : L.getD i 0 = 0 := by
  induction L generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ j => exact ih (by simp at hi; omega)

theorem getD_eq_getElem_lt : ∀ (L : List Nat) (i : Nat) (h : i < L.length), L.getD i 0 = L[i]
  | [], _, h => by simp at h
  | a :: as, 0, _ => rfl
  | a :: as, i + 1, h => getD_eq_getElem_lt as i (by simp at h; omega)

/-- Helper: `((List.range n).map f).getD i 0 = if i < n then f i else 0`. -/
theorem getD_map_range (f : Nat → Nat) (n i : Nat) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  by_cases hi : i < n
  · rw [if_pos hi]
    have hlen : ((List.range n).map f).length = n := by simp
    have hlt : i < ((List.range n).map f).length := by omega
    rw [getD_eq_getElem_lt _ _ hlt]
    simp
  · rw [if_neg hi]
    apply getD_eq_zero_of_le
    simp; omega

theorem nodup_append_of_disj {α : Type} {A B : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) :
    (A ++ B).Nodup := by
  induction A with
  | nil => exact hB
  | cons x xs ih =>
    rw [List.nodup_cons] at hA
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hA.2 (fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b hb)⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hA.1 h1
    · exact hdisj x (List.mem_cons_self _ _) x h2 rfl

theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hL : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hL.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have heq := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self _ _) hba
    exact hL.1 (heq ▸ hb)

/-- Build a `Part` from a weakly decreasing list of `Nat`s. -/
def ofList (L : List Nat) (hanti : ∀ i, L.getD (i + 1) 0 ≤ L.getD i 0) : Part where
  val i := L.getD i 0
  anti := hanti
  bound := ⟨L.length, fun _ hi => getD_eq_zero_of_le hi⟩

/-- All weakly decreasing lists of length `len` bounded pointwise by `cap` (with first entry `≤ prev`). -/
def enumAntiLists : Nat → (Nat → Nat) → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | n + 1, cap, prev =>
    let hi := min (cap 0) prev
    (List.range (hi + 1)).flatMap fun x =>
      (enumAntiLists n (fun i => cap (i + 1)) x).map (x :: ·)

theorem mem_enumAntiLists_iff :
    ∀ (n : Nat) (cap : Nat → Nat) (prev : Nat) (L : List Nat),
      L ∈ enumAntiLists n cap prev ↔
        L.length = n ∧
        (∀ i < n, L.getD i 0 ≤ cap i) ∧
        (∀ i < n, L.getD i 0 ≤ prev) ∧
        (∀ i, L.getD (i + 1) 0 ≤ L.getD i 0)
  | 0, cap, prev, L => by
    simp only [enumAntiLists, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨rfl, fun _ h => by omega, fun _ h => by omega, fun _ => Nat.le_refl 0⟩
    · rintro ⟨hlen, _, _, _⟩
      cases L with
      | nil => rfl
      | cons _ _ => cases hlen
  | n + 1, cap, prev, L => by
    simp only [enumAntiLists, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, L', hL', rfl⟩
      have hxle : x ≤ min (cap 0) prev := by omega
      have ih := (mem_enumAntiLists_iff n (fun i => cap (i + 1)) x L').mp hL'
      refine ⟨by simp [ih.1], ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [List.getD]; omega
        | succ j =>
          change L'.getD j 0 ≤ cap (j + 1)
          exact ih.2.1 j (by omega)
      · intro i hi
        cases i with
        | zero => simp [List.getD]; omega
        | succ j =>
          change L'.getD j 0 ≤ prev
          exact Nat.le_trans (ih.2.2.1 j (by omega)) (by omega)
      · intro i
        cases i with
        | zero =>
          change L'.getD 0 0 ≤ x
          by_cases hn : 0 < n
          · exact ih.2.2.1 0 hn
          · have hn0 : n = 0 := by omega
            subst hn0
            cases L' with
            | nil => exact Nat.zero_le x
            | cons _ _ => cases ih.1
        | succ j =>
          change L'.getD (j + 1) 0 ≤ L'.getD j 0
          exact ih.2.2.2 j
    · rintro ⟨hlen, hcap, hprev, hanti⟩
      cases L with
      | nil => cases hlen
      | cons x L' =>
        have hlen' : L'.length = n := by simp at hlen; exact hlen
        have hxcap : x ≤ cap 0 := hcap 0 (Nat.zero_lt_succ n)
        have hxprev : x ≤ prev := hprev 0 (Nat.zero_lt_succ n)
        refine ⟨x, by omega, L', ?_, rfl⟩
        rw [mem_enumAntiLists_iff]
        refine ⟨hlen', ?_, ?_, ?_⟩
        · intro i hi; exact hcap (i + 1) (Nat.succ_lt_succ hi)
        · intro i hi
          have h0 : L'.getD 0 0 ≤ x := hanti 0
          have hrec : ∀ j, L'.getD j 0 ≤ L'.getD 0 0 := by
            intro j
            induction j with
            | zero => exact Nat.le_refl _
            | succ m ihm => exact Nat.le_trans (hanti (m + 1)) ihm
          exact Nat.le_trans (hrec i) h0
        · intro i; exact hanti (i + 1)

theorem nodup_enumAntiLists :
    ∀ (n : Nat) (cap : Nat → Nat) (prev : Nat), (enumAntiLists n cap prev).Nodup
  | 0, _, _ => by simp [enumAntiLists]
  | n + 1, cap, prev => by
    unfold enumAntiLists
    -- Disjointness across distinct `x` + injectivity of `(x :: ·)`
    have hnd_range : (List.range (min (cap 0) prev + 1)).Nodup := List.nodup_range _
    have hnd_inner : ∀ x, ((enumAntiLists n (fun i => cap (i + 1)) x).map (x :: ·)).Nodup := by
      intro x
      exact nodup_map_of_inj (nodup_enumAntiLists n (fun i => cap (i + 1)) x)
        (fun _ _ _ _ h => (List.cons.inj h).2)
    have hdisj : ∀ x y, x ≠ y →
        ∀ a ∈ (enumAntiLists n (fun i => cap (i + 1)) x).map (x :: ·),
        ∀ b ∈ (enumAntiLists n (fun i => cap (i + 1)) y).map (y :: ·), a ≠ b := by
      intro x y hxy a ha b hb hab
      rw [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      exact hxy (List.cons.inj hab).1
    clear hnd_range
    have hflat : ∀ (xs : List Nat), xs.Nodup →
        (xs.flatMap fun x => (enumAntiLists n (fun i => cap (i + 1)) x).map (x :: ·)).Nodup := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        rw [List.nodup_cons] at hxs
        rw [List.flatMap_cons]
        apply nodup_append_of_disj (hnd_inner x) (ih hxs.2)
        intro a ha b hb hab
        rw [List.mem_flatMap] at hb
        obtain ⟨y, hy, hby⟩ := hb
        have hxy : x ≠ y := fun h => hxs.1 (h ▸ hy)
        exact hdisj x y hxy a ha b hby hab
    exact hflat _ (List.nodup_range _)

/-- Helper: build a `Part` from any list (valid for lists in `enumAntiLists`). -/
noncomputable def listToPart (L : List Nat) : Part where
  val i := if ∀ j, L.getD (j + 1) 0 ≤ L.getD j 0 then L.getD i 0 else 0
  anti i := by
    dsimp only
    by_cases h : ∀ j, L.getD (j + 1) 0 ≤ L.getD j 0
    · simp only [if_pos h]; exact h i
    · simp only [if_neg h]; exact Nat.le_refl 0
  bound := ⟨L.length, fun i hi => by
    dsimp only
    by_cases h : ∀ j, L.getD (j + 1) 0 ≤ L.getD j 0
    · rw [if_pos h]; exact getD_eq_zero_of_le hi
    · rw [if_neg h]⟩

theorem listToPart_val_of_anti {L : List Nat} (h : ∀ j, L.getD (j + 1) 0 ≤ L.getD j 0) (i : Nat) :
    (listToPart L).val i = L.getD i 0 := by
  unfold listToPart; dsimp only; rw [if_pos h]

/-- Duplicate-free list of ALL partitions `ν ⊆ lam`. -/
noncomputable def subParts (lam : Part) : List Part :=
  (enumAntiLists lam.lenBound lam.val (lam.val 0)).map listToPart

theorem mem_subParts_iff (lam ν : Part) : ν ∈ subParts lam ↔ le ν lam := by
  unfold subParts
  rw [List.mem_map]
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hspec := (mem_enumAntiLists_iff lam.lenBound lam.val (lam.val 0) L).mp hL
    intro i
    rw [listToPart_val_of_anti hspec.2.2.2]
    by_cases hi : i < lam.lenBound
    · exact hspec.2.1 i hi
    · rw [getD_eq_zero_of_le (by omega)]; exact Nat.zero_le _
  · intro hle
    let L := (List.range lam.lenBound).map ν.val
    have hLget : ∀ i, L.getD i 0 = ν.val i := by
      intro i
      unfold L
      rw [getD_map_range]
      by_cases hi : i < lam.lenBound
      · rw [if_pos hi]
      · rw [if_neg hi]
        have hlam0 : lam.val i = 0 := lam.val_eq_zero_of_lenBound (by omega)
        have hνle := hle i
        omega
    have hLmem : L ∈ enumAntiLists lam.lenBound lam.val (lam.val 0) := by
      rw [mem_enumAntiLists_iff]
      refine ⟨by simp [L], ?_, ?_, ?_⟩
      · intro i _; rw [hLget]; exact hle i
      · intro i _; rw [hLget]; exact Nat.le_trans (hle i) (lam.anti_le (Nat.zero_le i))
      · intro i; rw [hLget, hLget]; exact ν.anti i
    refine ⟨L, hLmem, ?_⟩
    apply ext
    intro i
    rw [listToPart_val_of_anti (fun j => by rw [hLget, hLget]; exact ν.anti j), hLget]

theorem nodup_subParts (lam : Part) : (subParts lam).Nodup := by
  unfold subParts
  apply nodup_map_of_inj (nodup_enumAntiLists lam.lenBound lam.val (lam.val 0))
  intro L1 h1 L2 h2 heq
  have s1 := (mem_enumAntiLists_iff _ _ _ L1).mp h1
  have s2 := (mem_enumAntiLists_iff _ _ _ L2).mp h2
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hv : (listToPart L1).val i = (listToPart L2).val i := congrArg (fun p : Part => p.val i) heq
  rw [listToPart_val_of_anti s1.2.2.2, listToPart_val_of_anti s2.2.2.2] at hv
  rw [getD_eq_getElem_lt _ _ hi1, getD_eq_getElem_lt _ _ hi2] at hv
  exact hv

/-! ## Section 3: Horizontal Strips, Vertical Strips, and Skew Kostka Numbers `K_skew` -/

/-- `IsHorizStrip lam μ` holds iff `μ ⊆ lam` and `lam / μ` has at most 1 box in each column
    (equivalently, `lam_{r+1} ≤ μ_r ≤ lam_r` for all `r`). -/
def IsHorizStrip (lam μ : Part) : Prop :=
  ∀ r, μ.val r ≤ lam.val r ∧ lam.val (r + 1) ≤ μ.val r

/-- `IsVertStrip lam μ` holds iff `μ ⊆ lam` and `lam / μ` has at most 1 box in each row
    (equivalently, `μ_r ≤ lam_r ≤ μ_r + 1` for all `r`). -/
def IsVertStrip (lam μ : Part) : Prop :=
  ∀ r, μ.val r ≤ lam.val r ∧ lam.val r ≤ μ.val r + 1

/-- Conjugation swaps horizontal strips and vertical strips! -/
theorem isHorizStrip_iff_conj_isVertStrip (lam μ : Part) :
    IsHorizStrip lam μ ↔ IsVertStrip (conj lam) (conj μ) := by
  constructor
  · intro h c
    constructor
    · exact conj_le_iff.mp (fun r => (h r).1) c
    · by_cases hlt : (conj lam).val c ≤ (conj μ).val c + 1
      · exact hlt
      · exfalso
        have hgt : (conj μ).val c + 1 < (conj lam).val c := by omega
        have h1 : c < lam.val ((conj μ).val c + 1) := (conj_lt_iff lam _ c).mp hgt
        have h2 : c < μ.val ((conj μ).val c) := Nat.lt_of_lt_of_le h1 (h ((conj μ).val c)).2
        have h3 : (conj μ).val c < (conj μ).val c := (conj_lt_iff μ _ c).mpr h2
        exact Nat.lt_irrefl _ h3
  · intro h r
    constructor
    · exact conj_le_iff.mpr (fun c => (h c).1) r
    · by_cases hle : lam.val (r + 1) ≤ μ.val r
      · exact hle
      · exfalso
        have hgt : μ.val r < lam.val (r + 1) := by omega
        have h1 : r + 1 < (conj lam).val (μ.val r) := (conj_lt_iff lam (r + 1) (μ.val r)).mpr hgt
        have h2 : r < (conj μ).val (μ.val r) := by have := (h (μ.val r)).2; omega
        have h3 : μ.val r < μ.val r := (conj_lt_iff μ r (μ.val r)).mp h2
        exact Nat.lt_irrefl _ h3

theorem isVertStrip_iff_conj_isHorizStrip (lam μ : Part) :
    IsVertStrip lam μ ↔ IsHorizStrip (conj lam) (conj μ) := by
  rw [isHorizStrip_iff_conj_isVertStrip, conj_conj, conj_conj]

/-- Sum of `f` over a list of partitions. -/
def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

theorem sumList_eq_zero_iff {α : Type} {f : α → Nat} {L : List α} :
    sumList f L = 0 ↔ ∀ x ∈ L, f x = 0 := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h; exact ⟨by omega, ih.mp (by omega)⟩
    · rintro ⟨h1, h2⟩; rw [h1, ih.mpr h2]

theorem sumList_pos_iff {α : Type} {f : α → Nat} {L : List α} :
    0 < sumList f L ↔ ∃ x ∈ L, 0 < f x := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, List.mem_cons]
    constructor
    · intro h
      by_cases hx : 0 < f x
      · exact ⟨x, Or.inl rfl, hx⟩
      · obtain ⟨y, hy, hfy⟩ := ih.mp (by omega)
        exact ⟨y, Or.inr hy, hfy⟩
    · rintro ⟨y, rfl | hy, hfy⟩
      · omega
      · have := ih.mpr ⟨y, hy, hfy⟩; omega

/-- If `f x = 0` for all `x ∈ L` except a unique `x0 ∈ L` (with `L.Nodup`), then `sumList f L = f x0`. -/
theorem sumList_eq_single {α : Type} {f : α → Nat} {L : List α} (hnd : L.Nodup)
    (x0 : α) (hx0 : x0 ∈ L) (hzero : ∀ x ∈ L, x ≠ x0 → f x = 0) :
    sumList f L = f x0 := by
  induction L with
  | nil => cases hx0
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumList]
    rcases List.mem_cons.mp hx0 with rfl | hx0'
    · have htail : sumList f as = 0 := sumList_eq_zero_iff.mpr fun x hx =>
        hzero x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx))
      omega
    · have ha0 : f a = 0 := hzero a (List.mem_cons_self _ _) (fun h => hnd.1 (h ▸ hx0'))
      rw [ha0, Nat.zero_add]
      exact ih hnd.2 hx0' (fun x hx hne => hzero x (List.mem_cons_of_mem _ hx) hne)

/-- Skew Kostka number `K_skew lam μ α` = number of chains of horizontal strips
    `μ = ν_0 ⊆ ν_1 ⊆ ... ⊆ ν_k = lam` with step sizes `α` (where `a :: rest` peels the LAST
    horizontal strip `lam / ν` of size `a` from the top, i.e., `α` is listed from highest entry
    to lowest entry, equivalently SSYTs of shape `lam / μ` and content `α.reverse`).
    Because `K_skew` is symmetric in `α`, this equals the classical skew Kostka number `K_{lam/μ, α}`. -/
noncomputable def K_skew (lam μ : Part) : List Nat → Nat
  | [] => if lam = μ then 1 else 0
  | a :: rest =>
    sumList (fun ν =>
      if IsHorizStrip lam ν ∧ lam.size = ν.size + a then K_skew ν μ rest else 0)
      (subParts lam)

theorem K_skew_nil (lam μ : Part) : K_skew lam μ [] = if lam = μ then 1 else 0 := rfl

theorem K_skew_cons (lam μ : Part) (a : Nat) (rest : List Nat) :
    K_skew lam μ (a :: rest) =
      sumList (fun ν =>
        if IsHorizStrip lam ν ∧ lam.size = ν.size + a then K_skew ν μ rest else 0)
        (subParts lam) := rfl

/-- Existence characterization: `K_skew lam μ (a :: rest) > 0` iff there is a horizontal strip
    `lam / ν` of size `a` with `K_skew ν μ rest > 0`. -/
theorem K_skew_cons_pos_iff (lam μ : Part) (a : Nat) (rest : List Nat) :
    0 < K_skew lam μ (a :: rest) ↔
      ∃ ν, IsHorizStrip lam ν ∧ lam.size = ν.size + a ∧ 0 < K_skew ν μ rest := by
  rw [K_skew_cons, sumList_pos_iff]
  constructor
  · rintro ⟨ν, _, hpos⟩
    by_cases hc : IsHorizStrip lam ν ∧ lam.size = ν.size + a
    · rw [if_pos hc] at hpos
      exact ⟨ν, hc.1, hc.2, hpos⟩
    · rw [if_neg hc] at hpos; omega
  · rintro ⟨ν, hhs, hsz, hpos⟩
    refine ⟨ν, (mem_subParts_iff lam ν).mpr (fun r => (hhs r).1), ?_⟩
    rw [if_pos ⟨hhs, hsz⟩]
    exact hpos

/-- Sum of entries in a `List Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | a :: as => a + listSum as

theorem K_skew_size_eq {lam μ : Part} {α : List Nat} (hpos : 0 < K_skew lam μ α) :
    le μ lam ∧ lam.size = μ.size + listSum α := by
  induction α generalizing lam with
  | nil =>
    unfold K_skew at hpos
    by_cases h : lam = μ
    · subst h; exact ⟨le_refl _, rfl⟩
    · rw [if_neg h] at hpos; omega
  | cons a rest ih =>
    obtain ⟨ν, hhs, hsz, hνpos⟩ := (K_skew_cons_pos_iff lam μ a rest).mp hpos
    obtain ⟨hμν, hνsz⟩ := ih hνpos
    refine ⟨le_trans hμν (fun r => (hhs r).1), ?_⟩
    simp only [listSum]; omega

/-- **THEOREM (Ordinary Kostka Dominance):**
    If `K_skew lam empty α > 0`, then `lam.val r = 0` for all `r ≥ α.length` (so `ℓ(lam) ≤ |α|`). -/
theorem K_skew_empty_len_le {lam : Part} {α : List Nat} (hpos : 0 < K_skew lam empty α) :
    ∀ r, α.length ≤ r → lam.val r = 0 := by
  induction α generalizing lam with
  | nil =>
    unfold K_skew at hpos
    by_cases h : lam = empty
    · subst h; intro _ _; rfl
    · rw [if_neg h] at hpos; omega
  | cons a rest ih =>
    obtain ⟨ν, hhs, _, hνpos⟩ := (K_skew_cons_pos_iff lam empty a rest).mp hpos
    intro r hr
    cases r with
    | zero => simp at hr
    | succ r' =>
      have hr' : rest.length ≤ r' := by simp at hr; omega
      have h1 : lam.val (r' + 1) ≤ ν.val r' := (hhs r').2
      have h2 : ν.val r' = 0 := ih hνpos r' hr'
      omega

/-- Prefix list of a partition `lam` of length `N`, reversed (`[lam_{N-1}, ..., lam_0]`). -/
def partRevList (lam : Part) : Nat → List Nat
  | 0 => []
  | k + 1 => lam.val k :: partRevList lam k

theorem partRevList_length (lam : Part) (k : Nat) : (partRevList lam k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [partRevList, ih]

theorem listSum_partRevList (lam : Part) (k : Nat) :
    listSum (partRevList lam k) = lam.partialSum k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold partialSum at ih ⊢
    simp only [partRevList, listSum, sumRange_succ]
    omega

/-- Prefix partition `trunc k lam` keeping only rows `0, ..., k - 1`. -/
def trunc (k : Nat) (lam : Part) : Part where
  val r := if r < k then lam.val r else 0
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < k
    · rw [if_pos h1, if_pos (by omega)]; exact lam.anti r
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨k, fun r hr => by dsimp only; rw [if_neg (by omega)]⟩

theorem trunc_size (k : Nat) (lam : Part) : (trunc k lam).size = lam.partialSum k := by
  rw [(trunc k lam).size_eq_sumRange k (fun r hr => by unfold trunc; dsimp only; rw [if_neg (by omega)])]
  unfold partialSum
  apply sumRange_congr
  intro r hr
  unfold trunc; dsimp only; rw [if_pos hr]

/-- **THEOREM (Ordinary Kostka Unitriangularity — Diagonal `K_{ν, ν} = 1`):**
    For any partition `ν` and any `N` with `∀ r ≥ N, ν_r = 0`, `K_skew ν empty (partRevList ν N) = 1`. -/
theorem K_skew_empty_diag (ν : Part) (N : Nat) (hN : ∀ r, N ≤ r → ν.val r = 0) :
    K_skew ν empty (partRevList ν N) = 1 := by
  induction N generalizing ν with
  | zero =>
    have hν : ν = empty := ext (fun r => hN r (Nat.zero_le r))
    subst hν; simp [partRevList, K_skew]
  | succ k ih =>
    simp only [partRevList]
    unfold K_skew
    let ν0 := trunc k ν
    have hν0_mem : ν0 ∈ subParts ν := by
      rw [mem_subParts_iff]
      intro r; unfold ν0 trunc; dsimp only
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    have hν0_hs : IsHorizStrip ν ν0 := by
      intro r; unfold ν0 trunc; dsimp only
      constructor
      · split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
      · by_cases hr : r < k
        · rw [if_pos hr]; exact ν.anti r
        · rw [if_neg hr]
          have : ν.val (r + 1) = 0 := hN (r + 1) (by omega)
          omega
    have hν0_sz : ν.size = ν0.size + ν.val k := by
      rw [ν.size_eq_sumRange (k + 1) hN, trunc_size]
      unfold partialSum; rw [sumRange_succ]
    have huniq : ∀ x ∈ subParts ν, x ≠ ν0 →
        (if IsHorizStrip ν x ∧ ν.size = x.size + ν.val k then K_skew x empty (partRevList ν k) else 0) = 0 := by
      intro x _ hne
      by_cases hc : IsHorizStrip ν x ∧ ν.size = x.size + ν.val k
      · rw [if_pos hc]
        by_cases hpos : 0 < K_skew x empty (partRevList ν k)
        · exfalso
          have hlen := K_skew_empty_len_le hpos
          have hlen_list : (partRevList ν k).length = k := by
            clear hlen hpos hc hne hν0_sz hν0_hs hν0_mem ih hN
            induction k with
            | zero => rfl
            | succ j ihj => simp [partRevList, ihj]
          rw [hlen_list] at hlen
          have hxle : le x ν0 := by
            intro r; unfold ν0 trunc; dsimp only
            by_cases hr : r < k
            · rw [if_pos hr]; exact (hc.1 r).1
            · rw [if_neg hr]; rw [hlen r (by omega)]; exact Nat.le_refl 0
          have hxsz : x.size = ν0.size := by omega
          exact hne (eq_of_le_of_size_eq hxle hxsz)
        · omega
      · rw [if_neg hc]
    rw [sumList_eq_single (nodup_subParts ν) ν0 hν0_mem huniq, if_pos ⟨hν0_hs, hν0_sz⟩]
    have hpart_eq : partRevList ν k = partRevList ν0 k := by
      clear huniq hν0_sz hν0_hs hν0_mem ih hN
      have haux : ∀ m, m ≤ k → partRevList ν m = partRevList ν0 m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [partRevList]
          rw [ihj (by omega)]
          unfold ν0 trunc; dsimp only; rw [if_pos (by omega)]
      exact haux k (Nat.le_refl k)
    rw [hpart_eq]
    exact ih ν0 (fun r hr => by unfold ν0 trunc; dsimp only; rw [if_neg (by omega)])

/-- **THEOREM (Skew Kostka Column-Dominance — OUR MASTER LEMMA!):**
    If `K_skew (conj lam) (conj μ) α > 0`, then for every `k` (representing the bottom `k`
    entries of `α`, i.e., `α = hi ++ lo` with `lo.length = k`), the intermediate partition `ν`
    satisfies `∀ j, (conj ν).val j ≤ μ.val j + k`, and in particular
    `listSum lo ≤ (conj (rowSort lam μ)).partialSum k`! -/
theorem K_skew_conj_col_bound {lam μ : Part} {α : List Nat}
    (hpos : 0 < K_skew (conj lam) (conj μ) α) :
    ∀ j, lam.val j ≤ μ.val j + α.length := by
  induction α generalizing lam with
  | nil =>
    unfold K_skew at hpos
    by_cases h : conj lam = conj μ
    · have heq : lam = μ := by rw [← conj_conj lam, ← conj_conj μ, h]
      subst heq; intro j; simp
    · rw [if_neg h] at hpos; omega
  | cons a rest ih =>
    obtain ⟨ν, hhs, _, hνpos⟩ := (K_skew_cons_pos_iff (conj lam) (conj μ) a rest).mp hpos
    have hvs : IsVertStrip lam (conj ν) := by
      have := (isHorizStrip_iff_conj_isVertStrip (conj lam) ν).mp hhs
      rw [conj_conj] at this
      exact this
    have hνpos' : 0 < K_skew (conj (conj ν)) (conj μ) rest := by rw [conj_conj]; exact hνpos
    have hih := ih hνpos'
    intro j
    have h1 := (hvs j).2
    have h2 := hih j
    simp only [List.length_cons]
    omega

/-- **COROLLARY (Skew Kostka Prefix Dominance):**
    For any `μ ⊆ lam`, if `K_skew (conj lam) (conj μ) (hi ++ lo) > 0`, then
    `listSum lo ≤ (conj (rowSort lam μ)).partialSum lo.length`. -/
theorem K_skew_conj_prefix_dom {lam μ : Part} (hμlam : le μ lam) {hi lo : List Nat}
    (hpos : 0 < K_skew (conj lam) (conj μ) (hi ++ lo)) :
    listSum lo ≤ (conj (rowSort lam μ)).partialSum lo.length := by
  -- Peel `hi` to reach the intermediate partition `ν` with `K_skew ν (conj μ) lo > 0` and `ν ⊆ conj lam`!
  have hpeel : ∀ (hlist : List Nat) (top : Part),
      0 < K_skew top (conj μ) (hlist ++ lo) →
      ∃ ν, le ν top ∧ 0 < K_skew ν (conj μ) lo := by
    intro hlist
    induction hlist with
    | nil => intro top ht; exact ⟨top, le_refl top, ht⟩
    | cons a as ih =>
      intro top ht
      obtain ⟨mid, hhs, _, hmid⟩ := (K_skew_cons_pos_iff top (conj μ) a (as ++ lo)).mp ht
      obtain ⟨ν, hνmid, hνpos⟩ := ih mid hmid
      exact ⟨ν, le_trans hνmid (fun r => (hhs r).1), hνpos⟩
  obtain ⟨ν, hνtop, hνpos⟩ := hpeel hi (conj lam) hpos
  let ρ := conj ν
  have hρpos : 0 < K_skew (conj ρ) (conj μ) lo := by unfold ρ; rw [conj_conj]; exact hνpos
  have hρle : le ρ lam := by
    rw [conj_le_iff]; unfold ρ; rw [conj_conj]; exact hνtop
  have hμρ : le μ ρ := by
    have := (K_skew_size_eq hρpos).1
    exact conj_le_iff.mpr this
  have hρsz : ρ.size = μ.size + listSum lo := by
    have h := (K_skew_size_eq hνpos).2
    rw [size_conj] at h
    unfold ρ; rw [size_conj]; exact h
  have hcol := K_skew_conj_col_bound hρpos
  rw [partialSum_conj_rowSort]
  have hNρ : ∀ r, lam.lenBound ≤ r → ρ.val r = 0 := fun r hr => by
    have := hρle r; have := lam.val_eq_zero_of_lenBound hr; omega
  have hNμ : ∀ r, lam.lenBound ≤ r → μ.val r = 0 := fun r hr => by
    have := hμlam r; have := lam.val_eq_zero_of_lenBound hr; omega
  rw [ρ.size_eq_sumRange lam.lenBound hNρ, μ.size_eq_sumRange lam.lenBound hNμ] at hρsz
  have hsum_le : sumRange ρ.val lam.lenBound ≤ sumRange μ.val lam.lenBound +
      sumRange (fun r => min lo.length (lam.val r - μ.val r)) lam.lenBound := by
    rw [← sumRange_add]
    apply sumRange_le
    intro r _
    have h1 := hρle r
    have h2 := hμρ r
    have h3 := hcol r
    omega
  omega

/-- Clipped partition `clip k lam μ` with `(clip k lam μ)_r = min (μ_r + k) (lam_r)`. -/
def clip (k : Nat) (lam μ : Part) : Part where
  val r := min (μ.val r + k) (lam.val r)
  anti r := by
    dsimp only
    have h1 := μ.anti r; have h2 := lam.anti r; omega
  bound := ⟨lam.lenBound, fun r hr => by
    dsimp only; rw [lam.val_eq_zero_of_lenBound hr]; simp⟩

theorem clip_size_sub (k : Nat) (lam μ : Part) (hμlam : le μ lam) :
    (clip k lam μ).size = μ.size + (conj (rowSort lam μ)).partialSum k := by
  rw [partialSum_conj_rowSort]
  have hNc : ∀ r, lam.lenBound ≤ r → (clip k lam μ).val r = 0 := fun r hr => by
    unfold clip; dsimp only; rw [lam.val_eq_zero_of_lenBound hr]; simp
  have hNμ : ∀ r, lam.lenBound ≤ r → μ.val r = 0 := fun r hr => by
    have := hμlam r; have := lam.val_eq_zero_of_lenBound hr; omega
  rw [(clip k lam μ).size_eq_sumRange lam.lenBound hNc, μ.size_eq_sumRange lam.lenBound hNμ,
      ← sumRange_add]
  apply sumRange_congr
  intro r _
  unfold clip; dsimp only
  have := hμlam r
  omega

/-- **THEOREM (Skew Kostka Top-Weight Uniqueness — `K_{lam'/μ', (rowSort lam μ)'} = 1`):**
    For EVERY `μ ⊆ lam` and any `N` with `∀ c ≥ N, (conj (rowSort lam μ))_c = 0`,
    `K_skew (conj lam) (conj μ) (partRevList (conj (rowSort lam μ)) N) = 1`! -/
theorem K_skew_conj_rowSort_eq_one (lam μ : Part) (hμlam : le μ lam)
    (N : Nat) (hN : ∀ c, N ≤ c → (conj (rowSort lam μ)).val c = 0) :
    K_skew (conj lam) (conj μ) (partRevList (conj (rowSort lam μ)) N) = 1 := by
  -- Prove the stronger inductive statement for every `k ≤ N`:
  -- `K_skew (conj (clip k lam μ)) (conj μ) (partRevList (conj (rowSort lam μ)) k) = 1`!
  have hstrong : ∀ k,
      K_skew (conj (clip k lam μ)) (conj μ) (partRevList (conj (rowSort lam μ)) k) = 1 := by
    intro k
    induction k with
    | zero =>
      have hclip0 : clip 0 lam μ = μ := ext fun r => by
        unfold clip; dsimp only; have := hμlam r; omega
      rw [hclip0]; simp [partRevList, K_skew]
    | succ m ih =>
      simp only [partRevList]
      unfold K_skew
      let top := conj (clip (m + 1) lam μ)
      let bot := conj (clip m lam μ)
      have hbot_mem : bot ∈ subParts top := by
        rw [mem_subParts_iff]
        exact conj_le_iff.mp (fun r => by unfold clip; dsimp only; omega)
      have hbot_hs : IsHorizStrip top bot := by
        rw [isHorizStrip_iff_conj_isVertStrip]
        unfold top bot
        rw [conj_conj, conj_conj]
        intro r; unfold clip; dsimp only; omega
      have hbot_sz : top.size = bot.size + (conj (rowSort lam μ)).val m := by
        unfold top bot
        rw [size_conj, size_conj, clip_size_sub (m + 1) lam μ hμlam, clip_size_sub m lam μ hμlam]
        unfold partialSum; rw [sumRange_succ]; omega
      have huniq : ∀ x ∈ subParts top, x ≠ bot →
          (if IsHorizStrip top x ∧ top.size = x.size + (conj (rowSort lam μ)).val m
           then K_skew x (conj μ) (partRevList (conj (rowSort lam μ)) m) else 0) = 0 := by
        intro x _ hne
        by_cases hc : IsHorizStrip top x ∧ top.size = x.size + (conj (rowSort lam μ)).val m
        · rw [if_pos hc]
          by_cases hpos : 0 < K_skew x (conj μ) (partRevList (conj (rowSort lam μ)) m)
          · exfalso
            let ρ := conj x
            have hρpos : 0 < K_skew (conj ρ) (conj μ) (partRevList (conj (rowSort lam μ)) m) := by
              unfold ρ; rw [conj_conj]; exact hpos
            have hcol := K_skew_conj_col_bound hρpos
            rw [partRevList_length] at hcol
            have hρle_top : le ρ (clip (m + 1) lam μ) := by
              rw [conj_le_iff]; unfold ρ; rw [conj_conj]
              exact fun r => (hc.1 r).1
            have hρle_bot : le ρ (clip m lam μ) := by
              intro r
              have h1 := hρle_top r
              have h2 := hcol r
              unfold clip at h1 ⊢; dsimp only at h1 ⊢
              omega
            have hρsz : ρ.size = (clip m lam μ).size := by
              have h1 : x.size = bot.size := by omega
              unfold bot at h1
              rw [size_conj] at h1
              unfold ρ; rw [size_conj]; exact h1
            have hρeq : ρ = clip m lam μ := eq_of_le_of_size_eq hρle_bot hρsz
            apply hne
            have : x = conj ρ := by unfold ρ; rw [conj_conj]
            rw [this, hρeq]
          · omega
        · rw [if_neg hc]
      rw [sumList_eq_single (nodup_subParts top) bot hbot_mem huniq, if_pos ⟨hbot_hs, hbot_sz⟩]
      exact ih
  have hclipN : clip N lam μ = lam := by
    apply ext
    intro r
    unfold clip; dsimp only
    have hle : lam.val r - μ.val r ≤ N := by
      by_cases h : lam.val r - μ.val r ≤ N
      · exact h
      · exfalso
        have hgt : N < lam.val r - μ.val r := by omega
        have hr_lt : r < lam.lenBound := by
          by_cases hr : r < lam.lenBound
          · exact hr
          · have hge : lam.lenBound ≤ r := by omega
            have := lam.val_eq_zero_of_lenBound hge; omega
        have h0 := hN N (Nat.le_refl N)
        rw [conj_rowSort] at h0
        unfold rowSortConj countRange at h0; dsimp only at h0
        -- Since `r < lam.lenBound` and `N < lam.val r - μ.val r`, the `r`-th term is 1!
        have hge1 : 1 ≤ sumRange (fun i => if decide (N < lam.val i - μ.val i) then 1 else 0) lam.lenBound := by
          have hmem : ∀ n, r < n → 1 ≤ sumRange (fun i => if decide (N < lam.val i - μ.val i) then 1 else 0) n := by
            intro n hrn
            induction n with
            | zero => omega
            | succ j ihj =>
              rw [sumRange_succ]
              by_cases hrj : r < j
              · have := ihj hrj; omega
              · have : r = j := by omega
                subst this; rw [if_pos (decide_eq_true hgt)]; omega
          exact hmem lam.lenBound hr_lt
        omega
    omega
  have hfinal := hstrong N
  rw [hclipN] at hfinal
  exact hfinal

end Part

/-! ## Section 4: Multivariate Polynomials `Poly`, `e_k`, `h_k`, and `H(t) E(-t) = 1` -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

theorem sumInt_zero (f : Nat → Int) : sumInt f 0 = 0 := rfl
theorem sumInt_succ (f : Nat → Int) (n : Nat) : sumInt f (n + 1) = sumInt f n + f n := rfl

theorem sumInt_congr {f g : Nat → Int} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumInt_zero_fn (n : Nat) : sumInt (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumInt_succ, ih, Int.add_zero]

theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun i => f i + g i) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]; omega

theorem sumInt_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun i => c * f i) n = c * sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

theorem sumInt_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    sumInt (fun i => f i * c) n = sumInt f n * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => rw [sumInt_succ, sumInt_succ, ih, Int.add_mul]

theorem sumInt_neg (f : Nat → Int) (n : Nat) :
    sumInt (fun i => -f i) n = -sumInt f n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumInt_succ, sumInt_succ, ih]; omega

theorem sumInt_swap (f : Nat → Nat → Int) (m n : Nat) :
    sumInt (fun i => sumInt (fun j => f i j) n) m =
    sumInt (fun j => sumInt (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumInt_zero]
    induction n with
    | zero => rfl
    | succ k ih => rw [sumInt_succ, ← ih, Int.add_zero]
  | succ k ih =>
    rw [sumInt_succ, ih]
    have hstep : sumInt (fun j => sumInt (fun i => f i j) (k + 1)) n =
        sumInt (fun j => sumInt (fun i => f i j) k + f k j) n := rfl
    rw [hstep, sumInt_add]

theorem sumInt_rev (f : Nat → Int) (n : Nat) :
    sumInt (fun i => f (n - 1 - i)) n = sumInt f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    -- Split off `i = 0` from LHS and `i = k` from RHS
    have hshift : ∀ m (g : Nat → Int), sumInt g (m + 1) = g 0 + sumInt (fun i => g (i + 1)) m := by
      intro m g
      induction m with
      | zero => simp [sumInt]
      | succ j ihj => rw [sumInt_succ, ihj, sumInt_succ]; omega
    rw [hshift k (fun i => f (k + 1 - 1 - i)), sumInt_succ]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have hrest : sumInt (fun i => f (k + 1 - 1 - (i + 1))) k = sumInt (fun i => f (k - 1 - i)) k :=
      sumInt_congr (fun i hi => by
        have hidx : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
        exact congrArg f hidx)
    rw [hrest, ih]; omega

theorem sumInt_tri (n : Nat) (T : Nat → Nat → Int) :
    sumInt (fun b => sumInt (fun c => T c (b - c)) (b + 1)) (n + 1) =
    sumInt (fun c => sumInt (fun d => T c d) (n - c + 1)) (n + 1) := by
  induction n with
  | zero => simp [sumInt]
  | succ m ihm =>
    rw [sumInt_succ, ihm]
    rw [sumInt_succ (fun c => sumInt (fun d => T c d) (m + 1 - c + 1)) (m + 1)]
    have hlast : sumInt (fun d => T (m + 1) d) (m + 1 - (m + 1) + 1) = T (m + 1) 0 := by
      simp [sumInt]
    rw [hlast]
    have hrhs : sumInt (fun c => sumInt (fun d => T c d) (m + 1 - c + 1)) (m + 1) =
        sumInt (fun c => sumInt (fun d => T c d) (m - c + 1) + T c (m + 1 - c)) (m + 1) := by
      apply sumInt_congr
      intro c hc
      have h1 : m + 1 - c + 1 = (m - c + 1) + 1 := by omega
      have h2 : m - c + 1 = m + 1 - c := by omega
      rw [h1, sumInt_succ, h2]
    rw [hrhs, sumInt_add]
    rw [sumInt_succ (fun c => T c (m + 1 - c)) (m + 1)]
    have h0 : m + 1 - (m + 1) = 0 := Nat.sub_self _
    rw [h0]; omega

theorem sumInt_single (f : Nat → Int) (n i0 : Nat) (hi0 : i0 < n)
    (hzero : ∀ i < n, i ≠ i0 → f i = 0) :
    sumInt f n = f i0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sumInt_succ]
    by_cases h : i0 < k
    · rw [ih h (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
          hzero k (Nat.lt_succ_self k) (by omega), Int.add_zero]
    · have heq : i0 = k := by omega
      subst heq
      have hz : sumInt f i0 = 0 := by
        rw [sumInt_congr (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (by omega)), sumInt_zero_fn]
      rw [hz, Int.zero_add]

/-- Update a single coordinate `k` of a monomial `α : Nat → Nat`. -/
def upd (α : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun i => if i = k then v else α i

/-- Sum of `f β` over all monomials `β : Nat → Nat` with `β i ≤ α i` for `i < N` and `β i = 0` for `i ≥ N`. -/
def sumBox : Nat → (Nat → Nat) → ((Nat → Nat) → Int) → Int
  | 0, _, f => f (fun _ => 0)
  | k + 1, α, f =>
    sumInt (fun b => sumBox k α (fun β => f (upd β k b))) (α k + 1)

theorem sumBox_succ (k : Nat) (α : Nat → Nat) (f : (Nat → Nat) → Int) :
    sumBox (k + 1) α f = sumInt (fun b => sumBox k α (fun β => f (upd β k b))) (α k + 1) := rfl

theorem sumBox_congr {N : Nat} {α : Nat → Nat} {f g : (Nat → Nat) → Int}
    (h : ∀ β, (∀ i < N, β i ≤ α i) → (∀ i, N ≤ i → β i = 0) → f β = g β) :
    sumBox N α f = sumBox N α g := by
  induction N generalizing f g with
  | zero => exact h (fun _ => 0) (fun _ hi => by omega) (fun _ _ => rfl)
  | succ k ih =>
    unfold sumBox
    apply sumInt_congr
    intro b hb
    apply ih
    intro β hle hzero
    apply h (upd β k b)
    · intro i hi
      unfold upd
      by_cases hik : i = k
      · rw [if_pos hik]; subst hik; omega
      · rw [if_neg hik]; exact hle i (by omega)
    · intro i hi
      unfold upd
      rw [if_neg (by omega)]
      exact hzero i (by omega)

theorem sumBox_add (N : Nat) (α : Nat → Nat) (f g : (Nat → Nat) → Int) :
    sumBox N α (fun β => f β + g β) = sumBox N α f + sumBox N α g := by
  induction N generalizing f g with
  | zero => rfl
  | succ k ih =>
    unfold sumBox
    rw [← sumInt_add]
    apply sumInt_congr
    intro b _
    exact ih (fun β => f (upd β k b)) (fun β => g (upd β k b))

theorem sumBox_mul_left (N : Nat) (α : Nat → Nat) (c : Int) (f : (Nat → Nat) → Int) :
    sumBox N α (fun β => c * f β) = c * sumBox N α f := by
  induction N generalizing f with
  | zero => rfl
  | succ k ih =>
    unfold sumBox
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro b _
    exact ih (fun β => f (upd β k b))

theorem sumBox_mul_right (N : Nat) (α : Nat → Nat) (f : (Nat → Nat) → Int) (c : Int) :
    sumBox N α (fun β => f β * c) = sumBox N α f * c := by
  induction N generalizing f with
  | zero => rfl
  | succ k ih =>
    unfold sumBox
    rw [← sumInt_mul_right]
    apply sumInt_congr
    intro b _
    exact ih (fun β => f (upd β k b))

theorem sumBox_zero (N : Nat) (α : Nat → Nat) : sumBox N α (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold sumBox
    rw [sumInt_congr (fun _ _ => ih), sumInt_zero_fn]

/-- Substitution `β ↦ α - β` (restricted to `< N`) preserves `sumBox N α`. -/
theorem sumBox_rev (N : Nat) (α : Nat → Nat) (f : (Nat → Nat) → Int) :
    sumBox N α (fun β => f (fun i => if i < N then α i - β i else 0)) = sumBox N α f := by
  -- Prove a slightly more general version where `f` takes a function agreeing on `< N`!
  have hgen : ∀ (M : Nat) (g : (Nat → Nat) → Int),
      sumBox M α (fun β => g (fun i => if i < M then α i - β i else 0)) =
      sumBox M α g := by
    intro M
    induction M with
    | zero =>
      intro g
      unfold sumBox
      dsimp only
      have heq : (fun i => if i < 0 then α i - 0 else 0) = (fun _ => 0) := by
        funext i; simp
      rw [heq]
    | succ k ih =>
      intro g
      unfold sumBox
      rw [← sumInt_rev _ (α k + 1)]
      apply sumInt_congr
      intro b hb
      have hsub : α k + 1 - 1 - b = α k - b := by omega
      rw [hsub]
      let g' : (Nat → Nat) → Int := fun γ => g (upd γ k b)
      have hcongr : sumBox k α (fun β => g (fun i => if i < k + 1 then α i - upd β k (α k - b) i else 0)) =
                    sumBox k α (fun β => g' (fun i => if i < k then α i - β i else 0)) := by
        apply sumBox_congr
        intro β _ _
        unfold g'
        apply congrArg g
        funext i
        unfold upd
        by_cases hik : i = k
        · subst hik; rw [if_pos (Nat.lt_succ_self i), if_pos rfl, if_pos rfl]; omega
        · rw [if_neg hik, if_neg hik]
          dsimp only
          by_cases hlt : i < k
          · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      rw [hcongr, ih g']
  exact hgen N f

/-- Associativity of box summation: summing `β ≤ α` then `γ ≤ β` equals summing `γ ≤ α` then `δ ≤ α - γ`. -/
theorem sumBox_assoc (N : Nat) (α : Nat → Nat) (F : (Nat → Nat) → (Nat → Nat) → Int) :
    sumBox N α (fun β => sumBox N β (fun γ => F γ (fun i => if i < N then β i - γ i else 0))) =
    sumBox N α (fun γ => sumBox N (fun i => if i < N then α i - γ i else 0) (fun δ => F γ δ)) := by
  -- Prove by induction on `N`!
  have hgen : ∀ (M : Nat) (G : (Nat → Nat) → (Nat → Nat) → Int),
      sumBox M α (fun β => sumBox M β (fun γ => G γ (fun i => if i < M then β i - γ i else 0))) =
      sumBox M α (fun γ => sumBox M (fun i => if i < M then α i - γ i else 0) (fun δ => G γ δ)) := by
    intro M
    induction M with
    | zero =>
      intro G
      unfold sumBox
      dsimp only
      unfold sumBox
      dsimp only
      have hz : (fun i => if i < 0 then 0 - 0 else 0) = (fun _ => 0) := by funext i; simp
      rw [hz]
    | succ k ih =>
      intro G
      unfold sumBox
      -- Rewrite LHS and RHS inner `sumBox (k+1)`:
      have hL : sumInt (fun b => sumBox k α (fun β =>
          sumBox (k + 1) (upd β k b) (fun γ =>
            G γ (fun i => if i < k + 1 then upd β k b i - γ i else 0)))) (α k + 1) =
        sumInt (fun b => sumInt (fun c =>
          sumBox k α (fun β => sumBox k β (fun γ =>
            G (upd γ k c) (upd (fun i => if i < k then β i - γ i else 0) k (b - c))))) (b + 1)) (α k + 1) := by
        apply sumInt_congr
        intro b hb
        have hswap_box : ∀ (m : Nat) (H : Nat → (Nat → Nat) → Int),
            sumBox k α (fun β => sumInt (fun c => H c β) m) =
            sumInt (fun c => sumBox k α (fun β => H c β)) m := by
          intro m H
          induction m with
          | zero => simp [sumInt, sumBox_zero]
          | succ j ihj =>
            have : (fun β => sumInt (fun c => H c β) (j + 1)) = (fun β => sumInt (fun c => H c β) j + H j β) := rfl
            rw [this, sumBox_add, ihj, sumInt_succ]
        have hstep1 : sumBox k α (fun β =>
            sumBox (k + 1) (upd β k b) (fun γ =>
              G γ (fun i => if i < k + 1 then upd β k b i - γ i else 0))) =
          sumBox k α (fun β =>
            sumInt (fun c => sumBox k β (fun γ =>
              G (upd γ k c) (upd (fun i => if i < k then β i - γ i else 0) k (b - c)))) (b + 1)) := by
          apply sumBox_congr
          intro β _ _
          rw [sumBox_succ]
          have huk : upd β k b k = b := by unfold upd; simp
          rw [huk]
          apply sumInt_congr
          intro c hc
          have hbox_eq : ∀ (m : Nat) (u v : Nat → Nat) (f : (Nat → Nat) → Int),
              (∀ i < m, u i = v i) → sumBox m u f = sumBox m v f := by
            intro m
            induction m with
            | zero => intro _ _ _ _; rfl
            | succ j ihj =>
              intro u v f huv
              unfold sumBox
              rw [huv j (Nat.lt_succ_self j)]
              apply sumInt_congr
              intro x _
              exact ihj u v (fun γ => f (upd γ j x)) (fun i hi => huv i (Nat.lt_succ_of_lt hi))
          rw [hbox_eq k (upd β k b) β _ (fun i hi => by unfold upd; rw [if_neg (Nat.ne_of_lt hi)])]
          apply sumBox_congr
          intro γ _ _
          apply congrArg (G (upd γ k c))
          funext i
          unfold upd
          by_cases hik : i = k
          · subst hik; rw [if_pos (Nat.lt_succ_self i), if_pos rfl, if_pos rfl, if_pos rfl]
          · rw [if_neg hik, if_neg hik, if_neg hik]
            dsimp only
            by_cases hlt : i < k
            · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
            · rw [if_neg (fun h => hlt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hik)), if_neg hlt]
        rw [hstep1, hswap_box]
      have hR : sumInt (fun c => sumBox k α (fun γ =>
          sumBox (k + 1) (fun i => if i < k + 1 then α i - upd γ k c i else 0)
            (fun δ => G (upd γ k c) δ))) (α k + 1) =
        sumInt (fun c => sumInt (fun d =>
          sumBox k α (fun γ => sumBox k (fun i => if i < k then α i - γ i else 0)
            (fun δ => G (upd γ k c) (upd δ k d)))) (α k - c + 1)) (α k + 1) := by
        apply sumInt_congr
        intro c hc
        have hswap_box : ∀ (m : Nat) (H : Nat → (Nat → Nat) → Int),
            sumBox k α (fun γ => sumInt (fun d => H d γ) m) =
            sumInt (fun d => sumBox k α (fun γ => H d γ)) m := by
          intro m H
          induction m with
          | zero => simp [sumInt, sumBox_zero]
          | succ j ihj =>
            have : (fun γ => sumInt (fun d => H d γ) (j + 1)) = (fun γ => sumInt (fun d => H d γ) j + H j γ) := rfl
            rw [this, sumBox_add, ihj, sumInt_succ]
        have hstep1 : sumBox k α (fun γ =>
            sumBox (k + 1) (fun i => if i < k + 1 then α i - upd γ k c i else 0)
              (fun δ => G (upd γ k c) δ)) =
          sumBox k α (fun γ =>
            sumInt (fun d => sumBox k (fun i => if i < k then α i - γ i else 0)
              (fun δ => G (upd γ k c) (upd δ k d))) (α k - c + 1)) := by
          apply sumBox_congr
          intro γ _ _
          rw [sumBox_succ]
          have huk : (if k < k + 1 then α k - upd γ k c k else 0) = α k - c := by
            rw [if_pos (Nat.lt_succ_self k)]; unfold upd; simp
          rw [huk]
          apply sumInt_congr
          intro d _
          have hbox_eq : ∀ (m : Nat) (u v : Nat → Nat) (f : (Nat → Nat) → Int),
              (∀ i < m, u i = v i) → sumBox m u f = sumBox m v f := by
            intro m
            induction m with
            | zero => intro _ _ _ _; rfl
            | succ j ihj =>
              intro u v f huv
              unfold sumBox
              rw [huv j (Nat.lt_succ_self j)]
              apply sumInt_congr
              intro x _
              exact ihj u v (fun δ => f (upd δ j x)) (fun i hi => huv i (Nat.lt_succ_of_lt hi))
          exact hbox_eq k _ _ _ (fun i hi => by
            rw [if_pos (Nat.lt_succ_of_lt hi), if_pos hi]; unfold upd; rw [if_neg (Nat.ne_of_lt hi)])
        rw [hstep1, hswap_box]
      dsimp only
      rw [hL, hR]
      rw [sumInt_tri (α k) (fun c d =>
        sumBox k α (fun β => sumBox k β (fun γ =>
          G (upd γ k c) (upd (fun i => if i < k then β i - γ i else 0) k d))))]
      apply sumInt_congr
      intro c _
      apply sumInt_congr
      intro d _
      exact ih (fun γ δ => G (upd γ k c) (upd δ k d))
  exact hgen N F

/-- Multivariate polynomials in `N` variables over `Int`, represented by their monomial coefficient map. -/
abbrev Poly := (Nat → Nat) → Int

def polyZero : Poly := fun _ => 0
noncomputable def polyOne : Poly := open Classical in fun α => if ∀ i, α i = 0 then 1 else 0
def polyAdd (f g : Poly) : Poly := fun α => f α + g α
def polyNeg (f : Poly) : Poly := fun α => -f α
def polySmul (c : Int) (f : Poly) : Poly := fun α => c * f α

/-- Multiplication of polynomials in `N` variables: `(f * g)(α) = ∑_{β ≤ α} f(β) * g(α - β)`. -/
def polyMul (N : Nat) (f g : Poly) : Poly :=
  fun α => sumBox N α (fun β => f β * g (fun i => if i < N then α i - β i else 0))

theorem polyMul_comm (N : Nat) (f g : Poly) (α : Nat → Nat) :
    polyMul N f g α = polyMul N g f α := by
  unfold polyMul
  rw [← sumBox_rev N α (fun β => f β * g (fun i => if i < N then α i - β i else 0))]
  apply sumBox_congr
  intro β hle hzero
  rw [Int.mul_comm]
  have heq : (fun i => if i < N then α i - (if i < N then α i - β i else 0) else 0) = β := by
    funext i
    by_cases hi : i < N
    · rw [if_pos hi, if_pos hi]; have := hle i hi; omega
    · rw [if_neg hi]; exact (hzero i (by omega)).symm
  rw [heq]

theorem polyMul_assoc (N : Nat) (f g h : Poly) (α : Nat → Nat) :
    polyMul N (polyMul N f g) h α = polyMul N f (polyMul N g h) α := by
  unfold polyMul
  have h1 : sumBox N α (fun β => sumBox N β (fun γ => f γ * g (fun i => if i < N then β i - γ i else 0)) *
      h (fun i => if i < N then α i - β i else 0)) =
    sumBox N α (fun β => sumBox N β (fun γ => f γ * g (fun i => if i < N then β i - γ i else 0) *
      h (fun i => if i < N then α i - β i else 0))) := by
    apply sumBox_congr; intro β _ _
    rw [← sumBox_mul_right]
  rw [h1]
  have h2 : sumBox N α (fun β => sumBox N β (fun γ => f γ * g (fun i => if i < N then β i - γ i else 0) *
      h (fun i => if i < N then α i - β i else 0))) =
    sumBox N α (fun β => sumBox N β (fun γ => f γ * g (fun i => if i < N then β i - γ i else 0) *
      h (fun i => if i < N then (if i < N then α i - γ i else 0) - (if i < N then β i - γ i else 0) else 0))) := by
    apply sumBox_congr; intro β hβα _
    apply sumBox_congr; intro γ hγβ _
    have heq : (fun i => if i < N then α i - β i else 0) =
               (fun i => if i < N then (if i < N then α i - γ i else 0) - (if i < N then β i - γ i else 0) else 0) := by
      funext i
      by_cases hi : i < N
      · rw [if_pos hi, if_pos hi, if_pos hi, if_pos hi]
        have a := hβα i hi; have b := hγβ i hi
        clear h1
        omega
      · rw [if_neg hi, if_neg hi]
    rw [heq]
  rw [h2, sumBox_assoc N α (fun γ δ => f γ * g δ * h (fun i => if i < N then (if i < N then α i - γ i else 0) - δ i else 0))]
  apply sumBox_congr; intro γ _ _
  rw [← sumBox_mul_left]
  apply sumBox_congr; intro δ _ _
  exact Int.mul_assoc _ _ _

theorem polyMul_add (N : Nat) (f g h : Poly) (α : Nat → Nat) :
    polyMul N f (polyAdd g h) α = polyAdd (polyMul N f g) (polyMul N f h) α := by
  unfold polyMul polyAdd
  rw [← sumBox_add]
  apply sumBox_congr; intro β _ _
  exact Int.mul_add _ _ _

theorem polyAdd_mul (N : Nat) (f g h : Poly) (α : Nat → Nat) :
    polyMul N (polyAdd f g) h α = polyAdd (polyMul N f h) (polyMul N g h) α := by
  rw [polyMul_comm, polyMul_add]
  unfold polyAdd
  rw [polyMul_comm N h f, polyMul_comm N h g]

theorem polyMul_smul_left (N : Nat) (c : Int) (f g : Poly) (α : Nat → Nat) :
    polyMul N (polySmul c f) g α = polySmul c (polyMul N f g) α := by
  unfold polyMul polySmul
  rw [← sumBox_mul_left]
  apply sumBox_congr; intro β _ _
  exact Int.mul_assoc _ _ _

theorem polyMul_zero_right (N : Nat) (f : Poly) (α : Nat → Nat) :
    polyMul N f polyZero α = 0 := by
  unfold polyMul polyZero
  have : (fun β => f β * (0 : Int)) = (fun _ => 0) := by funext β; exact Int.mul_zero _
  rw [this, sumBox_zero]

/-- Computable check that `∀ i < N, α i ≤ 1`. -/
def isUnitVec : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | k + 1, α => decide (α k ≤ 1) && isUnitVec k α

theorem isUnitVec_eq_true_iff (N : Nat) (α : Nat → Nat) :
    isUnitVec N α = true ↔ ∀ i < N, α i ≤ 1 := by
  induction N with
  | zero => simp [isUnitVec]
  | succ k ih =>
    simp only [isUnitVec, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      by_cases hik : i = k
      · subst hik; exact hk
      · exact hlt i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik)
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- Elementary symmetric polynomial `e_k(x_0, ..., x_{N-1})` (100% computable!). -/
def elemPoly (N k : Nat) : Poly :=
  fun α => if isUnitVec N α && decide (sumRange α N = k) then 1 else 0

/-- Complete homogeneous symmetric polynomial `h_k(x_0, ..., x_{N-1})` (100% computable!). -/
def homogPoly (N k : Nat) : Poly :=
  fun α => if decide (sumRange α N = k) then 1 else 0

/-- Sign `(-1)^j` as an `Int`. -/
def signPow (j : Nat) : Int := if j % 2 = 0 then 1 else -1

theorem signPow_succ (j : Nat) : signPow (j + 1) = -signPow j := by
  unfold signPow
  by_cases h : j % 2 = 0
  · have h1 : (j + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (j + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]; rfl

/-- Helper: `∑_{β ≤ s, β ∈ {0,1}^M} (-1)^{∑ β} = 0` whenever `0 < sumRange s M`. -/
theorem sumBox_unitVec_sign_eq_zero (M : Nat) (s : Nat → Nat) (hs : 0 < sumRange s M) :
    sumBox M s (fun β => if isUnitVec M β then signPow (sumRange β M) else 0) = 0 := by
  induction M with
  | zero => simp [sumRange] at hs
  | succ m ihm =>
    unfold sumBox
    rw [sumRange_succ] at hs
    have hisUnit_upd : ∀ β b, isUnitVec (m + 1) (upd β m b) = (decide (b ≤ 1) && isUnitVec m β) := by
      intro β b
      simp only [isUnitVec]
      have h1 : upd β m b m = b := by unfold upd; simp
      rw [h1]
      congr 1
      have hcongr : ∀ r, r ≤ m → isUnitVec r (upd β m b) = isUnitVec r β := by
        intro r hr
        induction r with
        | zero => rfl
        | succ j ihj =>
          simp only [isUnitVec]
          rw [ihj (Nat.le_of_succ_le hr)]
          unfold upd; rw [if_neg (Nat.ne_of_lt hr)]
      exact hcongr m (Nat.le_refl m)
    have hsum_upd : ∀ β b, sumRange (upd β m b) (m + 1) = sumRange β m + b := by
      intro β b
      rw [sumRange_succ]
      have h1 : upd β m b m = b := by unfold upd; simp
      rw [h1]
      congr 1
      exact sumRange_congr (fun i hi => by unfold upd; rw [if_neg (Nat.ne_of_lt hi)])
    have hgt1 : ∀ b, 2 ≤ b →
        sumBox m s (fun β => if isUnitVec (m + 1) (upd β m b) then signPow (sumRange (upd β m b) (m + 1)) else 0) = 0 := by
      intro b hb
      have hdec : decide (b ≤ 1) = false := decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) hb))
      have hz : sumBox m s (fun β => if isUnitVec (m + 1) (upd β m b) then signPow (sumRange (upd β m b) (m + 1)) else 0) =
                sumBox m s (fun _ => 0) := by
        apply sumBox_congr; intro β _ _
        rw [hisUnit_upd, hdec]; rfl
      rw [hz, sumBox_zero]
    by_cases hsm : 0 < s m
    · have htail : ∀ n, 2 ≤ n →
          sumInt (fun b => sumBox m s (fun β =>
            if isUnitVec (m + 1) (upd β m b) then signPow (sumRange (upd β m b) (m + 1)) else 0)) n =
          sumInt (fun b => sumBox m s (fun β =>
            if isUnitVec (m + 1) (upd β m b) then signPow (sumRange (upd β m b) (m + 1)) else 0)) 2 := by
        intro n hn
        induction n with
        | zero => cases hn
        | succ r ihr =>
          by_cases hr2 : 2 ≤ r
          · rw [sumInt_succ, hgt1 r hr2, Int.add_zero, ihr hr2]
          · have hreq : r = 1 := by
              cases r with
              | zero => exact absurd hn (by decide)
              | succ r' =>
                cases r' with
                | zero => rfl
                | succ _ => exact absurd (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hr2
            rw [hreq]
      rw [htail (s m + 1) (Nat.succ_le_succ hsm), sumInt_succ, sumInt_succ, sumInt_zero, Int.zero_add, ← sumBox_add]
      have hcancel : sumBox m s (fun β =>
          (if isUnitVec (m + 1) (upd β m 0) then signPow (sumRange (upd β m 0) (m + 1)) else 0) +
          (if isUnitVec (m + 1) (upd β m 1) then signPow (sumRange (upd β m 1) (m + 1)) else 0)) =
        sumBox m s (fun _ => 0) := by
        apply sumBox_congr; intro β _ _
        rw [hisUnit_upd β 0, hisUnit_upd β 1, hsum_upd β 0, hsum_upd β 1, Nat.add_zero, signPow_succ]
        cases isUnitVec m β <;> simp [Int.add_right_neg]
      rw [hcancel, sumBox_zero]
    · have hsm0 : s m = 0 := Nat.eq_zero_of_not_pos hsm
      rw [hsm0, sumInt_succ, sumInt_zero, Int.zero_add]
      have heq : sumBox m s (fun β =>
          if isUnitVec (m + 1) (upd β m 0) then signPow (sumRange (upd β m 0) (m + 1)) else 0) =
        sumBox m s (fun β => if isUnitVec m β then signPow (sumRange β m) else 0) := by
        apply sumBox_congr; intro β _ _
        rw [hisUnit_upd β 0, hsum_upd β 0, Nat.add_zero]
        cases isUnitVec m β <;> rfl
      rw [heq]
      rw [hsm0, Nat.add_zero] at hs
      exact ihm hs

/-- **THEOREM (`H(t) E(-t) = 1`):**
    For all `N` and all `k ≥ 1`, `∑_{j=0}^k (-1)^j · e_j · h_{k-j} = 0` in `Poly N`! -/
theorem elem_homog_cancel (N k : Nat) (hk : 0 < k) (α : Nat → Nat) :
    sumInt (fun j => signPow j * polyMul N (elemPoly N j) (homogPoly N (k - j)) α) (k + 1) = 0 := by
  have hswap : ∀ (m : Nat) (F : Nat → (Nat → Nat) → Int),
      sumInt (fun j => sumBox N α (fun β => F j β)) m =
      sumBox N α (fun β => sumInt (fun j => F j β) m) := by
    intro m F
    induction m with
    | zero => simp [sumInt, sumBox_zero]
    | succ r ihr =>
      rw [sumInt_succ, ihr, ← sumBox_add]
      rfl
  unfold polyMul
  have h1 : sumInt (fun j => signPow j * sumBox N α (fun β =>
      elemPoly N j β * homogPoly N (k - j) (fun i => if i < N then α i - β i else 0))) (k + 1) =
    sumBox N α (fun β => sumInt (fun j =>
      signPow j * (elemPoly N j β * homogPoly N (k - j) (fun i => if i < N then α i - β i else 0))) (k + 1)) := by
    rw [← hswap]
    apply sumInt_congr; intro j _
    rw [← sumBox_mul_left]
  rw [h1]
  clear h1 hswap
  by_cases hdeg : sumRange α N = k
  · have hinner : sumBox N α (fun β => sumInt (fun j =>
        signPow j * (elemPoly N j β * homogPoly N (k - j) (fun i => if i < N then α i - β i else 0))) (k + 1)) =
      sumBox N α (fun β => if isUnitVec N β then signPow (sumRange β N) else 0) := by
      apply sumBox_congr
      intro β hβα _
      have hsumβ : sumRange β N ≤ k := by rw [← hdeg]; exact sumRange_le hβα
      have hsum_add : sumRange β N + sumRange (fun i => if i < N then α i - β i else 0) N = k := by
        rw [← sumRange_add, ← hdeg]
        apply sumRange_congr
        intro i hi; rw [if_pos hi]; exact Nat.add_sub_of_le (hβα i hi)
      have hsum_sub : sumRange (fun i => if i < N then α i - β i else 0) N = k - sumRange β N := by
        clear hβα hsumβ; omega
      cases hu : isUnitVec N β
      · simp only [Bool.false_eq_true, ite_false]
        have hz0 : sumInt (fun j =>
            signPow j * (elemPoly N j β * homogPoly N (k - j) (fun i => if i < N then α i - β i else 0))) (k + 1) =
          sumInt (fun _ => 0) (k + 1) := by
          apply sumInt_congr; intro j _
          unfold elemPoly; rw [hu]; simp
        rw [hz0, sumInt_zero_fn]
      · simp only [ite_true]
        rw [sumInt_single _ (k + 1) (sumRange β N) (Nat.lt_succ_of_le hsumβ)]
        · unfold elemPoly homogPoly
          rw [hu, hsum_sub]; simp
        · intro j _ hne
          unfold elemPoly
          have hdec : decide (sumRange β N = j) = false := decide_eq_false (Ne.symm hne)
          rw [hu, hdec]; simp
    rw [hinner]
    exact sumBox_unitVec_sign_eq_zero N α (hdeg ▸ hk)
  · have hzero_all : sumBox N α (fun β => sumInt (fun j =>
        signPow j * (elemPoly N j β * homogPoly N (k - j) (fun i => if i < N then α i - β i else 0))) (k + 1)) =
      sumBox N α (fun _ => 0) := by
      apply sumBox_congr; intro β hβα _
      have hsum_add : sumRange β N + sumRange (fun i => if i < N then α i - β i else 0) N = sumRange α N := by
        rw [← sumRange_add]
        apply sumRange_congr; intro i hi; rw [if_pos hi]; exact Nat.add_sub_of_le (hβα i hi)
      have hz_in : sumInt (fun j =>
          signPow j * (elemPoly N j β * homogPoly N (k - j) (fun i => if i < N then α i - β i else 0))) (k + 1) =
        sumInt (fun _ => 0) (k + 1) := by
        apply sumInt_congr; intro j hj
        unfold elemPoly homogPoly
        by_cases h1 : sumRange β N = j
        · have hjle : j ≤ k := Nat.le_of_lt_succ hj
          have hneq : sumRange (fun i => if i < N then α i - β i else 0) N ≠ k - j := by
            intro heq
            apply hdeg
            rw [← hsum_add, h1, heq, Nat.add_sub_of_le hjle]
          rw [decide_eq_false hneq]; simp
        · rw [decide_eq_false h1]; simp
      rw [hz_in, sumInt_zero_fn]
    rw [hzero_all, sumBox_zero]

/-! ## Section 5: Adjacent Swaps, Symmetry/Antisymmetry, Alternants, Dual Pieri, and Pieri -/

/-- Swap adjacent coordinates `p` and `p + 1` of a vector `α : Nat → Nat`. -/
def swapAdj (p : Nat) (α : Nat → Nat) : Nat → Nat :=
  fun i => if i = p then α (p + 1) else if i = p + 1 then α p else α i

theorem swapAdj_invol (p : Nat) (α : Nat → Nat) : swapAdj p (swapAdj p α) = α := by
  funext i
  unfold swapAdj
  by_cases h1 : i = p
  · subst h1
    rw [if_pos rfl, if_neg (by omega), if_pos rfl]
  · by_cases h2 : i = p + 1
    · subst h2
      rw [if_neg h1, if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

theorem swapAdj_self_of_eq {p : Nat} {α : Nat → Nat} (h : α p = α (p + 1)) :
    swapAdj p α = α := by
  funext i
  unfold swapAdj
  by_cases h1 : i = p
  · subst h1; rw [if_pos rfl, ← h]
  · by_cases h2 : i = p + 1
    · subst h2; rw [if_neg h1, if_pos rfl, h]
    · rw [if_neg h1, if_neg h2]

theorem sumRange_swapAdj {N p : Nat} (hp : p + 1 < N) (α : Nat → Nat) :
    sumRange (swapAdj p α) N = sumRange α N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rw [sumRange_succ, sumRange_succ]
    by_cases hpk : p + 1 < k
    · have h1 : swapAdj p α k = α k := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
      rw [h1, ih hpk]
    · have hk : k = p + 1 := by omega
      subst hk
      rw [sumRange_succ, sumRange_succ]
      have hpre : sumRange (swapAdj p α) p = sumRange α p :=
        sumRange_congr (fun i hi => by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)])
      have hp0 : swapAdj p α p = α (p + 1) := by unfold swapAdj; rw [if_pos rfl]
      have hp1 : swapAdj p α (p + 1) = α p := by unfold swapAdj; rw [if_neg (by omega), if_pos rfl]
      rw [hpre, hp0, hp1]; omega

theorem isUnitVec_swapAdj {N p : Nat} (hp : p + 1 < N) (α : Nat → Nat) :
    isUnitVec N (swapAdj p α) = isUnitVec N α := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [isUnitVec]
    by_cases hpk : p + 1 < k
    · have h1 : swapAdj p α k = α k := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
      rw [h1, ih hpk]
    · have hk : k = p + 1 := by omega
      subst hk
      simp only [isUnitVec]
      have hpre : isUnitVec p (swapAdj p α) = isUnitVec p α := by
        have haux : ∀ m, m ≤ p → isUnitVec m (swapAdj p α) = isUnitVec m α := by
          intro m hm
          induction m with
          | zero => rfl
          | succ j ihj =>
            simp only [isUnitVec]
            rw [ihj (by omega)]
            unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
        exact haux p (Nat.le_refl p)
      have hp0 : swapAdj p α p = α (p + 1) := by unfold swapAdj; rw [if_pos rfl]
      have hp1 : swapAdj p α (p + 1) = α p := by unfold swapAdj; rw [if_neg (by omega), if_pos rfl]
      rw [hpre, hp0, hp1]
      cases decide (α p ≤ 1) <;> cases decide (α (p + 1) ≤ 1) <;> cases isUnitVec p α <;> rfl

theorem sumBox_eq_of_eq_lt {M : Nat} {u v : Nat → Nat} (huv : ∀ i < M, u i = v i)
    (f : (Nat → Nat) → Int) : sumBox M u f = sumBox M v f := by
  induction M generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [sumBox_succ, sumBox_succ, huv k (Nat.lt_succ_self k)]
    apply sumInt_congr; intro b _
    exact ih (fun i hi => huv i (Nat.lt_succ_of_lt hi)) (fun β => f (upd β k b))

theorem sumBox_swapAdj {N p : Nat} (hp : p + 1 < N) (α : Nat → Nat) (f : (Nat → Nat) → Int) :
    sumBox N (swapAdj p α) f = sumBox N α (fun β => f (swapAdj p β)) := by
  induction N generalizing f with
  | zero => omega
  | succ k ih =>
    by_cases hpk : p + 1 < k
    · rw [sumBox_succ, sumBox_succ]
      have hk : swapAdj p α k = α k := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
      rw [hk]
      apply sumInt_congr; intro b _
      rw [ih hpk]
      apply sumBox_congr; intro β _ _
      apply congrArg f
      funext i
      by_cases hi1 : i = p
      · subst hi1; simp [upd, swapAdj, Nat.ne_of_lt hpk, Nat.ne_of_lt (Nat.lt_of_succ_lt hpk)]
      · by_cases hi2 : i = p + 1
        · subst hi2; simp [upd, swapAdj, hi1, Nat.ne_of_lt hpk, Nat.ne_of_lt (Nat.lt_of_succ_lt hpk)]
        · by_cases hik : i = k
          · subst hik; simp [upd, swapAdj, hi1, hi2]
          · simp [upd, swapAdj, hi1, hi2, hik]
    · have hk : k = p + 1 := by omega
      subst hk
      rw [sumBox_succ, sumBox_succ]
      have hp1 : swapAdj p α (p + 1) = α p := by unfold swapAdj; rw [if_neg (by omega), if_pos rfl]
      rw [hp1]
      have hL : sumInt (fun b => sumBox (p + 1) (swapAdj p α) (fun β => f (upd β (p + 1) b))) (α p + 1) =
          sumInt (fun b => sumInt (fun c => sumBox p α (fun γ => f (upd (upd γ p c) (p + 1) b))) (α (p + 1) + 1)) (α p + 1) := by
        apply sumInt_congr; intro b _
        rw [sumBox_succ]
        have hp0 : swapAdj p α p = α (p + 1) := by unfold swapAdj; rw [if_pos rfl]
        rw [hp0]
        apply sumInt_congr; intro c _
        exact sumBox_eq_of_eq_lt (fun i hi => by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]) _
      have hR : sumInt (fun c => sumBox (p + 1) α (fun β => f (swapAdj p (upd β (p + 1) c)))) (α (p + 1) + 1) =
          sumInt (fun c => sumInt (fun b => sumBox p α (fun γ => f (upd (upd γ p c) (p + 1) b))) (α p + 1)) (α (p + 1) + 1) := by
        apply sumInt_congr; intro c _
        rw [sumBox_succ]
        apply sumInt_congr; intro b _
        apply sumBox_congr; intro γ _ _
        apply congrArg f
        funext i
        by_cases h1 : i = p
        · subst h1; simp [upd, swapAdj]
        · by_cases h2 : i = p + 1
          · subst h2; simp [upd, swapAdj, h1]
          · simp [upd, swapAdj, h1, h2]
      rw [hL, hR, sumInt_swap]

/-- Symmetric polynomial on `N` variables. -/
def IsSym (N : Nat) (f : Poly) : Prop :=
  ∀ p, p + 1 < N → ∀ α, f (swapAdj p α) = f α

/-- Antisymmetric polynomial on `N` variables. -/
def IsAlt (N : Nat) (g : Poly) : Prop :=
  ∀ p, p + 1 < N → ∀ α, g (swapAdj p α) = -g α

theorem isSym_elemPoly (N k : Nat) : IsSym N (elemPoly N k) := by
  intro p hp α
  unfold elemPoly
  rw [isUnitVec_swapAdj hp, sumRange_swapAdj hp]

theorem isSym_homogPoly (N k : Nat) : IsSym N (homogPoly N k) := by
  intro p hp α
  unfold homogPoly
  rw [sumRange_swapAdj hp]

theorem isAlt_polyMul {N : Nat} {f g : Poly} (hf : IsSym N f) (hg : IsAlt N g) :
    IsAlt N (polyMul N f g) := by
  intro p hp α
  unfold polyMul
  rw [sumBox_swapAdj hp]
  have hneg : -sumBox N α (fun β => f β * g (fun i => if i < N then α i - β i else 0)) =
      (-1 : Int) * sumBox N α (fun β => f β * g (fun i => if i < N then α i - β i else 0)) :=
    Int.neg_eq_neg_one_mul _
  rw [hneg, ← sumBox_mul_left N α (-1)]
  apply sumBox_congr; intro β _ _
  rw [hf p hp β]
  have hpN : p < N := Nat.lt_of_succ_lt hp
  have hsub : (fun i => if i < N then swapAdj p α i - swapAdj p β i else 0) =
      swapAdj p (fun i => if i < N then α i - β i else 0) := by
    funext i
    by_cases h1 : i = p
    · subst h1; simp [swapAdj, hpN, hp]
    · by_cases h2 : i = p + 1
      · subst h2; simp [swapAdj, h1, hpN, hp]
      · simp [swapAdj, h1, h2]
  rw [hsub, hg p hp]
  rw [Int.mul_neg, Int.neg_eq_neg_one_mul]

theorem isAlt_zero (N : Nat) : IsAlt N polyZero := by
  intro _ _ _; rfl

theorem isAlt_add {N : Nat} {f g : Poly} (hf : IsAlt N f) (hg : IsAlt N g) :
    IsAlt N (polyAdd f g) := by
  intro p hp α; unfold polyAdd; rw [hf p hp α, hg p hp α]; omega

theorem isAlt_neg {N : Nat} {f : Poly} (hf : IsAlt N f) : IsAlt N (polyNeg f) := by
  intro p hp α; unfold polyNeg; rw [hf p hp α]

theorem isAlt_smul {N : Nat} (c : Int) {f : Poly} (hf : IsAlt N f) :
    IsAlt N (polySmul c f) := by
  intro p hp α; unfold polySmul; rw [hf p hp α, Int.mul_neg]

/-- Strictly decreasing on `0 .. N - 1`. -/
def StrictDec (N : Nat) (α : Nat → Nat) : Prop :=
  ∀ i, i + 1 < N → α (i + 1) < α i

/-- Weakly decreasing on `0 .. N - 1`. -/
def WeakDec (N : Nat) (α : Nat → Nat) : Prop :=
  ∀ i, i + 1 < N → α (i + 1) ≤ α i

theorem strictDec_lt {N : Nat} {α : Nat → Nat} (h : StrictDec N α) :
    ∀ i j, i < j → j < N → α j < α i := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep := h k hj
    by_cases hik : i = k
    · subst hik; exact hstep
    · exact Nat.lt_trans hstep (ih (by omega) (by omega))

/-- Inversion count `invCount N α = #{ (i, j) : 0 ≤ i < j < N, α i < α j }`. -/
def invCount (N : Nat) (α : Nat → Nat) : Nat :=
  sumRange (fun j => sumRange (fun i => if α i < α j then 1 else 0) j) N

theorem invCount_eq_zero_of_strictDec {N : Nat} {α : Nat → Nat} (h : StrictDec N α) :
    invCount N α = 0 := by
  unfold invCount
  have hz : ∀ j < N, sumRange (fun i => if α i < α j then 1 else 0) j = 0 := by
    intro j hj
    rw [sumRange_congr (fun i hi => by
      have hlt := strictDec_lt h i j hi hj
      rw [if_neg (by omega)])]
    clear h hj
    induction j with
    | zero => rfl
    | succ k ih => rw [sumRange_succ, ih]
  rw [sumRange_congr hz]
  clear hz h
  induction N with
  | zero => rfl
  | succ k ih => rw [sumRange_succ, ih]

theorem invCount_swapAdj_lt {N p : Nat} (hp : p + 1 < N) {α : Nat → Nat} (hlt : α p < α (p + 1)) :
    invCount N (swapAdj p α) + 1 = invCount N α := by
  -- Prove by induction on `M` for `p + 1 < M`:
  have haux : ∀ M, p + 1 < M → invCount M (swapAdj p α) + 1 = invCount M α := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      unfold invCount
      rw [sumRange_succ, sumRange_succ]
      by_cases hpk : p + 1 < k
      · have hih := ih hpk
        unfold invCount at hih
        have hrow : sumRange (fun i => if swapAdj p α i < swapAdj p α k then 1 else 0) k =
            sumRange (fun i => if α i < α k then 1 else 0) k := by
          have hk : swapAdj p α k = α k := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
          rw [hk]
          have hswap := sumRange_swapAdj hpk (fun i => if α i < α k then 1 else 0)
          rw [← hswap]
          apply sumRange_congr; intro i _
          unfold swapAdj
          by_cases h1 : i = p
          · subst h1; simp
          · by_cases h2 : i = p + 1
            · subst h2; simp [h1]
            · simp [h1, h2]
        omega
      · have hk : k = p + 1 := by omega
        subst hk
        rw [sumRange_succ, sumRange_succ]
        have hpre : sumRange (fun j => sumRange (fun i => if swapAdj p α i < swapAdj p α j then 1 else 0) j) p =
            sumRange (fun j => sumRange (fun i => if α i < α j then 1 else 0) j) p := by
          apply sumRange_congr; intro j hj
          apply sumRange_congr; intro i hi
          have hi1 : swapAdj p α i = α i := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
          have hj1 : swapAdj p α j = α j := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
          rw [hi1, hj1]
        have hp0 : swapAdj p α p = α (p + 1) := by unfold swapAdj; rw [if_pos rfl]
        have hp1 : swapAdj p α (p + 1) = α p := by unfold swapAdj; rw [if_neg (by omega), if_pos rfl]
        rw [sumRange_succ, sumRange_succ, hp0, hp1]
        have hr1 : sumRange (fun i => if swapAdj p α i < α (p + 1) then 1 else 0) p =
            sumRange (fun i => if α i < α (p + 1) then 1 else 0) p :=
          sumRange_congr (fun i hi => by
            have : swapAdj p α i = α i := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
            rw [this])
        have hr2 : sumRange (fun i => if swapAdj p α i < α p then 1 else 0) p =
            sumRange (fun i => if α i < α p then 1 else 0) p :=
          sumRange_congr (fun i hi => by
            have : swapAdj p α i = α i := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
            rw [this])
        rw [hpre, hr1, hr2, if_neg (by omega), if_pos hlt]
        omega
  exact haux N hp

/-- **THEOREM (Antisymmetric Uniqueness):**
    If `g` is antisymmetric on `N` and vanishes on all strictly decreasing `α`, then `g = 0`! -/
theorem isAlt_eq_zero_of_strictDec {N : Nat} {g : Poly} (hg : IsAlt N g)
    (hzero : ∀ α, StrictDec N α → g α = 0) : ∀ α, g α = 0 := by
  -- Strong induction on `n = invCount N α`!
  have hstrong : ∀ n, ∀ α, invCount N α ≤ n → g α = 0 := by
    intro n
    induction n with
    | zero =>
      intro α hinv
      -- If `∃ p, p + 1 < N ∧ α p = α (p+1)`, `g α = 0`; cannot have `α p < α (p+1)` since `invCount = 0`!
      by_cases hsd : StrictDec N α
      · exact hzero α hsd
      · -- Find `p` with `p + 1 < N` and `α p ≤ α (p + 1)`:
        have hex : ∃ p, p + 1 < N ∧ α p ≤ α (p + 1) := by
          -- Classical decidability on `∃`
          exact Classical.byContradiction fun hno => hsd (fun i hi => by
            by_cases hlt : α (i + 1) < α i
            · exact hlt
            · exact absurd ⟨i, hi, by omega⟩ hno)
        obtain ⟨p, hp, hle⟩ := hex
        by_cases heq : α p = α (p + 1)
        · have h1 := hg p hp α
          rw [swapAdj_self_of_eq heq] at h1
          omega
        · have hlt : α p < α (p + 1) := by omega
          have := invCount_swapAdj_lt hp hlt
          omega
    | succ k ih =>
      intro α hinv
      by_cases hsd : StrictDec N α
      · exact hzero α hsd
      · have hex : ∃ p, p + 1 < N ∧ α p ≤ α (p + 1) :=
          Classical.byContradiction fun hno => hsd (fun i hi => by
            by_cases hlt : α (i + 1) < α i
            · exact hlt
            · exact absurd ⟨i, hi, by omega⟩ hno)
        obtain ⟨p, hp, hle⟩ := hex
        by_cases heq : α p = α (p + 1)
        · have h1 := hg p hp α
          rw [swapAdj_self_of_eq heq] at h1
          omega
        · have hlt : α p < α (p + 1) := by omega
          have hdec := invCount_swapAdj_lt hp hlt
          have h0 : g (swapAdj p α) = 0 := ih (swapAdj p α) (by omega)
          have h1 := hg p hp α
          omega
  intro α
  exact hstrong (invCount N α) α (Nat.le_refl _)

theorem isAlt_eq_of_strictDec {N : Nat} {f g : Poly} (hf : IsAlt N f) (hg : IsAlt N g)
    (heq : ∀ α, StrictDec N α → f α = g α) : ∀ α, f α = g α := by
  have hdiff : IsAlt N (polyAdd f (polyNeg g)) := isAlt_add hf (isAlt_neg hg)
  have h0 := isAlt_eq_zero_of_strictDec hdiff (fun α hsd => by
    unfold polyAdd polyNeg; rw [heq α hsd]; omega)
  intro α
  have h := h0 α
  unfold polyAdd polyNeg at h
  omega

/-- Multiplicity of value `x` in `α 0, ..., α (N - 1)`. -/
def multN (N : Nat) (α : Nat → Nat) (x : Nat) : Nat :=
  sumRange (fun i => if α i = x then 1 else 0) N

/-- `sameMult N α v` iff `α` and `v` have the same multiset of values on `0 .. N - 1`. -/
def sameMult (N : Nat) (α v : Nat → Nat) : Prop :=
  ∀ x, multN N α x = multN N v x

theorem multN_swapAdj {N p : Nat} (hp : p + 1 < N) (α : Nat → Nat) (x : Nat) :
    multN N (swapAdj p α) x = multN N α x := by
  unfold multN
  have h := sumRange_swapAdj hp (fun i => if α i = x then 1 else 0)
  rw [← h]
  apply sumRange_congr; intro i _
  unfold swapAdj
  by_cases h1 : i = p
  · subst h1; simp
  · by_cases h2 : i = p + 1
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem sameMult_swapAdj {N p : Nat} (hp : p + 1 < N) (α v : Nat → Nat) :
    sameMult N (swapAdj p α) v ↔ sameMult N α v := by
  unfold sameMult
  constructor
  · intro h x; rw [← multN_swapAdj hp]; exact h x
  · intro h x; rw [multN_swapAdj hp]; exact h x

theorem multN_pos_of_lt {N i : Nat} (hi : i < N) (α : Nat → Nat) : 0 < multN N α (α i) := by
  unfold multN
  induction N with
  | zero => omega
  | succ k ih =>
    rw [sumRange_succ]
    by_cases hik : i < k
    · have := ih hik; omega
    · have : i = k := by omega
      subst this; rw [if_pos rfl]; omega

theorem multN_ge_two_of_dup {N p q : Nat} (hpq : p < q) (hq : q < N) {α : Nat → Nat}
    (heq : α p = α q) : 2 ≤ multN N α (α p) := by
  unfold multN
  induction N with
  | zero => omega
  | succ k ih =>
    rw [sumRange_succ]
    by_cases hqk : q < k
    · have := ih hqk; omega
    · have : q = k := by omega
      subst this
      have h1 : 0 < multN q α (α p) := multN_pos_of_lt hpq α
      unfold multN at h1
      rw [if_pos heq.symm]; omega

theorem multN_eq_zero_of_all_ne {N : Nat} {α : Nat → Nat} {x : Nat} (h : ∀ i < N, α i ≠ x) :
    multN N α x = 0 := by
  unfold multN
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ, if_neg (h k (Nat.lt_succ_self k)), Nat.add_zero]
    exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem multN_le_one_of_strictDec {N : Nat} {v : Nat → Nat} (hv : StrictDec N v) (x : Nat) :
    multN N v x ≤ 1 := by
  induction N with
  | zero => simp [multN, sumRange]
  | succ k ih =>
    unfold multN
    rw [sumRange_succ]
    by_cases hx : v k = x
    · rw [if_pos hx]
      have hz : multN k v x = 0 := multN_eq_zero_of_all_ne (fun i hi heq => by
        have hlt := strictDec_lt hv i k hi (Nat.lt_succ_self k)
        omega)
      unfold multN at hz; omega
    · rw [if_neg hx, Nat.add_zero]
      exact ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))

theorem multN_pos_iff {N : Nat} {α : Nat → Nat} {x : Nat} :
    0 < multN N α x ↔ ∃ i < N, α i = x := by
  constructor
  · intro h
    exact Classical.byContradiction fun hno => by
      have hz := multN_eq_zero_of_all_ne (N := N) (α := α) (x := x) (fun i hi heq => hno ⟨i, hi, heq⟩)
      omega
  · rintro ⟨i, hi, rfl⟩
    exact multN_pos_of_lt hi α

theorem strictDec_of_weakDec_of_sameMult {N : Nat} {α v : Nat → Nat}
    (hw : WeakDec N α) (hv : StrictDec N v) (hsm : sameMult N α v) : StrictDec N α := by
  intro i hi
  have hle := hw i hi
  by_cases heq : α i = α (i + 1)
  · exfalso
    have h2 := multN_ge_two_of_dup (Nat.lt_succ_self i) hi heq
    have h1 := multN_le_one_of_strictDec hv (α i)
    have hsm_i := hsm (α i)
    omega
  · omega

theorem eq_of_sameMult_of_strictDec {N : Nat} {α v : Nat → Nat}
    (hα : StrictDec N α) (hv : StrictDec N v) (hsm : sameMult N α v) :
    ∀ i < N, α i = v i := by
  induction N generalizing α v with
  | zero => intro _ hi; omega
  | succ k ih =>
    -- First show `α k = v k` (the MINIMUM value of both!):
    have hmin : α k = v k := by
      have h1 : 0 < multN (k + 1) v (α k) := by rw [← hsm]; exact multN_pos_of_lt (Nat.lt_succ_self k) α
      obtain ⟨j1, hj1, hvj1⟩ := multN_pos_iff.mp h1
      have h2 : 0 < multN (k + 1) α (v k) := by rw [hsm]; exact multN_pos_of_lt (Nat.lt_succ_self k) v
      obtain ⟨j2, hj2, hαj2⟩ := multN_pos_iff.mp h2
      have hle1 : v k ≤ α k := by
        by_cases hjk : j1 = k
        · subst hjk; omega
        · have := strictDec_lt hv j1 k (by omega) (Nat.lt_succ_self k); omega
      have hle2 : α k ≤ v k := by
        by_cases hjk : j2 = k
        · subst hjk; omega
        · have := strictDec_lt hα j2 k (by omega) (Nat.lt_succ_self k); omega
      omega
    have hsm' : sameMult k α v := by
      intro x
      have hx := hsm x
      unfold multN at hx ⊢
      rw [sumRange_succ, sumRange_succ, hmin] at hx
      omega
    have hih := ih (fun i hi => hα i (Nat.lt_succ_of_lt hi))
                   (fun i hi => hv i (Nat.lt_succ_of_lt hi)) hsm'
    intro i hi
    by_cases hik : i < k
    · exact hih i hik
    · have : i = k := by omega
      subst this; exact hmin

/-- Alternant `alt N v`: for strictly decreasing `v`, `alt N v α = (-1)^{inv(α)}` if `sameMult N α v`, else `0`. -/
noncomputable def alt (N : Nat) (v : Nat → Nat) : Poly := open Classical in
  fun α => if sameMult N α v then signPow (invCount N α) else 0

theorem isAlt_alt {N : Nat} {v : Nat → Nat} (hv : StrictDec N v) : IsAlt N (alt N v) := by
  intro p hp α
  unfold alt
  by_cases hsm : sameMult N α v
  · rw [if_pos ((sameMult_swapAdj hp α v).mpr hsm), if_pos hsm]
    by_cases heq : α p = α (p + 1)
    · exfalso
      have h2 := multN_ge_two_of_dup (Nat.lt_succ_self p) hp heq
      have h1 := multN_le_one_of_strictDec hv (α p)
      have hsm_p := hsm (α p)
      omega
    · by_cases hlt : α p < α (p + 1)
      · have hinv := invCount_swapAdj_lt hp hlt
        rw [← hinv, signPow_succ]
        omega
      · have hgt : α (p + 1) < α p := by omega
        have hlt' : swapAdj p α p < swapAdj p α (p + 1) := by
          unfold swapAdj; rw [if_pos rfl, if_neg (by omega), if_pos rfl]; exact hgt
        have hinv := invCount_swapAdj_lt hp hlt'
        rw [swapAdj_invol] at hinv
        rw [← hinv, signPow_succ]
  · rw [if_neg (fun h => hsm ((sameMult_swapAdj hp α v).mp h)), if_neg hsm]; rfl

/-- Staircase-shifted partition `lam + δ_N`: `(lam + δ_N)_i = lam_i + (N - 1 - i)` for `i < N`. -/
def Part.lamPlusDelta (N : Nat) (lam : Part) : Nat → Nat :=
  fun i => if i < N then lam.val i + (N - 1 - i) else 0

theorem strictDec_lamPlusDelta (N : Nat) (lam : Part) : StrictDec N (Part.lamPlusDelta N lam) := by
  intro i hi
  unfold Part.lamPlusDelta
  rw [if_pos hi, if_pos (by omega)]
  have := lam.anti i
  omega

/-- Recover a partition `lam` with `ℓ(lam) ≤ N` from any strictly decreasing vector `α` on `0 .. N - 1`. -/
def Part.ofStrictDec (N : Nat) (α : Nat → Nat) (h : StrictDec N α) : Part where
  val i := if i < N then α i - (N - 1 - i) else 0
  anti i := by
    dsimp only
    by_cases h1 : i + 1 < N
    · rw [if_pos h1, if_pos (by omega)]
      have hstep := h i h1
      omega
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨N, fun i hi => by dsimp only; rw [if_neg (by omega)]⟩

theorem Part.ofStrictDec_ge (N : Nat) (α : Nat → Nat) (h : StrictDec N α) (r : Nat) (hr : N ≤ r) :
    (Part.ofStrictDec N α h).val r = 0 := by
  unfold Part.ofStrictDec; dsimp only; rw [if_neg (by omega)]

theorem strictDec_ge_staircase {N : Nat} {α : Nat → Nat} (h : StrictDec N α) :
    ∀ i < N, N - 1 - i ≤ α i := by
  -- Backward induction from `i = N - 1` down to `0` via `d = N - 1 - i`:
  have haux : ∀ d i, i < N → N - 1 - i = d → d ≤ α i := by
    intro d
    induction d with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ k ih =>
      intro i hi hdi
      have hi1 : i + 1 < N := by omega
      have h1 := ih (i + 1) hi1 (by omega)
      have h2 := h i hi1
      omega
  intro i hi
  exact haux (N - 1 - i) i hi rfl

theorem Part.lamPlusDelta_ofStrictDec (N : Nat) (α : Nat → Nat) (h : StrictDec N α) :
    ∀ i < N, Part.lamPlusDelta N (Part.ofStrictDec N α h) i = α i := by
  intro i hi
  unfold Part.lamPlusDelta Part.ofStrictDec
  dsimp only
  rw [if_pos hi, if_pos hi]
  have := strictDec_ge_staircase h i hi
  omega

open Classical in
theorem alt_lamPlusDelta_strictDec (N : Nat) (lam : Part) (hlam : ∀ r, N ≤ r → lam.val r = 0)
    (α : Nat → Nat) (hα : StrictDec N α) :
    alt N (Part.lamPlusDelta N lam) α = if Part.ofStrictDec N α hα = lam then 1 else 0 := by
  unfold alt
  by_cases heq : Part.ofStrictDec N α hα = lam
  · have hsm : sameMult N α (Part.lamPlusDelta N lam) := by
      intro x; unfold multN
      apply sumRange_congr; intro i hi
      rw [← heq, Part.lamPlusDelta_ofStrictDec N α hα i hi]
    rw [if_pos hsm, if_pos heq, invCount_eq_zero_of_strictDec hα]; rfl
  · have hnsm : ¬ sameMult N α (Part.lamPlusDelta N lam) := by
      intro hsm
      apply heq
      have hlt := eq_of_sameMult_of_strictDec hα (strictDec_lamPlusDelta N lam) hsm
      apply Part.ext; intro i
      by_cases hi : i < N
      · have h1 := hlt i hi
        unfold Part.lamPlusDelta at h1; rw [if_pos hi] at h1
        unfold Part.ofStrictDec; dsimp only; rw [if_pos hi]; omega
      · rw [Part.ofStrictDec_ge N α hα i (by omega), hlam i (by omega)]
    rw [if_neg hnsm, if_neg heq]

/-- Sum of `Int`-valued function over a list. -/
def sumListInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumListInt f xs

theorem sumListInt_congr {α : Type} {f g : α → Int} {L : List α} (h : ∀ x ∈ L, f x = g x) :
    sumListInt f L = sumListInt g L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [sumListInt]
    rw [h a (List.mem_cons_self _ _), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sumListInt_zero {α : Type} (L : List α) : sumListInt (fun _ => 0) L = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [sumListInt, ih]

theorem sumListInt_add {α : Type} (f g : α → Int) (L : List α) :
    sumListInt (fun x => f x + g x) L = sumListInt f L + sumListInt g L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [sumListInt, ih]; omega

theorem sumListInt_mul_left {α : Type} (c : Int) (f : α → Int) (L : List α) :
    sumListInt (fun x => c * f x) L = c * sumListInt f L := by
  induction L with
  | nil => simp [sumListInt]
  | cons _ _ ih => simp only [sumListInt, ih, Int.mul_add]

theorem sumListInt_neg {α : Type} (f : α → Int) (L : List α) :
    sumListInt (fun x => -f x) L = -sumListInt f L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [sumListInt, ih]; omega

theorem sumListInt_eq_single {α : Type} {f : α → Int} {L : List α} (hnd : L.Nodup)
    (x0 : α) (hx0 : x0 ∈ L) (hzero : ∀ x ∈ L, x ≠ x0 → f x = 0) :
    sumListInt f L = f x0 := by
  induction L with
  | nil => cases hx0
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumListInt]
    rcases List.mem_cons.mp hx0 with rfl | hx0'
    · have hz : sumListInt f as = 0 := by
        rw [sumListInt_congr (fun x hx => hzero x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx))), sumListInt_zero]
      omega
    · have ha0 : f a = 0 := hzero a (List.mem_cons_self _ _) (fun h => hnd.1 (h ▸ hx0'))
      rw [ha0, Int.zero_add]
      exact ih hnd.2 hx0' (fun x hx hne => hzero x (List.mem_cons_of_mem _ hx) hne)

theorem sumListInt_swap {α β : Type} (f : α → β → Int) (L1 : List α) (L2 : List β) :
    sumListInt (fun a => sumListInt (fun b => f a b) L2) L1 =
    sumListInt (fun b => sumListInt (fun a => f a b) L1) L2 := by
  induction L1 with
  | nil => simp [sumListInt, sumListInt_zero]
  | cons a as ih =>
    simp only [sumListInt, ih]
    rw [← sumListInt_add]

theorem isAlt_sumListInt {α : Type} {N : Nat} {L : List α} {F : α → Poly}
    (hF : ∀ x ∈ L, IsAlt N (F x)) : IsAlt N (fun β => sumListInt (fun x => F x β) L) := by
  induction L with
  | nil => intro _ _ _; rfl
  | cons a as ih =>
    intro p hp β
    dsimp only
    simp only [sumListInt]
    have h1 := hF a (List.mem_cons_self _ _) p hp β
    have h2 := ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) p hp β
    dsimp only at h2
    rw [h1, h2]
    omega

/-- Bounding partition `addKToAll N k μ`: adds `k` to rows `0 .. N - 1`, zero for `≥ N`. -/
def Part.addKToAll (N k : Nat) (μ : Part) : Part where
  val r := if r < N then μ.val r + k else 0
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < N
    · rw [if_pos h1, if_pos (by omega)]; have := μ.anti r; omega
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨N, fun r hr => by dsimp only; rw [if_neg (by omega)]⟩

theorem Part.le_addKToAll {N k : Nat} {lam μ : Part}
    (hN : ∀ r, N ≤ r → lam.val r = 0) (hle : ∀ r < N, lam.val r ≤ μ.val r + k) :
    Part.le lam (Part.addKToAll N k μ) := by
  intro r; unfold Part.addKToAll; dsimp only
  by_cases hr : r < N
  · rw [if_pos hr]; exact hle r hr
  · rw [if_neg hr, hN r (by omega)]; exact Nat.le_refl 0

theorem sumBox_eq_single {N : Nat} {α β0 : Nat → Nat} {f : (Nat → Nat) → Int}
    (hle : ∀ i < N, β0 i ≤ α i) (hz : ∀ i, N ≤ i → β0 i = 0)
    (hzero : ∀ β, (∀ i < N, β i ≤ α i) → (∀ i, N ≤ i → β i = 0) → β ≠ β0 → f β = 0) :
    sumBox N α f = f β0 := by
  induction N generalizing f β0 with
  | zero =>
    unfold sumBox
    have h0 : β0 = fun _ => 0 := funext fun i => hz i (Nat.zero_le i)
    rw [h0]
  | succ k ih =>
    rw [sumBox_succ]
    rw [sumInt_single _ (α k + 1) (β0 k) (Nat.lt_succ_of_le (hle k (Nat.lt_succ_self k)))]
    · let β0' : Nat → Nat := fun i => if i < k then β0 i else 0
      have hupd : upd β0' k (β0 k) = β0 := by
        funext i; unfold upd β0'
        by_cases hik : i = k
        · subst hik; rw [if_pos rfl]
        · rw [if_neg hik]
          by_cases hlt : i < k
          · rw [if_pos hlt]
          · rw [if_neg hlt]; exact (hz i (by omega)).symm
      have hgoal := ih (f := fun β => f (upd β k (β0 k))) (β0 := β0')
        (fun i hi => by unfold β0'; rw [if_pos hi]; exact hle i (Nat.lt_succ_of_lt hi))
        (fun i hi => by unfold β0'; rw [if_neg (by omega)])
        (fun β hβle hβz hne => by
          apply hzero (upd β k (β0 k))
          · intro i hi; unfold upd
            by_cases hik : i = k
            · subst hik; rw [if_pos rfl]; exact hle i (Nat.lt_succ_self i)
            · rw [if_neg hik]; exact hβle i (by omega)
          · intro i hi; unfold upd; rw [if_neg (by omega)]; exact hβz i (by omega)
          · intro heq; apply hne; funext i
            by_cases hi : i < k
            · have h1 := congrFun heq i
              unfold upd at h1; rw [if_neg (by omega)] at h1
              unfold β0'; rw [if_pos hi]; exact h1
            · rw [hβz i (by omega)]; unfold β0'; rw [if_neg hi])
      dsimp only at hgoal
      rw [hupd] at hgoal
      exact hgoal
    · intro b _ hne
      have hz_all : sumBox k α (fun β => f (upd β k b)) = sumBox k α (fun _ => 0) := by
        apply sumBox_congr; intro β hβle hβz
        apply hzero (upd β k b)
        · intro i hi; unfold upd
          by_cases hik : i = k
          · subst hik; rw [if_pos rfl]; omega
          · rw [if_neg hik]; exact hβle i (by omega)
        · intro i hi; unfold upd; rw [if_neg (by omega)]; exact hβz i (by omega)
        · intro heq; apply hne
          have h1 := congrFun heq k
          unfold upd at h1; rw [if_pos rfl] at h1; exact h1
      rw [hz_all, sumBox_zero]

open Classical in
/-- **THEOREM (Dual Pieri Rule):**
    `e_k · alt_N(μ + δ) = ∑_{λ / μ vert strip of size k, ℓ(λ) ≤ N} alt_N(λ + δ)`! -/
theorem dual_pieri (N k : Nat) (μ : Part) (hμN : ∀ r, N ≤ r → μ.val r = 0) (α : Nat → Nat) :
    polyMul N (elemPoly N k) (alt N (Part.lamPlusDelta N μ)) α =
    sumListInt (fun lam =>
      if Part.IsVertStrip lam μ ∧ lam.size = μ.size + k then alt N (Part.lamPlusDelta N lam) α else 0)
      (Part.subParts (Part.addKToAll N 1 μ)) := by
  -- Both sides are antisymmetric on `N`, so it suffices to check strictly decreasing `α`!
  apply isAlt_eq_of_strictDec
    (isAlt_polyMul (isSym_elemPoly N k) (isAlt_alt (strictDec_lamPlusDelta N μ)))
    (isAlt_sumListInt (fun lam _ => by
      by_cases hc : Part.IsVertStrip lam μ ∧ lam.size = μ.size + k
      · intro p hp γ; dsimp only; rw [if_pos hc, if_pos hc]; exact isAlt_alt (strictDec_lamPlusDelta N lam) p hp γ
      · intro p hp γ; dsimp only; rw [if_neg hc, if_neg hc]; rfl))
  intro γ hγ
  let lam0 := Part.ofStrictDec N γ hγ
  have hlam0N : ∀ r, N ≤ r → lam0.val r = 0 := Part.ofStrictDec_ge N γ hγ
  have hlam0_eq : ∀ i < N, Part.lamPlusDelta N lam0 i = γ i := Part.lamPlusDelta_ofStrictDec N γ hγ
  -- Evaluate RHS at `γ`:
  have hRHS : sumListInt (fun lam =>
      if Part.IsVertStrip lam μ ∧ lam.size = μ.size + k then alt N (Part.lamPlusDelta N lam) γ else 0)
      (Part.subParts (Part.addKToAll N 1 μ)) =
    if Part.IsVertStrip lam0 μ ∧ lam0.size = μ.size + k then 1 else 0 := by
    by_cases hc0 : Part.IsVertStrip lam0 μ ∧ lam0.size = μ.size + k
    · rw [if_pos hc0]
      have hmem0 : lam0 ∈ Part.subParts (Part.addKToAll N 1 μ) := by
        rw [Part.mem_subParts_iff]
        exact Part.le_addKToAll hlam0N (fun r _ => (hc0.1 r).2)
      rw [sumListInt_eq_single (Part.nodup_subParts _) lam0 hmem0]
      · rw [if_pos hc0, alt_lamPlusDelta_strictDec N lam0 hlam0N γ hγ, if_pos rfl]
      · intro lam hlam hne
        have hlamN : ∀ r, N ≤ r → lam.val r = 0 := fun r hr => by
          have := (Part.mem_subParts_iff _ _).mp hlam r
          unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        by_cases hc : Part.IsVertStrip lam μ ∧ lam.size = μ.size + k
        · rw [if_pos hc, alt_lamPlusDelta_strictDec N lam hlamN γ hγ, if_neg (Ne.symm hne)]
        · rw [if_neg hc]
    · rw [if_neg hc0]
      have hz : sumListInt (fun lam =>
          if Part.IsVertStrip lam μ ∧ lam.size = μ.size + k then alt N (Part.lamPlusDelta N lam) γ else 0)
          (Part.subParts (Part.addKToAll N 1 μ)) =
        sumListInt (fun _ => 0) (Part.subParts (Part.addKToAll N 1 μ)) := by
        apply sumListInt_congr; intro lam hlam
        have hlamN : ∀ r, N ≤ r → lam.val r = 0 := fun r hr => by
          have := (Part.mem_subParts_iff _ _).mp hlam r
          unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        by_cases hc : Part.IsVertStrip lam μ ∧ lam.size = μ.size + k
        · rw [if_pos hc, alt_lamPlusDelta_strictDec N lam hlamN γ hγ]
          have hne : lam0 ≠ lam := fun h => hc0 (h ▸ hc)
          rw [if_neg hne]
        · rw [if_neg hc]
      rw [hz, sumListInt_zero]
  rw [hRHS]
  -- Evaluate LHS at `γ`:
  unfold polyMul
  -- Key observation: for any `β ≤ γ` with `isUnitVec N β = true`, `γ - β` is WEAKLY decreasing!
  -- So if `sameMult N (γ - β) (μ + δ)`, then `γ - β = μ + δ` on `< N`, forcing `β_i = lam0_i - μ_i`!
  have hkey : ∀ β, (∀ i < N, β i ≤ γ i) → (∀ i, N ≤ i → β i = 0) →
      elemPoly N k β * alt N (Part.lamPlusDelta N μ) (fun i => if i < N then γ i - β i else 0) ≠ 0 →
      Part.IsVertStrip lam0 μ ∧ lam0.size = μ.size + k ∧
      β = (fun i => if i < N then lam0.val i - μ.val i else 0) := by
    intro β hβle hβz hne0
    have hu : isUnitVec N β = true ∧ sumRange β N = k := by
      unfold elemPoly at hne0
      cases hu1 : isUnitVec N β <;> cases hs1 : decide (sumRange β N = k)
      · rw [hu1, hs1] at hne0; simp at hne0
      · rw [hu1, hs1] at hne0; simp at hne0
      · rw [hu1, hs1] at hne0; simp at hne0
      · exact ⟨rfl, of_decide_eq_true hs1⟩
    have hβ01 : ∀ i < N, β i ≤ 1 := (isUnitVec_eq_true_iff N β).mp hu.1
    have hsm : sameMult N (fun i => if i < N then γ i - β i else 0) (Part.lamPlusDelta N μ) := by
      unfold alt at hne0
      by_cases h : sameMult N (fun i => if i < N then γ i - β i else 0) (Part.lamPlusDelta N μ)
      · exact h
      · rw [if_neg h] at hne0; simp at hne0
    have hwd : WeakDec N (fun i => if i < N then γ i - β i else 0) := by
      intro i hi; dsimp only
      rw [if_pos hi, if_pos (by omega)]
      have hstep := hγ i hi
      have h1 := hβ01 i (by omega)
      omega
    have hsd : StrictDec N (fun i => if i < N then γ i - β i else 0) :=
      strictDec_of_weakDec_of_sameMult hwd (strictDec_lamPlusDelta N μ) hsm
    have heq_lt := eq_of_sameMult_of_strictDec hsd (strictDec_lamPlusDelta N μ) hsm
    have hβ_eq : ∀ i < N, β i = lam0.val i - μ.val i ∧ μ.val i ≤ lam0.val i := by
      intro i hi
      have h1 := heq_lt i hi
      rw [if_pos hi] at h1
      have h2 := hlam0_eq i hi
      unfold Part.lamPlusDelta at h1 h2
      rw [if_pos hi] at h1 h2
      have hle_i := hβle i hi
      omega
    have hvs : Part.IsVertStrip lam0 μ := by
      intro r
      by_cases hr : r < N
      · have h1 := hβ_eq r hr
        have h2 := hβ01 r hr
        omega
      · rw [hlam0N r (by omega), hμN r (by omega)]; omega
    have hsz : lam0.size = μ.size + k := by
      rw [lam0.size_eq_sumRange N hlam0N, μ.size_eq_sumRange N hμN, ← hu.2, ← sumRange_add]
      apply sumRange_congr; intro i hi
      have h1 := hβ_eq i hi
      omega
    refine ⟨hvs, hsz, funext fun i => ?_⟩
    by_cases hi : i < N
    · rw [if_pos hi]; exact (hβ_eq i hi).1
    · rw [if_neg hi]; exact hβz i (by omega)
  by_cases hc0 : Part.IsVertStrip lam0 μ ∧ lam0.size = μ.size + k
  · rw [if_pos hc0]
    let β0 : Nat → Nat := fun i => if i < N then lam0.val i - μ.val i else 0
    have hβ0_le : ∀ i < N, β0 i ≤ γ i := by
      intro i hi; unfold β0; rw [if_pos hi]
      have h2 := hlam0_eq i hi; unfold Part.lamPlusDelta at h2; rw [if_pos hi] at h2; omega
    have hβ0_z : ∀ i, N ≤ i → β0 i = 0 := fun i hi => by unfold β0; rw [if_neg (by omega)]
    rw [sumBox_eq_single hβ0_le hβ0_z (fun β hβle hβz hne => by
      by_cases h0 : elemPoly N k β * alt N (Part.lamPlusDelta N μ) (fun i => if i < N then γ i - β i else 0) = 0
      · exact h0
      · exfalso; exact hne (hkey β hβle hβz h0).2.2)]
    have hu0 : isUnitVec N β0 = true := (isUnitVec_eq_true_iff N β0).mpr (fun i hi => by
      unfold β0; rw [if_pos hi]; have := hc0.1 i; omega)
    have hs0 : sumRange β0 N = k := by
      have hadd : sumRange μ.val N + sumRange β0 N = sumRange lam0.val N := by
        rw [← sumRange_add]
        apply sumRange_congr; intro i hi; unfold β0; rw [if_pos hi]; have := (hc0.1 i).1; omega
      rw [← μ.size_eq_sumRange N hμN, ← lam0.size_eq_sumRange N hlam0N] at hadd
      omega
    have he1 : elemPoly N k β0 = 1 := by unfold elemPoly; rw [hu0, hs0]; simp
    have hsub : (fun i => if i < N then γ i - β0 i else 0) = Part.lamPlusDelta N μ := by
      funext i
      by_cases hi : i < N
      · rw [if_pos hi]
        have h2 := hlam0_eq i hi; unfold Part.lamPlusDelta at h2 ⊢; rw [if_pos hi] at h2 ⊢
        unfold β0; rw [if_pos hi]; have := (hc0.1 i).1; omega
      · rw [if_neg hi]; unfold Part.lamPlusDelta; rw [if_neg hi]
    have ha1 : alt N (Part.lamPlusDelta N μ) (Part.lamPlusDelta N μ) = 1 := by
      unfold alt
      have hsm_self : sameMult N (Part.lamPlusDelta N μ) (Part.lamPlusDelta N μ) := fun _ => rfl
      rw [if_pos hsm_self, invCount_eq_zero_of_strictDec (strictDec_lamPlusDelta N μ)]; rfl
    rw [he1, hsub, ha1]; rfl
  · rw [if_neg hc0]
    have hz : sumBox N γ (fun β => elemPoly N k β * alt N (Part.lamPlusDelta N μ) (fun i => if i < N then γ i - β i else 0)) =
        sumBox N γ (fun _ => 0) := by
      apply sumBox_congr; intro β hβle hβz
      by_cases h0 : elemPoly N k β * alt N (Part.lamPlusDelta N μ) (fun i => if i < N then γ i - β i else 0) = 0
      · exact h0
      · exfalso; have h := hkey β hβle hβz h0; exact hc0 ⟨h.1, h.2.1⟩
    rw [hz, sumBox_zero]

/-- Helper: if `f` is an involution on a `Nodup` list `L` (for all `x ∈ L` with `g x ≠ 0`,
    `f x ∈ L`, `f (f x) = x`, and `g (f x) = -g x`), then `sumListInt g L = 0`! -/
theorem sumListInt_eq_zero_of_invol {α : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (g : α → Int) (f : α → α)
    (hmem : ∀ x ∈ L, g x ≠ 0 → f x ∈ L)
    (hinvol : ∀ x ∈ L, g x ≠ 0 → f (f x) = x)
    (hneg : ∀ x ∈ L, g x ≠ 0 → g (f x) = -g x) :
    sumListInt g L = 0 := by
  -- Helper: `sumListInt g L = g a + sumListInt g (L.erase a)` when `a ∈ L`!
  have herase : ∀ (M : List α) (a : α), a ∈ M → sumListInt g M = g a + sumListInt g (M.erase a) := by
    intro M a ha
    induction M with
    | nil => cases ha
    | cons x xs ih =>
      simp only [sumListInt]
      by_cases hxa : x = a
      · subst hxa; simp [List.erase]
      · have hne : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
        simp only [List.erase, hne, sumListInt]
        have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        rw [ih ha']; omega
  -- Strong induction on `L.length`:
  have hstrong : ∀ n (M : List α), M.length ≤ n → M.Nodup →
      (∀ x ∈ M, g x ≠ 0 → f x ∈ M) →
      (∀ x ∈ M, g x ≠ 0 → f (f x) = x) →
      (∀ x ∈ M, g x ≠ 0 → g (f x) = -g x) →
      sumListInt g M = 0 := by
    intro n
    induction n with
    | zero =>
      intro M hlen _ _ _ _
      cases M with
      | nil => rfl
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro M hlen hndM hmemM hinvolM hnegM
      cases M with
      | nil => rfl
      | cons a as =>
        rw [List.nodup_cons] at hndM
        by_cases ha0 : g a = 0
        · simp only [sumListInt, ha0, Int.zero_add]
          apply ih as (by simp at hlen; omega) hndM.2
          · intro x hx hgx
            have hfx := hmemM x (List.mem_cons_of_mem _ hx) hgx
            rcases List.mem_cons.mp hfx with hfa | hfas
            · exfalso
              have h1 := hnegM x (List.mem_cons_of_mem _ hx) hgx
              rw [hfa, ha0] at h1; omega
            · exact hfas
          · intro x hx hgx; exact hinvolM x (List.mem_cons_of_mem _ hx) hgx
          · intro x hx hgx; exact hnegM x (List.mem_cons_of_mem _ hx) hgx
        · have hfa_mem := hmemM a (List.mem_cons_self _ _) ha0
          have hneg_a := hnegM a (List.mem_cons_self _ _) ha0
          have hfa_ne : f a ≠ a := fun h => by rw [h] at hneg_a; omega
          have hfa_as : f a ∈ as := (List.mem_cons.mp hfa_mem).resolve_left hfa_ne
          simp only [sumListInt]
          rw [herase as (f a) hfa_as, hneg_a]
          have hrest : sumListInt g (as.erase (f a)) = 0 := by
            have hlen' : (as.erase (f a)).length ≤ k := by
              have h1 : (as.erase (f a)).length < as.length := by
                have := List.length_erase_of_mem hfa_as
                have : 0 < as.length := List.length_pos_of_mem hfa_as
                omega
              simp at hlen; omega
            have hnd' : (as.erase (f a)).Nodup := hndM.2.erase (f a)
            apply ih (as.erase (f a)) hlen' hnd'
            · intro x hx hgx
              have hx_as : x ∈ as := List.mem_of_mem_erase hx
              have hx_ne_fa : x ≠ f a := fun heq => by
                subst heq
                have := (List.Nodup.mem_erase_iff hndM.2).mp hx
                exact this.1 rfl
              have hx_ne_a : x ≠ a := fun heq => hndM.1 (heq ▸ hx_as)
              have hfx := hmemM x (List.mem_cons_of_mem _ hx_as) hgx
              have hfx_ne_a : f x ≠ a := fun heq => by
                have hinv := hinvolM x (List.mem_cons_of_mem _ hx_as) hgx
                rw [heq] at hinv; exact hx_ne_fa hinv.symm
              have hfx_ne_fa : f x ≠ f a := fun heq => by
                have hinv1 := hinvolM x (List.mem_cons_of_mem _ hx_as) hgx
                have hinv2 := hinvolM a (List.mem_cons_self _ _) ha0
                rw [heq, hinv2] at hinv1; exact hx_ne_a hinv1.symm
              have hfx_as : f x ∈ as := (List.mem_cons.mp hfx).resolve_left hfx_ne_a
              exact (List.Nodup.mem_erase_iff hndM.2).mpr ⟨hfx_ne_fa, hfx_as⟩
            · intro x hx hgx; exact hinvolM x (List.mem_cons_of_mem _ (List.mem_of_mem_erase hx)) hgx
            · intro x hx hgx; exact hnegM x (List.mem_cons_of_mem _ (List.mem_of_mem_erase hx)) hgx
          rw [hrest]; omega
  exact hstrong L.length L (Nat.le_refl _) hnd hmem hinvol hneg

open Classical in
/-- Combinatorial cancellation lemma for Pieri:
    for `μ ⊆ lam` with `μ.size < lam.size` and `∀ r ≥ N, lam.val r = 0`,
    `∑_{ν ⊆ lam} (if IsHorizStrip ν μ ∧ IsVertStrip lam ν then (-1)^{lam.size - ν.size} else 0) = 0`! -/
theorem pieri_alternating_cancel (N : Nat) (lam μ : Part)
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμlam : Part.le μ lam) (hlt_sz : μ.size < lam.size) :
    sumListInt (fun ν =>
      if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam ν then signPow (lam.size - ν.size) else 0)
      (Part.subParts lam) = 0 := by
  classical
  -- Find the SMALLEST row `i0 < N` where `μ.val i0 < lam.val i0`!
  have hex : ∃ i0 < N, μ.val i0 < lam.val i0 ∧ ∀ j < i0, lam.val j = μ.val j := by
    have hdiff : ∃ i < N, μ.val i < lam.val i :=
      Classical.byContradiction fun hno => by
        have heq : lam = μ := Part.ext fun i => by
          by_cases hi : i < N
          · have h1 := hμlam i
            have h2 : ¬ (μ.val i < lam.val i) := fun h => hno ⟨i, hi, h⟩
            omega
          · have h1 := hlamN i (by omega); have h2 := hμlam i; omega
        subst heq; exact Nat.lt_irrefl _ hlt_sz
    have hmin : ∀ m, (∃ i < m, μ.val i < lam.val i) →
        ∃ i0 < m, μ.val i0 < lam.val i0 ∧ ∀ j < i0, lam.val j = μ.val j := by
      intro m
      induction m with
      | zero => rintro ⟨_, hi, _⟩; omega
      | succ r ihr =>
        rintro ⟨i, hi, hlt⟩
        by_cases hprev : ∃ j < r, μ.val j < lam.val j
        · obtain ⟨i0, hi0, hlt0, hmin0⟩ := ihr hprev
          exact ⟨i0, Nat.lt_succ_of_lt hi0, hlt0, hmin0⟩
        · have hir : i = r := by
            by_cases h : i < r
            · exact absurd ⟨i, h, hlt⟩ hprev
            · omega
          subst hir
          refine ⟨i, Nat.lt_succ_self i, hlt, fun j hj => ?_⟩
          have h1 := hμlam j
          have h2 : ¬ (μ.val j < lam.val j) := fun h => hprev ⟨j, hj, h⟩
          omega
    exact hmin N hdiff
  obtain ⟨i0, hi0N, hlt0, hmin0⟩ := hex
  -- Define the involution `toggle ν` toggling row `i0` between `lam.val i0` and `lam.val i0 - 1`
  -- whenever `IsHorizStrip ν μ ∧ IsVertStrip lam ν`:
  let toggle : Part → Part := fun ν =>
    if h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam ν then
      if hhi : ν.val i0 = lam.val i0 then
        { val := fun r => if r = i0 then lam.val i0 - 1 else ν.val r
          anti := fun r => by
            dsimp only
            by_cases h1 : r + 1 = i0
            · rw [if_pos h1, if_neg (by omega)]
              have := ν.anti r; rw [h1] at this; omega
            · by_cases h2 : r = i0
              · rw [if_neg h1, if_pos h2]
                subst h2; have := (h.1 r).2; omega
              · rw [if_neg h1, if_neg h2]; exact ν.anti r
          bound := ⟨N, fun r hr => by
            dsimp only
            by_cases h1 : r = i0
            · omega
            · rw [if_neg h1]; have := (h.2 r).1; have := hlamN r hr; omega⟩ }
      else
        { val := fun r => if r = i0 then lam.val i0 else ν.val r
          anti := fun r => by
            dsimp only
            by_cases h1 : r + 1 = i0
            · rw [if_pos h1, if_neg (by omega)]
              have hlam_r : lam.val r = μ.val r := hmin0 r (by omega)
              have hμ_r : μ.val r ≤ ν.val r := (h.1 r).1
              have hla : lam.val i0 ≤ lam.val r := by rw [← h1]; exact lam.anti r
              omega
            · by_cases h2 : r = i0
              · rw [if_neg h1, if_pos h2]
                have := ν.anti r; have := (h.2 i0).1; subst h2; omega
              · rw [if_neg h1, if_neg h2]; exact ν.anti r
          bound := ⟨N, fun r hr => by
            dsimp only
            by_cases h1 : r = i0
            · omega
            · rw [if_neg h1]; have := (h.2 r).1; have := hlamN r hr; omega⟩ }
    else ν
  have htoggle_valid : ∀ ν, (h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam ν) →
      (Part.IsHorizStrip (toggle ν) μ ∧ Part.IsVertStrip lam (toggle ν)) ∧
      toggle (toggle ν) = ν ∧
      signPow (lam.size - (toggle ν).size) = -signPow (lam.size - ν.size) := by
    intro ν h
    have hνN : ∀ r, N ≤ r → ν.val r = 0 := fun r hr => by
      have := (h.2 r).1; have := hlamN r hr; omega
    by_cases hhi : ν.val i0 = lam.val i0
    · have htval : ∀ r, (toggle ν).val r = if r = i0 then lam.val i0 - 1 else ν.val r := fun r => by
        unfold toggle; rw [dif_pos h, dif_pos hhi]
      have htN : ∀ r, N ≤ r → (toggle ν).val r = 0 := fun r hr => by
        rw [htval, if_neg (by omega)]; exact hνN r hr
      have hhs' : Part.IsHorizStrip (toggle ν) μ := by
        intro r; rw [htval r, htval (r + 1)]
        have hr := h.1 r
        by_cases h1 : r = i0
        · subst h1; rw [if_pos rfl, if_neg (by omega)]; omega
        · by_cases h2 : r + 1 = i0
          · rw [if_neg h1, if_pos h2]; subst h2; omega
          · rw [if_neg h1, if_neg h2]; exact hr
      have hvs' : Part.IsVertStrip lam (toggle ν) := by
        intro r; rw [htval r]
        have hr := h.2 r
        by_cases h1 : r = i0
        · subst h1; rw [if_pos rfl]; omega
        · rw [if_neg h1]; exact hr
      have hne' : ¬ ((toggle ν).val i0 = lam.val i0) := by
        rw [htval, if_pos rfl]; omega
      have hinv : toggle (toggle ν) = ν := by
        apply Part.ext; intro r
        have h1 : (toggle (toggle ν)).val r = if r = i0 then lam.val i0 else (toggle ν).val r := by
          unfold toggle; rw [dif_pos ⟨hhs', hvs'⟩, dif_neg hne']
        rw [h1, htval r]
        by_cases hr : r = i0
        · subst hr; rw [if_pos rfl]; exact hhi.symm
        · rw [if_neg hr, if_neg hr]
      have hsz : ν.size = (toggle ν).size + 1 := by
        rw [ν.size_eq_sumRange N hνN, (toggle ν).size_eq_sumRange N htN]
        have hdiff : ∀ m, (i0 < m → sumRange ν.val m = sumRange (toggle ν).val m + 1) ∧
                          (m ≤ i0 → sumRange ν.val m = sumRange (toggle ν).val m) := by
          intro m
          induction m with
          | zero => simp [sumRange]
          | succ k ihk =>
            rw [sumRange_succ, sumRange_succ, htval k]
            constructor
            · intro hk
              by_cases h1 : i0 < k
              · rw [if_neg (by omega), ihk.1 h1]; omega
              · have : k = i0 := by omega
                subst this; rw [if_pos rfl, ihk.2 (Nat.le_refl k)]; omega
            · intro hk
              rw [if_neg (by omega), ihk.2 (by omega)]
        exact (hdiff N).1 hi0N
      have hle_sz : ν.size ≤ lam.size := Part.size_le_of_le (fun r => (h.2 r).1)
      have hsign : signPow (lam.size - (toggle ν).size) = -signPow (lam.size - ν.size) := by
        have hsub : lam.size - (toggle ν).size = (lam.size - ν.size) + 1 := by omega
        rw [hsub, signPow_succ]
      exact ⟨⟨hhs', hvs'⟩, hinv, hsign⟩
    · have hlo : ν.val i0 = lam.val i0 - 1 := by have := h.2 i0; omega
      have htval : ∀ r, (toggle ν).val r = if r = i0 then lam.val i0 else ν.val r := fun r => by
        unfold toggle; rw [dif_pos h, dif_neg hhi]
      have htN : ∀ r, N ≤ r → (toggle ν).val r = 0 := fun r hr => by
        rw [htval, if_neg (by omega)]; exact hνN r hr
      have hhs' : Part.IsHorizStrip (toggle ν) μ := by
        intro r; rw [htval r, htval (r + 1)]
        have hr := h.1 r
        by_cases h1 : r = i0
        · subst h1; rw [if_pos rfl, if_neg (by omega)]; omega
        · by_cases h2 : r + 1 = i0
          · rw [if_neg h1, if_pos h2]
            have hlam_r : lam.val r = μ.val r := hmin0 r (by omega)
            have hla : lam.val i0 ≤ lam.val r := by rw [← h2]; exact lam.anti r
            omega
          · rw [if_neg h1, if_neg h2]; exact hr
      have hvs' : Part.IsVertStrip lam (toggle ν) := by
        intro r; rw [htval r]
        have hr := h.2 r
        by_cases h1 : r = i0
        · subst h1; rw [if_pos rfl]; omega
        · rw [if_neg h1]; exact hr
      have hhi' : (toggle ν).val i0 = lam.val i0 := by rw [htval, if_pos rfl]
      have hinv : toggle (toggle ν) = ν := by
        apply Part.ext; intro r
        have h1 : (toggle (toggle ν)).val r = if r = i0 then lam.val i0 - 1 else (toggle ν).val r := by
          unfold toggle; rw [dif_pos ⟨hhs', hvs'⟩, dif_pos hhi']
        rw [h1, htval r]
        by_cases hr : r = i0
        · subst hr; rw [if_pos rfl]; exact hlo.symm
        · rw [if_neg hr, if_neg hr]
      have hsz : (toggle ν).size = ν.size + 1 := by
        rw [ν.size_eq_sumRange N hνN, (toggle ν).size_eq_sumRange N htN]
        have hdiff : ∀ m, (i0 < m → sumRange (toggle ν).val m = sumRange ν.val m + 1) ∧
                          (m ≤ i0 → sumRange (toggle ν).val m = sumRange ν.val m) := by
          intro m
          induction m with
          | zero => simp [sumRange]
          | succ k ihk =>
            rw [sumRange_succ, sumRange_succ, htval k]
            constructor
            · intro hk
              by_cases h1 : i0 < k
              · rw [if_neg (by omega), ihk.1 h1]; omega
              · have : k = i0 := by omega
                subst this; rw [if_pos rfl, ihk.2 (Nat.le_refl k)]; omega
            · intro hk
              rw [if_neg (by omega), ihk.2 (by omega)]
        exact (hdiff N).1 hi0N
      have hle_sz : (toggle ν).size ≤ lam.size := Part.size_le_of_le (fun r => (hvs' r).1)
      have hsign : signPow (lam.size - (toggle ν).size) = -signPow (lam.size - ν.size) := by
        have hsub : lam.size - ν.size = (lam.size - (toggle ν).size) + 1 := by omega
        rw [hsub, signPow_succ]; omega
      exact ⟨⟨hhs', hvs'⟩, hinv, hsign⟩
  apply sumListInt_eq_zero_of_invol (Part.subParts lam) (Part.nodup_subParts lam) _ toggle
  · intro ν _ hne
    by_cases h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam ν
    · rw [Part.mem_subParts_iff]
      exact fun r => ((htoggle_valid ν h).1.2 r).1
    · exfalso; rw [if_neg h] at hne; exact hne rfl
  · intro ν _ hne
    by_cases h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam ν
    · exact (htoggle_valid ν h).2.1
    · exfalso; rw [if_neg h] at hne; exact hne rfl
  · intro ν _ hne
    by_cases h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam ν
    · have hv := htoggle_valid ν h
      rw [if_pos hv.1, if_pos h]
      exact hv.2.2
    · exfalso; rw [if_neg h] at hne; exact hne rfl

/-- Helper: `polyMul N (homogPoly N 0) g α = g α` when `g` only depends on `α` on `< N`?
    Actually for ANY `g`, `polyMul N (homogPoly N 0) g α = g (fun i => if i < N then α i else 0)`. -/
theorem polyMul_homogZero (N : Nat) (g : Poly) (α : Nat → Nat) :
    polyMul N (homogPoly N 0) g α = g (fun i => if i < N then α i else 0) := by
  unfold polyMul
  rw [sumBox_eq_single (β0 := fun _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => rfl)]
  · unfold homogPoly
    have hz : sumRange (fun _ => 0) N = 0 := by
      clear α g
      induction N with
      | zero => rfl
      | succ k ih => rw [sumRange_succ, ih]
    rw [hz]; simp
  · intro β _ hβz hne
    unfold homogPoly
    have hpos : sumRange β N ≠ 0 := by
      intro h0
      apply hne; funext i
      by_cases hi : i < N
      · have hle : ∀ m, i < m → β i ≤ sumRange β m := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            rw [sumRange_succ]
            by_cases hik : i < k
            · have := ih hik; omega
            · have : i = k := by omega
              subst this; omega
        have := hle N hi; omega
      · exact hβz i (by omega)
    rw [decide_eq_false hpos]; simp

theorem polyMul_elemZero (N : Nat) (g : Poly) (α : Nat → Nat) :
    polyMul N (elemPoly N 0) g α = g (fun i => if i < N then α i else 0) := by
  unfold polyMul
  rw [sumBox_eq_single (β0 := fun _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => rfl)]
  · unfold elemPoly
    have hz : sumRange (fun _ => 0) N = 0 := by
      clear α g
      induction N with
      | zero => rfl
      | succ k ih => rw [sumRange_succ, ih]
    have hu : isUnitVec N (fun _ => 0) = true := (isUnitVec_eq_true_iff N _).mpr (fun _ _ => by omega)
    rw [hu, hz]; simp
  · intro β _ hβz hne
    unfold elemPoly
    have hpos : sumRange β N ≠ 0 := by
      intro h0
      apply hne; funext i
      by_cases hi : i < N
      · have hle : ∀ m, i < m → β i ≤ sumRange β m := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            rw [sumRange_succ]
            by_cases hik : i < k
            · have := ih hik; omega
            · have : i = k := by omega
              subst this; omega
        have := hle N hi; omega
      · exact hβz i (by omega)
    rw [decide_eq_false hpos]; simp

/-- Helper: `alt N v` only depends on `α` on `0 .. N - 1`! -/
theorem alt_restrict (N : Nat) (v α : Nat → Nat) :
    alt N v (fun i => if i < N then α i else 0) = alt N v α := by
  unfold alt
  have hsm : sameMult N (fun i => if i < N then α i else 0) v ↔ sameMult N α v := by
    unfold sameMult multN
    have hcongr : ∀ x, sumRange (fun i => if (if i < N then α i else 0) = x then 1 else 0) N =
                       sumRange (fun i => if α i = x then 1 else 0) N := fun x =>
      sumRange_congr (fun i hi => by rw [if_pos hi])
    constructor
    · intro h x; rw [← hcongr x]; exact h x
    · intro h x; rw [hcongr x]; exact h x
  have hinv : invCount N (fun i => if i < N then α i else 0) = invCount N α := by
    unfold invCount
    apply sumRange_congr; intro j hj
    apply sumRange_congr; intro i hi
    dsimp only
    rw [if_pos (Nat.lt_trans hi hj), if_pos hj]
  by_cases h : sameMult N α v
  · rw [if_pos (hsm.mpr h), if_pos h, hinv]
  · rw [if_neg (fun h' => h (hsm.mp h')), if_neg h]

theorem polyMul_sumListInt_right {α : Type} (N : Nat) (f : Poly) (L : List α) (G : α → Poly) (β : Nat → Nat) :
    polyMul N f (fun γ => sumListInt (fun x => G x γ) L) β =
    sumListInt (fun x => polyMul N f (G x) β) L := by
  induction L with
  | nil =>
    simp only [sumListInt]
    exact polyMul_zero_right N f β
  | cons a as ih =>
    simp only [sumListInt]
    rw [← ih]
    exact polyMul_add N f (G a) (fun γ => sumListInt (fun x => G x γ) as) β

theorem polyMul_sumInt_left (N m : Nat) (F : Nat → Poly) (g : Poly) (α : Nat → Nat) :
    polyMul N (fun β => sumInt (fun j => F j β) m) g α =
    sumInt (fun j => polyMul N (F j) g α) m := by
  induction m with
  | zero =>
    simp only [sumInt]
    rw [polyMul_comm]
    exact polyMul_zero_right N g α
  | succ k ih =>
    simp only [sumInt]
    rw [← ih]
    exact polyAdd_mul N (fun β => sumInt (fun j => F j β) k) (F k) g α

open Classical in
/-- **THEOREM (Pieri Rule):**
    `h_k · alt_N(μ + δ) = ∑_{λ / μ horiz strip of size k, ℓ(λ) ≤ N} alt_N(λ + δ)`! -/
theorem pieri (N k : Nat) (μ : Part) (hμN : ∀ r, N ≤ r → μ.val r = 0) (α : Nat → Nat) :
    polyMul N (homogPoly N k) (alt N (Part.lamPlusDelta N μ)) α =
    sumListInt (fun lam =>
      if Part.IsHorizStrip lam μ ∧ lam.size = μ.size + k then alt N (Part.lamPlusDelta N lam) α else 0)
      (Part.subParts (Part.addKToAll N k μ)) := by
  -- Strong induction on `k`!
  have hstrong : ∀ m, ∀ k ≤ m, ∀ α,
      polyMul N (homogPoly N k) (alt N (Part.lamPlusDelta N μ)) α =
      sumListInt (fun lam =>
        if Part.IsHorizStrip lam μ ∧ lam.size = μ.size + k then alt N (Part.lamPlusDelta N lam) α else 0)
        (Part.subParts (Part.addKToAll N k μ)) := by
    intro m
    induction m with
    | zero =>
      intro k hk α
      have hk0 : k = 0 := by omega
      subst hk0
      rw [polyMul_homogZero, alt_restrict]
      have hmem : μ ∈ Part.subParts (Part.addKToAll N 0 μ) := by
        rw [Part.mem_subParts_iff]
        exact Part.le_addKToAll hμN (fun _ _ => by omega)
      rw [sumListInt_eq_single (Part.nodup_subParts _) μ hmem]
      · have hhs : Part.IsHorizStrip μ μ := fun r => ⟨Nat.le_refl _, μ.anti r⟩
        rw [if_pos ⟨hhs, rfl⟩]
      · intro lam _ hne
        by_cases hc : Part.IsHorizStrip lam μ ∧ lam.size = μ.size + 0
        · exfalso; exact hne (Part.eq_of_le_of_size_eq (fun r => (hc.1 r).1) (by have := hc.2; omega)).symm
        · rw [if_neg hc]
    | succ r ihr =>
      intro k hk
      by_cases hkr : k ≤ r
      · exact ihr k hkr
      · have hkeq : k = r + 1 := by omega
        subst hkeq
        -- Both sides are `IsAlt N`, so it suffices to check strictly decreasing `γ`!
        apply isAlt_eq_of_strictDec
          (isAlt_polyMul (isSym_homogPoly N (r + 1)) (isAlt_alt (strictDec_lamPlusDelta N μ)))
          (isAlt_sumListInt (fun lam _ => by
            by_cases hc : Part.IsHorizStrip lam μ ∧ lam.size = μ.size + (r + 1)
            · intro p hp γ; dsimp only; rw [if_pos hc, if_pos hc]; exact isAlt_alt (strictDec_lamPlusDelta N lam) p hp γ
            · intro p hp γ; dsimp only; rw [if_neg hc, if_neg hc]; rfl))
        intro γ hγ
        let lam0 := Part.ofStrictDec N γ hγ
        have hlam0N : ∀ i, N ≤ i → lam0.val i = 0 := Part.ofStrictDec_ge N γ hγ
        -- Step 1: Evaluate RHS at `γ`:
        have hRHS : sumListInt (fun lam =>
            if Part.IsHorizStrip lam μ ∧ lam.size = μ.size + (r + 1) then alt N (Part.lamPlusDelta N lam) γ else 0)
            (Part.subParts (Part.addKToAll N (r + 1) μ)) =
          if Part.IsHorizStrip lam0 μ ∧ lam0.size = μ.size + (r + 1) then 1 else 0 := by
          by_cases hc0 : Part.IsHorizStrip lam0 μ ∧ lam0.size = μ.size + (r + 1)
          · rw [if_pos hc0]
            have hmem0 : lam0 ∈ Part.subParts (Part.addKToAll N (r + 1) μ) := by
              rw [Part.mem_subParts_iff]
              apply Part.le_addKToAll hlam0N
              intro i hi
              -- `lam0.val i - μ.val i ≤ lam0.size - μ.size = r + 1`!
              have hdiff_le : lam0.val i - μ.val i ≤ lam0.size - μ.size := by
                rw [lam0.size_eq_sumRange N hlam0N, μ.size_eq_sumRange N hμN]
                have hadd : sumRange μ.val N + sumRange (fun j => lam0.val j - μ.val j) N = sumRange lam0.val N := by
                  rw [← sumRange_add]
                  apply sumRange_congr; intro j _; have := (hc0.1 j).1; omega
                have hsingle : ∀ m, i < m → lam0.val i - μ.val i ≤ sumRange (fun j => lam0.val j - μ.val j) m := by
                  intro m hm
                  induction m with
                  | zero => omega
                  | succ n ihn =>
                    rw [sumRange_succ]
                    by_cases hin : i < n
                    · have := ihn hin; omega
                    · have : i = n := by omega
                      subst this; omega
                have := hsingle N hi
                omega
              omega
            rw [sumListInt_eq_single (Part.nodup_subParts _) lam0 hmem0]
            · rw [if_pos hc0, alt_lamPlusDelta_strictDec N lam0 hlam0N γ hγ, if_pos rfl]
            · intro lam hlam hne
              have hlamN : ∀ i, N ≤ i → lam.val i = 0 := fun i hi => by
                have := (Part.mem_subParts_iff _ _).mp hlam i
                unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
              by_cases hc : Part.IsHorizStrip lam μ ∧ lam.size = μ.size + (r + 1)
              · rw [if_pos hc, alt_lamPlusDelta_strictDec N lam hlamN γ hγ, if_neg (Ne.symm hne)]
              · rw [if_neg hc]
          · rw [if_neg hc0]
            have hz : sumListInt (fun lam =>
                if Part.IsHorizStrip lam μ ∧ lam.size = μ.size + (r + 1) then alt N (Part.lamPlusDelta N lam) γ else 0)
                (Part.subParts (Part.addKToAll N (r + 1) μ)) =
              sumListInt (fun _ => 0) (Part.subParts (Part.addKToAll N (r + 1) μ)) := by
              apply sumListInt_congr; intro lam hlam
              have hlamN : ∀ i, N ≤ i → lam.val i = 0 := fun i hi => by
                have := (Part.mem_subParts_iff _ _).mp hlam i
                unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
              by_cases hc : Part.IsHorizStrip lam μ ∧ lam.size = μ.size + (r + 1)
              · rw [if_pos hc, alt_lamPlusDelta_strictDec N lam hlamN γ hγ]
                have hne : lam0 ≠ lam := fun h => hc0 (h ▸ hc)
                rw [if_neg hne]
              · rw [if_neg hc]
            rw [hz, sumListInt_zero]
        rw [hRHS]
        -- Step 2: Use `elem_homog_cancel N (r + 1)` multiplied on the right by `alt N (μ + δ)`!
        have hcancel : sumInt (fun j => signPow j *
            polyMul N (elemPoly N j) (polyMul N (homogPoly N (r + 1 - j)) (alt N (Part.lamPlusDelta N μ))) γ) (r + 2) = 0 := by
          have h0 : polyMul N (fun β => sumInt (fun j => signPow j *
              polyMul N (elemPoly N j) (homogPoly N (r + 1 - j)) β) (r + 2))
              (alt N (Part.lamPlusDelta N μ)) γ = 0 := by
            have hfn : (fun β => sumInt (fun j => signPow j *
                polyMul N (elemPoly N j) (homogPoly N (r + 1 - j)) β) (r + 2)) = polyZero :=
              funext fun β => elem_homog_cancel N (r + 1) (Nat.zero_lt_succ r) β
            rw [hfn, polyMul_comm, polyMul_zero_right]
          rw [polyMul_sumInt_left] at h0
          rw [← h0]
          apply sumInt_congr; intro j _
          have hsmul : signPow j * polyMul N (elemPoly N j) (polyMul N (homogPoly N (r + 1 - j)) (alt N (Part.lamPlusDelta N μ))) γ =
              polyMul N (polySmul (signPow j) (elemPoly N j)) (polyMul N (homogPoly N (r + 1 - j)) (alt N (Part.lamPlusDelta N μ))) γ :=
            (polyMul_smul_left N (signPow j) (elemPoly N j) _ γ).symm
          rw [hsmul, ← polyMul_assoc]
          have hsmul2 : polyMul N (polySmul (signPow j) (elemPoly N j)) (homogPoly N (r + 1 - j)) =
              fun β => signPow j * polyMul N (elemPoly N j) (homogPoly N (r + 1 - j)) β :=
            funext fun β => polyMul_smul_left N (signPow j) (elemPoly N j) (homogPoly N (r + 1 - j)) β
          rw [hsmul2]
        -- Split off `j = 0` from `hcancel`:
        have hsplit : ∀ m (f : Nat → Int), sumInt f (m + 1) = f 0 + sumInt (fun j => f (j + 1)) m := by
          intro m f
          induction m with
          | zero => simp [sumInt]
          | succ s ihs => rw [sumInt_succ, ihs, sumInt_succ]; omega
        rw [hsplit (r + 1)] at hcancel
        have hj0 : signPow 0 * polyMul N (elemPoly N 0)
            (polyMul N (homogPoly N (r + 1 - 0)) (alt N (Part.lamPlusDelta N μ))) γ =
            polyMul N (homogPoly N (r + 1)) (alt N (Part.lamPlusDelta N μ)) γ := by
          rw [polyMul_elemZero]
          have h1 : signPow 0 = 1 := rfl
          rw [h1, Int.one_mul, Nat.sub_zero]
          -- `polyMul N f g (restrict γ) = polyMul N f g γ`:
          unfold polyMul
          rw [sumBox_eq_of_eq_lt (v := γ) (fun i hi => by rw [if_pos hi])]
          apply sumBox_congr; intro β _ _
          congr 2; funext i
          by_cases hi : i < N
          · simp [hi]
          · simp [hi]
        rw [hj0] at hcancel
        -- Step 3: Rewrite each `j + 1` term (`0 ≤ j < r + 1`) using IH + Dual Pieri!
        have hterm : ∀ j < r + 1,
            signPow (j + 1) * polyMul N (elemPoly N (j + 1))
              (polyMul N (homogPoly N (r + 1 - (j + 1))) (alt N (Part.lamPlusDelta N μ))) γ =
            sumListInt (fun ν =>
              if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
              then signPow (j + 1) else 0) (Part.subParts lam0) := by
          intro j hj
          have hsub : r + 1 - (j + 1) = r - j := by omega
          rw [hsub]
          have hih_eq : polyMul N (homogPoly N (r - j)) (alt N (Part.lamPlusDelta N μ)) =
              fun β => sumListInt (fun ν =>
                if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + (r - j) then alt N (Part.lamPlusDelta N ν) β else 0)
                (Part.subParts (Part.addKToAll N (r - j) μ)) :=
            funext fun β => ihr (r - j) (by omega) β
          rw [hih_eq, polyMul_sumListInt_right, ← sumListInt_mul_left]
          -- Each `ν` term in `subParts (addKToAll N (r-j) μ)` simplifies via `dual_pieri`!
          have hν_eval : ∀ ν ∈ Part.subParts (Part.addKToAll N (r - j) μ),
              signPow (j + 1) * polyMul N (elemPoly N (j + 1))
                (fun β => if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + (r - j) then alt N (Part.lamPlusDelta N ν) β else 0) γ =
              if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
              then signPow (j + 1) else 0 := by
            intro ν hν
            have hνN : ∀ i, N ≤ i → ν.val i = 0 := fun i hi => by
              have := (Part.mem_subParts_iff _ _).mp hν i
              unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
            by_cases h1 : Part.IsHorizStrip ν μ ∧ ν.size = μ.size + (r - j)
            · have hfn : (fun β => if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + (r - j) then alt N (Part.lamPlusDelta N ν) β else 0) =
                  alt N (Part.lamPlusDelta N ν) := funext fun β => if_pos h1
              rw [hfn, dual_pieri N (j + 1) ν hνN γ]
              -- Collapse the inner `dual_pieri` sum at strictly decreasing `γ`!
              by_cases h2 : Part.IsVertStrip lam0 ν ∧ lam0.size = ν.size + (j + 1)
              · have hmem0 : lam0 ∈ Part.subParts (Part.addKToAll N 1 ν) := by
                  rw [Part.mem_subParts_iff]; exact Part.le_addKToAll hlam0N (fun i _ => (h2.1 i).2)
                rw [sumListInt_eq_single (Part.nodup_subParts _) lam0 hmem0]
                · rw [if_pos h2, alt_lamPlusDelta_strictDec N lam0 hlam0N γ hγ, if_pos rfl, Int.mul_one]
                  rw [if_pos ⟨h1.1, h2.1, by omega, h2.2⟩]
                · intro lam hlam hne
                  have hlamN : ∀ i, N ≤ i → lam.val i = 0 := fun i hi => by
                    have := (Part.mem_subParts_iff _ _).mp hlam i
                    unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
                  by_cases hc : Part.IsVertStrip lam ν ∧ lam.size = ν.size + (j + 1)
                  · rw [if_pos hc, alt_lamPlusDelta_strictDec N lam hlamN γ hγ, if_neg (Ne.symm hne)]
                  · rw [if_neg hc]
              · have hz : sumListInt (fun lam =>
                    if Part.IsVertStrip lam ν ∧ lam.size = ν.size + (j + 1) then alt N (Part.lamPlusDelta N lam) γ else 0)
                    (Part.subParts (Part.addKToAll N 1 ν)) =
                  sumListInt (fun _ => 0) (Part.subParts (Part.addKToAll N 1 ν)) := by
                  apply sumListInt_congr; intro lam hlam
                  have hlamN : ∀ i, N ≤ i → lam.val i = 0 := fun i hi => by
                    have := (Part.mem_subParts_iff _ _).mp hlam i
                    unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
                  by_cases hc : Part.IsVertStrip lam ν ∧ lam.size = ν.size + (j + 1)
                  · rw [if_pos hc, alt_lamPlusDelta_strictDec N lam hlamN γ hγ, if_neg (fun (h : lam0 = lam) => h2 (h ▸ hc))]
                  · rw [if_neg hc]
                rw [hz, sumListInt_zero, Int.mul_zero]
                have hnot : ¬ (Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)) :=
                  fun hc => h2 ⟨hc.2.1, hc.2.2.2⟩
                rw [if_neg hnot]
            · have hfn : (fun β => if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + (r - j) then alt N (Part.lamPlusDelta N ν) β else 0) =
                  polyZero := funext fun β => if_neg h1
              rw [hfn, polyMul_zero_right, Int.mul_zero]
              have hnot : ¬ (Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)) :=
                fun hc => h1 ⟨hc.1, by omega⟩
              rw [if_neg hnot]
          rw [sumListInt_congr hν_eval]
          -- Now switch the summation domain from `subParts (addKToAll N (r-j) μ)` to `subParts lam0`!
          -- Both are `Nodup` lists containing EVERY `ν` where the summand is nonzero!
          have hdom_eq : ∀ (L1 L2 : List Part) (F : Part → Int), L1.Nodup → L2.Nodup →
              (∀ x, F x ≠ 0 → (x ∈ L1 ↔ x ∈ L2)) → sumListInt F L1 = sumListInt F L2 := by
            intro L1 L2 F hnd1 hnd2 hiff
            have haux : ∀ (A B : List Part), A.Nodup → B.Nodup →
                (∀ x, F x ≠ 0 → (x ∈ A ↔ x ∈ B)) → sumListInt F A = sumListInt F B := by
              intro A
              induction A with
              | nil =>
                intro B _ _ hiff'
                simp only [sumListInt]
                have hz : sumListInt F B = sumListInt (fun _ => 0) B := by
                  apply sumListInt_congr; intro x hx
                  by_cases h0 : F x = 0
                  · exact h0
                  · exfalso; have := (hiff' x h0).mpr hx; cases this
                rw [hz, sumListInt_zero]
              | cons a as iha =>
                intro B hndA hndB hiff'
                rw [List.nodup_cons] at hndA
                simp only [sumListInt]
                by_cases ha0 : F a = 0
                · rw [ha0, Int.zero_add]
                  apply iha B hndA.2 hndB
                  intro x hFx
                  have h := hiff' x hFx
                  have hxa : x ≠ a := fun heq => hFx (heq ▸ ha0)
                  simp only [List.mem_cons, hxa, false_or] at h
                  exact h
                · have haB : a ∈ B := (hiff' a ha0).mp (List.mem_cons_self _ _)
                  have herase : ∀ (M : List Part) (y : Part), y ∈ M → sumListInt F M = F y + sumListInt F (M.erase y) := by
                    intro M y hy
                    induction M with
                    | nil => cases hy
                    | cons z zs ihz =>
                      simp only [sumListInt]
                      by_cases hzy : z = y
                      · subst hzy; simp [List.erase]
                      · have hne : (z == y) = false := beq_eq_false_iff_ne.mpr hzy
                        simp only [List.erase, hne, sumListInt]
                        rw [ihz ((List.mem_cons.mp hy).resolve_left (Ne.symm hzy))]; omega
                  rw [herase B a haB]
                  congr 1
                  apply iha (B.erase a) hndA.2 (hndB.erase a)
                  intro x hFx
                  have h := hiff' x hFx
                  rw [List.Nodup.mem_erase_iff hndB]
                  by_cases hxa : x = a
                  · subst hxa; constructor
                    · intro hmem; exact absurd hmem hndA.1
                    · rintro ⟨hne, _⟩; exact absurd rfl hne
                  · simp only [List.mem_cons, hxa, false_or] at h
                    exact ⟨fun hm => ⟨hxa, h.mp hm⟩, fun ⟨_, hm⟩ => h.mpr hm⟩
            exact haux L1 L2 hnd1 hnd2 hiff
          apply hdom_eq _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
          intro ν hne
          have hc : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1) := by
            by_cases h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
            · exact h
            · exfalso; rw [if_neg h] at hne; exact hne rfl
          rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
          have h1 : Part.le ν lam0 := fun i => (hc.2.1 i).1
          have hνN : ∀ i, N ≤ i → ν.val i = 0 := fun i hi => by
            have := h1 i; have := hlam0N i hi; omega
          have h2 : Part.le ν (Part.addKToAll N (r - j) μ) := by
            apply Part.le_addKToAll hνN
            intro i hi
            have hdiff_le : ν.val i - μ.val i ≤ ν.size - μ.size := by
              rw [ν.size_eq_sumRange N hνN, μ.size_eq_sumRange N hμN]
              have hadd : sumRange μ.val N + sumRange (fun q => ν.val q - μ.val q) N = sumRange ν.val N := by
                rw [← sumRange_add]
                apply sumRange_congr; intro q _; have := (hc.1 q).1; omega
              have hsingle : ∀ m, i < m → ν.val i - μ.val i ≤ sumRange (fun q => ν.val q - μ.val q) m := by
                intro m hm
                induction m with
                | zero => omega
                | succ n ihn =>
                  rw [sumRange_succ]
                  by_cases hin : i < n
                  · have := ihn hin; omega
                  · have : i = n := by omega
                    subst this; omega
              have := hsingle N hi
              omega
            omega
          exact ⟨fun _ => h1, fun _ => h2⟩
        rw [sumInt_congr hterm] at hcancel
        -- Swap `sumInt j` inside `sumListInt ν`:
        have hswap_sum : ∀ (m : Nat) (F : Nat → Part → Int) (L : List Part),
            sumInt (fun j => sumListInt (fun ν => F j ν) L) m =
            sumListInt (fun ν => sumInt (fun j => F j ν) m) L := by
          intro m F L
          induction m with
          | zero => simp [sumInt, sumListInt_zero]
          | succ s ihs =>
            rw [sumInt_succ, ihs, ← sumListInt_add]
            rfl
        rw [hswap_sum] at hcancel
        -- Now split on whether `Part.le μ lam0 ∧ lam0.size = μ.size + (r + 1)`!
        by_cases hsz0 : Part.le μ lam0 ∧ lam0.size = μ.size + (r + 1)
        · -- Compare with `pieri_alternating_cancel`:
          have htot := pieri_alternating_cancel N lam0 μ hlam0N hsz0.1 (by omega)
          -- For every `ν ∈ subParts lam0`, split `ν = lam0` (`j = 0`) vs `ν ≠ lam0` (`1 ≤ lam0.size - ν.size ≤ r + 1`)!
          have hcollapse : ∀ ν ∈ Part.subParts lam0,
              sumInt (fun j =>
                if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
                then signPow (j + 1) else 0) (r + 1) +
              (if ν = lam0 ∧ Part.IsHorizStrip lam0 μ then 1 else 0) =
              (if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν then signPow (lam0.size - ν.size) else 0) := by
            intro ν _
            by_cases hvalid : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν
            · rw [if_pos hvalid]
              have hνle : Part.le ν lam0 := fun i => (hvalid.2 i).1
              have hμν : Part.le μ ν := fun i => (hvalid.1 i).1
              have hsz_le1 : μ.size ≤ ν.size := Part.size_le_of_le hμν
              have hsz_le2 : ν.size ≤ lam0.size := Part.size_le_of_le hνle
              by_cases heq : ν = lam0
              · subst heq
                rw [if_pos ⟨rfl, hvalid.1⟩]
                have hz : sumInt (fun j =>
                    if Part.IsHorizStrip lam0 μ ∧ Part.IsVertStrip lam0 lam0 ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = lam0.size + (j + 1)
                    then signPow (j + 1) else 0) (r + 1) = sumInt (fun _ => 0) (r + 1) := by
                  apply sumInt_congr; intro j _
                  have hnot : ¬ (Part.IsHorizStrip lam0 μ ∧ Part.IsVertStrip lam0 lam0 ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = lam0.size + (j + 1)) := by
                    rintro ⟨_, _, _, h⟩; omega
                  rw [if_neg hnot]
                rw [hz, sumInt_zero_fn, Nat.sub_self]; rfl
              · rw [if_neg (fun hc => heq hc.1), Int.add_zero]
                have hlt : ν.size < lam0.size := by
                  by_cases h : ν.size = lam0.size
                  · exact absurd (Part.eq_of_le_of_size_eq hνle h) heq
                  · omega
                let j0 := lam0.size - ν.size - 1
                have hj0_lt : j0 < r + 1 := by omega
                rw [sumInt_single _ (r + 1) j0 hj0_lt]
                · rw [if_pos ⟨hvalid.1, hvalid.2, hsz0.2, by omega⟩]
                  have : j0 + 1 = lam0.size - ν.size := by omega
                  rw [this]
                · intro j _ hne
                  have hnot : ¬ (Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)) := by
                    rintro ⟨_, _, _, h⟩; omega
                  rw [if_neg hnot]
            · rw [if_neg hvalid]
              have hnot1 : ¬ (ν = lam0 ∧ Part.IsHorizStrip lam0 μ) := by
                rintro ⟨rfl, hhs⟩
                exact hvalid ⟨hhs, fun i => ⟨Nat.le_refl _, by omega⟩⟩
              rw [if_neg hnot1, Int.add_zero]
              have hz : sumInt (fun j =>
                  if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
                  then signPow (j + 1) else 0) (r + 1) = sumInt (fun _ => 0) (r + 1) := by
                apply sumInt_congr; intro j _
                have hnot : ¬ (Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)) :=
                  fun hc => hvalid ⟨hc.1, hc.2.1⟩
                rw [if_neg hnot]
              rw [hz, sumInt_zero_fn]
          have hsum_add : sumListInt (fun ν => sumInt (fun j =>
                if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
                then signPow (j + 1) else 0) (r + 1)) (Part.subParts lam0) +
              sumListInt (fun ν => if ν = lam0 ∧ Part.IsHorizStrip lam0 μ then 1 else 0) (Part.subParts lam0) = 0 := by
            rw [← sumListInt_add, sumListInt_congr hcollapse, htot]
          have hdiag : sumListInt (fun ν => if ν = lam0 ∧ Part.IsHorizStrip lam0 μ then 1 else 0) (Part.subParts lam0) =
              if Part.IsHorizStrip lam0 μ ∧ lam0.size = μ.size + (r + 1) then 1 else 0 := by
            have hmem : lam0 ∈ Part.subParts lam0 := (Part.mem_subParts_iff lam0 lam0).mpr (Part.le_refl lam0)
            rw [sumListInt_eq_single (Part.nodup_subParts lam0) lam0 hmem (fun ν _ hne => if_neg (fun hc => hne hc.1))]
            by_cases hhs : Part.IsHorizStrip lam0 μ
            · rw [if_pos ⟨rfl, hhs⟩, if_pos ⟨hhs, hsz0.2⟩]
            · rw [if_neg (fun hc => hhs hc.2), if_neg (fun hc => hhs hc.1)]
          rw [hdiag] at hsum_add
          omega
        · -- If `¬ (μ ⊆ lam0 ∧ lam0.size = μ.size + (r + 1))`, every term in `hcancel` (for `j ≥ 1`) is 0 AND RHS is 0!
          have hnot_rhs : ¬ (Part.IsHorizStrip lam0 μ ∧ lam0.size = μ.size + (r + 1)) :=
            fun hc => hsz0 ⟨fun i => (hc.1 i).1, hc.2⟩
          rw [if_neg hnot_rhs]
          have hz : sumListInt (fun ν => sumInt (fun j =>
              if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
              then signPow (j + 1) else 0) (r + 1)) (Part.subParts lam0) =
            sumListInt (fun _ => 0) (Part.subParts lam0) := by
            apply sumListInt_congr; intro ν _
            have hz_in : sumInt (fun j =>
                if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)
                then signPow (j + 1) else 0) (r + 1) = sumInt (fun _ => 0) (r + 1) := by
              apply sumInt_congr; intro j _
              have hnot : ¬ (Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam0 ν ∧ lam0.size = μ.size + (r + 1) ∧ lam0.size = ν.size + (j + 1)) :=
                fun hc => hsz0 ⟨Part.le_trans (fun i => (hc.1 i).1) (fun i => (hc.2.1 i).1), hc.2.2.1⟩
              rw [if_neg hnot]
            rw [hz_in, sumInt_zero_fn]
          rw [hz, sumListInt_zero] at hcancel
          omega
  exact hstrong k k (Nat.le_refl k) α

/-! ## Section 6: Iterated Pieri, Schur Polynomials, LR Coefficients, Conjugation, and Universal Skew Dominance -/

theorem Part.size_empty : Part.empty.size = 0 := by
  rw [Part.empty.size_eq_sumRange 0 (fun _ _ => rfl)]; rfl

theorem Part.conj_empty : Part.conj Part.empty = Part.empty := by
  apply Part.ext; intro c
  unfold Part.conj Part.empty countRange; dsimp only
  have hz : ∀ n, sumRange (fun _ => if decide (c < 0) then 1 else 0) n = 0 := by
    intro n; induction n with | zero => rfl | succ k ih => rw [sumRange_succ, ih]; rfl
  exact hz Part.empty.lenBound

/-- Rectangular bounding partition `rectPart N M`: `M` in rows `0 .. N - 1`, `0` for `≥ N`. -/
def Part.rectPart (N M : Nat) : Part where
  val r := if r < N then M else 0
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < N
    · rw [if_pos h1, if_pos (by omega)]; exact Nat.le_refl M
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨N, fun r hr => by dsimp only; rw [if_neg (by omega)]⟩

theorem Part.val_le_size (lam : Part) (r : Nat) : lam.val r ≤ lam.size := by
  by_cases hr : r < lam.lenBound
  · rw [lam.size_eq_sumRange lam.lenBound (fun i hi => lam.val_eq_zero_of_lenBound hi)]
    have haux : ∀ m, r < m → lam.val r ≤ sumRange lam.val m := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        rw [sumRange_succ]
        by_cases hrk : r < k
        · have := ih hrk; omega
        · have : r = k := by omega
          subst this; omega
    exact haux lam.lenBound hr
  · rw [lam.val_eq_zero_of_lenBound (by omega)]; exact Nat.zero_le _

theorem Part.le_rectPart {N M : Nat} {lam : Part}
    (hN : ∀ r, N ≤ r → lam.val r = 0) (hsz : lam.size ≤ M) :
    Part.le lam (Part.rectPart N M) := by
  intro r; unfold Part.rectPart; dsimp only
  by_cases hr : r < N
  · rw [if_pos hr]; exact Nat.le_trans (lam.val_le_size r) hsz
  · rw [if_neg hr, hN r (by omega)]; exact Nat.le_refl 0

theorem Part.val_eq_zero_of_mem_subParts_rectPart {N M : Nat} {lam : Part}
    (hmem : lam ∈ Part.subParts (Part.rectPart N M)) : ∀ r, N ≤ r → lam.val r = 0 := by
  intro r hr
  have hle := (Part.mem_subParts_iff _ _).mp hmem r
  unfold Part.rectPart at hle; dsimp only at hle; rw [if_neg (by omega)] at hle; omega

/-- Helper: two `Nodup` lists with the same nonzero support of `F` have the same `sumListInt F`. -/
theorem sumListInt_eq_of_support {α : Type} (L1 L2 : List α) (F : α → Int)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (hiff : ∀ x, F x ≠ 0 → (x ∈ L1 ↔ x ∈ L2)) :
    sumListInt F L1 = sumListInt F L2 := by
  classical
  have haux : ∀ (A B : List α), A.Nodup → B.Nodup →
      (∀ x, F x ≠ 0 → (x ∈ A ↔ x ∈ B)) → sumListInt F A = sumListInt F B := by
    intro A
    induction A with
    | nil =>
      intro B _ _ hiff'
      simp only [sumListInt]
      have hz : sumListInt F B = sumListInt (fun _ => 0) B := by
        apply sumListInt_congr; intro x hx
        by_cases h0 : F x = 0
        · exact h0
        · exfalso; have := (hiff' x h0).mpr hx; cases this
      rw [hz, sumListInt_zero]
    | cons a as iha =>
      intro B hndA hndB hiff'
      rw [List.nodup_cons] at hndA
      simp only [sumListInt]
      by_cases ha0 : F a = 0
      · rw [ha0, Int.zero_add]
        apply iha B hndA.2 hndB
        intro x hFx
        have h := hiff' x hFx
        have hxa : x ≠ a := fun heq => hFx (heq ▸ ha0)
        simp only [List.mem_cons, hxa, false_or] at h
        exact h
      · have haB : a ∈ B := (hiff' a ha0).mp (List.mem_cons_self _ _)
        have herase : ∀ (M : List α) (y : α), y ∈ M → sumListInt F M = F y + sumListInt F (M.erase y) := by
          intro M y hy
          induction M with
          | nil => cases hy
          | cons z zs ihz =>
            simp only [sumListInt]
            by_cases hzy : z = y
            · subst hzy; simp [List.erase]
            · have hne : (z == y) = false := beq_eq_false_iff_ne.mpr hzy
              simp only [List.erase, hne, sumListInt]
              rw [ihz ((List.mem_cons.mp hy).resolve_left (Ne.symm hzy))]; omega
        rw [herase B a haB]
        congr 1
        apply iha (B.erase a) hndA.2 (hndB.erase a)
        intro x hFx
        have h := hiff' x hFx
        rw [List.Nodup.mem_erase_iff hndB]
        by_cases hxa : x = a
        · subst hxa; constructor
          · intro hmem; exact absurd hmem hndA.1
          · rintro ⟨hne, _⟩; exact absurd rfl hne
        · simp only [List.mem_cons, hxa, false_or] at h
          exact ⟨fun hm => ⟨hxa, h.mp hm⟩, fun ⟨_, hm⟩ => h.mpr hm⟩
  exact haux L1 L2 hnd1 hnd2 hiff

theorem sumListInt_mul_right {α : Type} (f : α → Int) (c : Int) (L : List α) :
    sumListInt (fun x => f x * c) L = sumListInt f L * c := by
  induction L with
  | nil => simp [sumListInt]
  | cons _ _ ih => simp only [sumListInt, ih, Int.add_mul]

/-- Product of complete homogeneous symmetric polynomials `h_{a_1} · ... · h_{a_k}`. -/
def polyProdHomog (N : Nat) : List Nat → Poly
  | [] => homogPoly N 0
  | a :: rest => polyMul N (homogPoly N a) (polyProdHomog N rest)

/-- Product of elementary symmetric polynomials `e_{a_1} · ... · e_{a_k}`. -/
def polyProdElem (N : Nat) : List Nat → Poly
  | [] => elemPoly N 0
  | a :: rest => polyMul N (elemPoly N a) (polyProdElem N rest)

theorem isSym_polyMul {N : Nat} {f g : Poly} (hf : IsSym N f) (hg : IsSym N g) :
    IsSym N (polyMul N f g) := by
  intro p hp α
  unfold polyMul
  rw [sumBox_swapAdj hp]
  apply sumBox_congr; intro β _ _
  rw [hf p hp β]
  have hpN : p < N := Nat.lt_of_succ_lt hp
  have hsub : (fun i => if i < N then swapAdj p α i - swapAdj p β i else 0) =
      swapAdj p (fun i => if i < N then α i - β i else 0) := by
    funext i
    by_cases h1 : i = p
    · subst h1; simp [swapAdj, hpN, hp]
    · by_cases h2 : i = p + 1
      · subst h2; simp [swapAdj, h1, hpN, hp]
      · simp [swapAdj, h1, h2]
  rw [hsub, hg p hp]

theorem isSym_polyProdHomog (N : Nat) (α : List Nat) : IsSym N (polyProdHomog N α) := by
  induction α with
  | nil => exact isSym_homogPoly N 0
  | cons a rest ih => exact isSym_polyMul (isSym_homogPoly N a) ih

theorem isSym_polyProdElem (N : Nat) (α : List Nat) : IsSym N (polyProdElem N α) := by
  induction α with
  | nil => exact isSym_elemPoly N 0
  | cons a rest ih => exact isSym_polyMul (isSym_elemPoly N a) ih

/-- Degree homogeneity helper: if `f` is supported on degree `d1` and `g` on degree `d2`,
    then `polyMul N f g` is supported on degree `d1 + d2`! -/
theorem polyMul_deg {N d1 d2 : Nat} {f g : Poly}
    (hf : ∀ α, sumRange α N ≠ d1 → f α = 0)
    (hg : ∀ α, sumRange α N ≠ d2 → g α = 0) :
    ∀ α, sumRange α N ≠ d1 + d2 → polyMul N f g α = 0 := by
  intro α hdeg
  unfold polyMul
  have hz : sumBox N α (fun β => f β * g (fun i => if i < N then α i - β i else 0)) =
      sumBox N α (fun _ => 0) := by
    apply sumBox_congr; intro β hβα _
    by_cases h1 : sumRange β N = d1
    · have hadd : sumRange β N + sumRange (fun i => if i < N then α i - β i else 0) N = sumRange α N := by
        rw [← sumRange_add]
        apply sumRange_congr; intro i hi; rw [if_pos hi]; exact Nat.add_sub_of_le (hβα i hi)
      have h2 : sumRange (fun i => if i < N then α i - β i else 0) N ≠ d2 := by
        intro heq; apply hdeg; omega
      rw [hg _ h2, Int.mul_zero]
    · rw [hf β h1, Int.zero_mul]
  rw [hz, sumBox_zero]

theorem polyProdHomog_deg (N : Nat) (α : List Nat) :
    ∀ β, sumRange β N ≠ Part.listSum α → polyProdHomog N α β = 0 := by
  induction α with
  | nil =>
    intro β hne; unfold polyProdHomog homogPoly
    simp only [Part.listSum] at hne
    rw [decide_eq_false hne]; rfl
  | cons a rest ih =>
    exact polyMul_deg (d1 := a) (d2 := Part.listSum rest)
      (fun β hne => by unfold homogPoly; rw [decide_eq_false hne]; rfl) ih

theorem sumRange_lamPlusDelta (N : Nat) (lam : Part) (hlamN : ∀ r, N ≤ r → lam.val r = 0) :
    sumRange (Part.lamPlusDelta N lam) N = lam.size + sumRange (fun i => N - 1 - i) N := by
  rw [lam.size_eq_sumRange N hlamN, ← sumRange_add]
  apply sumRange_congr; intro i hi
  unfold Part.lamPlusDelta; rw [if_pos hi]

/-- Helper: `sameMult M u v → sumRange u M = sumRange v M`. -/
theorem sumRange_eq_of_sameMult (M : Nat) (u v : Nat → Nat) (h : sameMult M u v) :
    sumRange u M = sumRange v M := by
  have hswap_nat : ∀ (m n : Nat) (F : Nat → Nat → Nat),
      sumRange (fun i => sumRange (fun j => F i j) n) m =
      sumRange (fun j => sumRange (fun i => F i j) m) n := by
    intro m n F
    induction m with
    | zero =>
      simp only [sumRange_zero]
      induction n with
      | zero => rfl
      | succ k ihk => rw [sumRange_succ, ← ihk]
    | succ k ihk =>
      rw [sumRange_succ, ihk]
      have : sumRange (fun j => sumRange (fun i => F i j) (k + 1)) n =
          sumRange (fun j => sumRange (fun i => F i j) k + F k j) n := rfl
      rw [this, sumRange_add]
  have hmul_mult : ∀ (m : Nat) (w : Nat → Nat) (x : Nat),
      x * multN m w x = sumRange (fun i => if w i = x then x else 0) m := by
    intro m w x
    unfold multN
    induction m with
    | zero => simp [sumRange]
    | succ k ihk =>
      rw [sumRange_succ, sumRange_succ, Nat.mul_add, ihk]
      by_cases hwx : w k = x
      · rw [if_pos hwx, if_pos hwx, Nat.mul_one]
      · rw [if_neg hwx, if_neg hwx, Nat.mul_zero]
  have hsingle_val : ∀ (b a : Nat), a < b → sumRange (fun x => if a = x then x else 0) b = a := by
    intro b a hab
    induction b with
    | zero => omega
    | succ r ihr =>
      rw [sumRange_succ]
      by_cases hlt : a < r
      · rw [if_neg (by omega), Nat.add_zero]; exact ihr hlt
      · have heq : a = r := by omega
        subst heq
        rw [if_pos rfl]
        have hz : ∀ n, n ≤ a → sumRange (fun x => if a = x then x else 0) n = 0 := by
          intro n hn
          induction n with
          | zero => rfl
          | succ s ihs => rw [sumRange_succ, if_neg (by omega), ihs (by omega)]
        rw [hz a (Nat.le_refl a), Nat.zero_add]
  have hle_sum : ∀ (w : Nat → Nat) (i m : Nat), i < m → w i ≤ sumRange w m := by
    intro w i m hm
    induction m with
    | zero => omega
    | succ k ihk =>
      rw [sumRange_succ]
      by_cases h1 : i < k
      · have := ihk h1; omega
      · have : i = k := by omega
        subst this; omega
  let B := sumRange u M + sumRange v M + 1
  have hrep : ∀ (w : Nat → Nat), (∀ i < M, w i < B) →
      sumRange w M = sumRange (fun x => x * multN M w x) B := by
    intro w hw
    have h1 : sumRange (fun x => x * multN M w x) B =
        sumRange (fun x => sumRange (fun i => if w i = x then x else 0) M) B :=
      sumRange_congr (fun x _ => hmul_mult M w x)
    rw [h1, hswap_nat]
    exact (sumRange_congr (fun i hi => hsingle_val B (w i) (hw i hi))).symm
  rw [hrep u (fun i hi => by have := hle_sum u i M hi; unfold B; omega),
      hrep v (fun i hi => by have := hle_sum v i M hi; unfold B; omega)]
  apply sumRange_congr; intro x _; rw [h x]

theorem alt_lamPlusDelta_deg (N : Nat) (lam : Part) (hlamN : ∀ r, N ≤ r → lam.val r = 0)
    (α : Nat → Nat) (hne : sumRange α N ≠ lam.size + sumRange (fun i => N - 1 - i) N) :
    alt N (Part.lamPlusDelta N lam) α = 0 := by
  unfold alt
  have hnsm : ¬ sameMult N α (Part.lamPlusDelta N lam) := by
    intro hsm
    apply hne
    rw [← sumRange_lamPlusDelta N lam hlamN]
    exact sumRange_eq_of_sameMult N α (Part.lamPlusDelta N lam) hsm
  rw [if_neg hnsm]

open Classical in
/-- **THEOREM (Iterated Pieri Rule):**
    `h_α · alt_N(μ + δ) = ∑_{λ} K_skew λ μ α · alt_N(λ + δ)`! -/
theorem iterated_pieri (N : Nat) (α : List Nat) (μ : Part) (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (γ : Nat → Nat) :
    polyMul N (polyProdHomog N α) (alt N (Part.lamPlusDelta N μ)) γ =
    sumListInt (fun lam => (Part.K_skew lam μ α : Int) * alt N (Part.lamPlusDelta N lam) γ)
      (Part.subParts (Part.rectPart N (μ.size + Part.listSum α))) := by
  induction α generalizing γ with
  | nil =>
    classical
    simp only [polyProdHomog, Part.listSum, Nat.add_zero]
    rw [polyMul_homogZero, alt_restrict]
    have hmem : μ ∈ Part.subParts (Part.rectPart N μ.size) :=
      (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hμN (Nat.le_refl _))
    rw [sumListInt_eq_single (Part.nodup_subParts _) μ hmem]
    · rw [Part.K_skew_nil, if_pos rfl]; simp
    · intro lam _ hne
      rw [Part.K_skew_nil, if_neg hne]; simp
  | cons a rest ih =>
    simp only [polyProdHomog, Part.listSum]
    rw [polyMul_assoc]
    have hih_fn : polyMul N (polyProdHomog N rest) (alt N (Part.lamPlusDelta N μ)) =
        fun β => sumListInt (fun ν => (Part.K_skew ν μ rest : Int) * alt N (Part.lamPlusDelta N ν) β)
          (Part.subParts (Part.rectPart N (μ.size + Part.listSum rest))) :=
      funext ih
    rw [hih_fn, polyMul_sumListInt_right]
    -- Apply `pieri` to each `ν`:
    have hstep : ∀ ν ∈ Part.subParts (Part.rectPart N (μ.size + Part.listSum rest)),
        polyMul N (homogPoly N a) (fun β => (Part.K_skew ν μ rest : Int) * alt N (Part.lamPlusDelta N ν) β) γ =
        sumListInt (fun lam =>
          (if Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a then (Part.K_skew ν μ rest : Int) else 0) *
          alt N (Part.lamPlusDelta N lam) γ)
          (Part.subParts (Part.rectPart N (μ.size + (a + Part.listSum rest)))) := by
      classical
      intro ν hν
      have hνN := Part.val_eq_zero_of_mem_subParts_rectPart hν
      have hsm := polyMul_smul_left N (Part.K_skew ν μ rest : Int) (alt N (Part.lamPlusDelta N ν)) (homogPoly N a) γ
      unfold polySmul at hsm
      rw [polyMul_comm, hsm, polyMul_comm]
      rw [pieri N a ν hνN γ, ← sumListInt_mul_left]
      have hcongr : sumListInt (fun lam => (Part.K_skew ν μ rest : Int) *
          (if Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a then alt N (Part.lamPlusDelta N lam) γ else 0))
          (Part.subParts (Part.addKToAll N a ν)) =
        sumListInt (fun lam =>
          (if Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a then (Part.K_skew ν μ rest : Int) else 0) *
          alt N (Part.lamPlusDelta N lam) γ)
          (Part.subParts (Part.addKToAll N a ν)) := by
        apply sumListInt_congr; intro lam _
        by_cases hc : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]; simp
      rw [hcongr]
      apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
      intro lam hne
      have hpos_ν : 0 < Part.K_skew ν μ rest := by
        by_cases h0 : Part.K_skew ν μ rest = 0
        · exfalso; apply hne
          by_cases hc : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a
          · rw [if_pos hc, h0]; simp
          · rw [if_neg hc]; simp
        · omega
      have hνsz := (Part.K_skew_size_eq hpos_ν).2
      have hc : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a := by
        by_cases h : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a
        · exact h
        · exfalso; rw [if_neg h] at hne; simp at hne
      rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
      constructor
      · intro hle_add
        have hlamN : ∀ r, N ≤ r → lam.val r = 0 := fun r hr => by
          have := hle_add r; unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        exact Part.le_rectPart hlamN (by omega)
      · intro hle_rect
        have hlamN : ∀ r, N ≤ r → lam.val r = 0 := fun r hr => by
          have := hle_rect r; unfold Part.rectPart at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        apply Part.le_addKToAll hlamN
        intro r hr
        have hdiff_le : lam.val r - ν.val r ≤ lam.size - ν.size := by
          rw [lam.size_eq_sumRange N hlamN, ν.size_eq_sumRange N hνN]
          have hadd : sumRange ν.val N + sumRange (fun j => lam.val j - ν.val j) N = sumRange lam.val N := by
            rw [← sumRange_add]; apply sumRange_congr; intro j _; have := (hc.1 j).1; omega
          have hsingle : ∀ m, r < m → lam.val r - ν.val r ≤ sumRange (fun j => lam.val j - ν.val j) m := by
            intro m hm
            induction m with
            | zero => omega
            | succ k ihk =>
              rw [sumRange_succ]
              by_cases h1 : r < k
              · have := ihk h1; omega
              · have : r = k := by omega
                subst this; omega
          have := hsingle N hr; omega
        omega
    rw [sumListInt_congr hstep, sumListInt_swap]
    apply sumListInt_congr; intro lam hlam
    rw [sumListInt_mul_right]
    congr 1
    -- Show `sumListInt ... (subParts (rectPart N (μ.size + listSum rest))) = (K_skew lam μ (a :: rest) : Int)`!
    have hK_int : ∀ (L : List Part) (f : Part → Nat),
        (Part.sumList f L : Int) = sumListInt (fun x => (f x : Int)) L := by
      intro L f
      induction L with
      | nil => rfl
      | cons x xs ihx => simp only [Part.sumList, sumListInt, Int.natCast_add, ihx]
    rw [Part.K_skew_cons, hK_int]
    have hcongr2 : sumListInt (fun ν =>
        ((if Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a then Part.K_skew ν μ rest else 0 : Nat) : Int))
        (Part.subParts lam) =
      sumListInt (fun ν =>
        if Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a then (Part.K_skew ν μ rest : Int) else 0)
        (Part.subParts lam) := by
      classical
      apply sumListInt_congr; intro ν _
      by_cases hc : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]; rfl
    rw [hcongr2]
    apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
    intro ν hne
    have hc : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a ∧ 0 < Part.K_skew ν μ rest := by
      classical
      by_cases h : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + a
      · rw [if_pos h] at hne
        exact ⟨h.1, h.2, by omega⟩
      · exfalso; rw [if_neg h] at hne; exact hne rfl
    rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
    have hlamN := Part.val_eq_zero_of_mem_subParts_rectPart hlam
    have h1 : Part.le ν lam := fun r => (hc.1 r).1
    have hνN : ∀ r, N ≤ r → ν.val r = 0 := fun r hr => by have := h1 r; have := hlamN r hr; omega
    have h2 : Part.le ν (Part.rectPart N (μ.size + Part.listSum rest)) :=
      Part.le_rectPart hνN (by have := (Part.K_skew_size_eq hc.2.2).2; omega)
    exact ⟨fun _ => h1, fun _ => h2⟩

theorem iterated_pieri_eval (N : Nat) (α : List Nat) (lam μ : Part)
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0) :
    polyMul N (polyProdHomog N α) (alt N (Part.lamPlusDelta N μ)) (Part.lamPlusDelta N lam) =
    (Part.K_skew lam μ α : Int) := by
  rw [iterated_pieri N α μ hμN (Part.lamPlusDelta N lam)]
  have hsd := strictDec_lamPlusDelta N lam
  have hof : Part.ofStrictDec N (Part.lamPlusDelta N lam) hsd = lam := by
    apply Part.ext; intro r
    by_cases hr : r < N
    · unfold Part.ofStrictDec Part.lamPlusDelta; dsimp only; rw [if_pos hr, if_pos hr]; omega
    · rw [Part.ofStrictDec_ge N _ hsd r (by omega), hlamN r (by omega)]
  by_cases hmem : lam ∈ Part.subParts (Part.rectPart N (μ.size + Part.listSum α))
  · rw [sumListInt_eq_single (Part.nodup_subParts _) lam hmem]
    · rw [alt_lamPlusDelta_strictDec N lam hlamN _ hsd, hof, if_pos rfl, Int.mul_one]
    · intro ν hν hne
      have hνN := Part.val_eq_zero_of_mem_subParts_rectPart hν
      rw [alt_lamPlusDelta_strictDec N ν hνN _ hsd, hof, if_neg (Ne.symm hne), Int.mul_zero]
  · have hK0 : Part.K_skew lam μ α = 0 := by
      by_cases hpos : 0 < Part.K_skew lam μ α
      · exfalso; apply hmem
        rw [Part.mem_subParts_iff]
        exact Part.le_rectPart hlamN (by have := (Part.K_skew_size_eq hpos).2; omega)
      · omega
    rw [hK0]
    have hz : sumListInt (fun ν => (Part.K_skew ν μ α : Int) * alt N (Part.lamPlusDelta N ν) (Part.lamPlusDelta N lam))
        (Part.subParts (Part.rectPart N (μ.size + Part.listSum α))) =
      sumListInt (fun _ => 0) (Part.subParts (Part.rectPart N (μ.size + Part.listSum α))) := by
      apply sumListInt_congr; intro ν hν
      have hνN := Part.val_eq_zero_of_mem_subParts_rectPart hν
      have hne : lam ≠ ν := fun h => hmem (h ▸ hν)
      rw [alt_lamPlusDelta_strictDec N ν hνN _ hsd, hof, if_neg hne, Int.mul_zero]
    rw [hz, sumListInt_zero]; rfl

open Classical in
/-- **THEOREM (Iterated Dual Pieri Rule):**
    `e_α · alt_N(μ + δ) = ∑_{λ} K_skew λ' μ' α · alt_N(λ + δ)`! -/
theorem iterated_dual_pieri (N : Nat) (α : List Nat) (μ : Part) (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (γ : Nat → Nat) :
    polyMul N (polyProdElem N α) (alt N (Part.lamPlusDelta N μ)) γ =
    sumListInt (fun lam => (Part.K_skew (Part.conj lam) (Part.conj μ) α : Int) * alt N (Part.lamPlusDelta N lam) γ)
      (Part.subParts (Part.rectPart N (μ.size + Part.listSum α))) := by
  induction α generalizing γ with
  | nil =>
    classical
    simp only [polyProdElem, Part.listSum, Nat.add_zero]
    rw [polyMul_elemZero, alt_restrict]
    have hmem : μ ∈ Part.subParts (Part.rectPart N μ.size) :=
      (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hμN (Nat.le_refl _))
    rw [sumListInt_eq_single (Part.nodup_subParts _) μ hmem]
    · rw [Part.K_skew_nil, if_pos rfl]; simp
    · intro lam _ hne
      have hne' : Part.conj lam ≠ Part.conj μ := fun h => hne (by rw [← Part.conj_conj lam, ← Part.conj_conj μ, h])
      rw [Part.K_skew_nil, if_neg hne']; simp
  | cons a rest ih =>
    simp only [polyProdElem, Part.listSum]
    rw [polyMul_assoc]
    have hih_fn : polyMul N (polyProdElem N rest) (alt N (Part.lamPlusDelta N μ)) =
        fun β => sumListInt (fun ν => (Part.K_skew (Part.conj ν) (Part.conj μ) rest : Int) * alt N (Part.lamPlusDelta N ν) β)
          (Part.subParts (Part.rectPart N (μ.size + Part.listSum rest))) :=
      funext ih
    rw [hih_fn, polyMul_sumListInt_right]
    have hstep : ∀ ν ∈ Part.subParts (Part.rectPart N (μ.size + Part.listSum rest)),
        polyMul N (elemPoly N a) (fun β => (Part.K_skew (Part.conj ν) (Part.conj μ) rest : Int) * alt N (Part.lamPlusDelta N ν) β) γ =
        sumListInt (fun lam =>
          (if Part.IsVertStrip lam ν ∧ lam.size = ν.size + a then (Part.K_skew (Part.conj ν) (Part.conj μ) rest : Int) else 0) *
          alt N (Part.lamPlusDelta N lam) γ)
          (Part.subParts (Part.rectPart N (μ.size + (a + Part.listSum rest)))) := by
      classical
      intro ν hν
      have hνN := Part.val_eq_zero_of_mem_subParts_rectPart hν
      have hsm := polyMul_smul_left N (Part.K_skew (Part.conj ν) (Part.conj μ) rest : Int) (alt N (Part.lamPlusDelta N ν)) (elemPoly N a) γ
      unfold polySmul at hsm
      rw [polyMul_comm, hsm, polyMul_comm]
      rw [dual_pieri N a ν hνN γ, ← sumListInt_mul_left]
      have hcongr : sumListInt (fun lam => (Part.K_skew (Part.conj ν) (Part.conj μ) rest : Int) *
          (if Part.IsVertStrip lam ν ∧ lam.size = ν.size + a then alt N (Part.lamPlusDelta N lam) γ else 0))
          (Part.subParts (Part.addKToAll N 1 ν)) =
        sumListInt (fun lam =>
          (if Part.IsVertStrip lam ν ∧ lam.size = ν.size + a then (Part.K_skew (Part.conj ν) (Part.conj μ) rest : Int) else 0) *
          alt N (Part.lamPlusDelta N lam) γ)
          (Part.subParts (Part.addKToAll N 1 ν)) := by
        apply sumListInt_congr; intro lam _
        by_cases hc : Part.IsVertStrip lam ν ∧ lam.size = ν.size + a
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]; simp
      rw [hcongr]
      apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
      intro lam hne
      have hpos_ν : 0 < Part.K_skew (Part.conj ν) (Part.conj μ) rest := by
        by_cases h0 : Part.K_skew (Part.conj ν) (Part.conj μ) rest = 0
        · exfalso; apply hne
          by_cases hc : Part.IsVertStrip lam ν ∧ lam.size = ν.size + a
          · rw [if_pos hc, h0]; simp
          · rw [if_neg hc]; simp
        · omega
      have hνsz : ν.size = μ.size + Part.listSum rest := by
        have h := (Part.K_skew_size_eq hpos_ν).2
        rw [Part.size_conj, Part.size_conj] at h; exact h
      have hc : Part.IsVertStrip lam ν ∧ lam.size = ν.size + a := by
        by_cases h : Part.IsVertStrip lam ν ∧ lam.size = ν.size + a
        · exact h
        · exfalso; rw [if_neg h] at hne; simp at hne
      rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
      constructor
      · intro hle_add
        have hlamN : ∀ r, N ≤ r → lam.val r = 0 := fun r hr => by
          have := hle_add r; unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        exact Part.le_rectPart hlamN (by omega)
      · intro hle_rect
        have hlamN : ∀ r, N ≤ r → lam.val r = 0 := fun r hr => by
          have := hle_rect r; unfold Part.rectPart at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        exact Part.le_addKToAll hlamN (fun r _ => (hc.1 r).2)
    rw [sumListInt_congr hstep, sumListInt_swap]
    apply sumListInt_congr; intro lam hlam
    rw [sumListInt_mul_right]
    congr 1
    have hK_int : ∀ (L : List Part) (f : Part → Nat),
        (Part.sumList f L : Int) = sumListInt (fun x => (f x : Int)) L := by
      intro L f
      induction L with
      | nil => rfl
      | cons x xs ihx => simp only [Part.sumList, sumListInt, Int.natCast_add, ihx]
    rw [Part.K_skew_cons, hK_int]
    -- Re-index `subParts (conj lam)` via `conj`: `subParts lam` mapped by `conj` has the exact same elements!
    have hmap_eq : ∀ (L : List Part) (F : Part → Int),
        sumListInt F (L.map Part.conj) = sumListInt (fun x => F (Part.conj x)) L := by
      intro L F
      induction L with
      | nil => rfl
      | cons x xs ihx => simp only [List.map_cons, sumListInt, ihx]
    have hnd_map : ((Part.subParts lam).map Part.conj).Nodup :=
      Part.nodup_map_of_inj (Part.nodup_subParts lam) (fun a _ b _ h => by
        rw [← Part.conj_conj a, ← Part.conj_conj b, h])
    have hconj_dom : sumListInt (fun ρ =>
        ((open Classical in if Part.IsHorizStrip (Part.conj lam) ρ ∧ (Part.conj lam).size = ρ.size + a
          then Part.K_skew ρ (Part.conj μ) rest else 0 : Nat) : Int))
        (Part.subParts (Part.conj lam)) =
      sumListInt (fun ρ =>
        ((open Classical in if Part.IsHorizStrip (Part.conj lam) ρ ∧ (Part.conj lam).size = ρ.size + a
          then Part.K_skew ρ (Part.conj μ) rest else 0 : Nat) : Int))
        ((Part.subParts lam).map Part.conj) := by
      apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) hnd_map
      intro ρ _
      rw [Part.mem_subParts_iff, List.mem_map]
      constructor
      · intro hle
        refine ⟨Part.conj ρ, (Part.mem_subParts_iff lam (Part.conj ρ)).mpr ?_, Part.conj_conj ρ⟩
        rw [Part.conj_le_iff, Part.conj_conj]; exact hle
      · rintro ⟨ν, hν, rfl⟩
        exact Part.conj_le_iff.mp ((Part.mem_subParts_iff lam ν).mp hν)
    rw [hconj_dom, hmap_eq]
    have hcongr2 : sumListInt (fun ν =>
        ((if Part.IsHorizStrip (Part.conj lam) (Part.conj ν) ∧ (Part.conj lam).size = (Part.conj ν).size + a
          then Part.K_skew (Part.conj ν) (Part.conj μ) rest else 0 : Nat) : Int))
        (Part.subParts lam) =
      sumListInt (fun ν =>
        if Part.IsVertStrip lam ν ∧ lam.size = ν.size + a
        then (Part.K_skew (Part.conj ν) (Part.conj μ) rest : Int) else 0)
        (Part.subParts lam) := by
      classical
      apply sumListInt_congr; intro ν _
      have hiff : (Part.IsHorizStrip (Part.conj lam) (Part.conj ν) ∧ (Part.conj lam).size = (Part.conj ν).size + a) ↔
                  (Part.IsVertStrip lam ν ∧ lam.size = ν.size + a) := by
        rw [Part.size_conj, Part.size_conj, Part.isVertStrip_iff_conj_isHorizStrip]
      by_cases hc : Part.IsVertStrip lam ν ∧ lam.size = ν.size + a
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; rfl
    rw [hcongr2]
    apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
    intro ν hne
    have hc : Part.IsVertStrip lam ν ∧ lam.size = ν.size + a ∧ 0 < Part.K_skew (Part.conj ν) (Part.conj μ) rest := by
      classical
      by_cases h : Part.IsVertStrip lam ν ∧ lam.size = ν.size + a
      · rw [if_pos h] at hne; exact ⟨h.1, h.2, by omega⟩
      · exfalso; rw [if_neg h] at hne; exact hne rfl
    rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
    have hlamN := Part.val_eq_zero_of_mem_subParts_rectPart hlam
    have h1 : Part.le ν lam := fun r => (hc.1 r).1
    have hνN : ∀ r, N ≤ r → ν.val r = 0 := fun r hr => by have := h1 r; have := hlamN r hr; omega
    have hνsz : ν.size = μ.size + Part.listSum rest := by
      have h := (Part.K_skew_size_eq hc.2.2).2; rw [Part.size_conj, Part.size_conj] at h; exact h
    exact ⟨fun _ => h1, fun _ => Part.le_rectPart hνN (by omega)⟩

theorem iterated_dual_pieri_eval (N : Nat) (α : List Nat) (lam μ : Part)
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0) :
    polyMul N (polyProdElem N α) (alt N (Part.lamPlusDelta N μ)) (Part.lamPlusDelta N lam) =
    (Part.K_skew (Part.conj lam) (Part.conj μ) α : Int) := by
  rw [iterated_dual_pieri N α μ hμN (Part.lamPlusDelta N lam)]
  have hsd := strictDec_lamPlusDelta N lam
  have hof : Part.ofStrictDec N (Part.lamPlusDelta N lam) hsd = lam := by
    apply Part.ext; intro r
    by_cases hr : r < N
    · unfold Part.ofStrictDec Part.lamPlusDelta; dsimp only; rw [if_pos hr, if_pos hr]; omega
    · rw [Part.ofStrictDec_ge N _ hsd r (by omega), hlamN r (by omega)]
  by_cases hmem : lam ∈ Part.subParts (Part.rectPart N (μ.size + Part.listSum α))
  · rw [sumListInt_eq_single (Part.nodup_subParts _) lam hmem]
    · rw [alt_lamPlusDelta_strictDec N lam hlamN _ hsd, hof, if_pos rfl, Int.mul_one]
    · intro ν hν hne
      have hνN := Part.val_eq_zero_of_mem_subParts_rectPart hν
      rw [alt_lamPlusDelta_strictDec N ν hνN _ hsd, hof, if_neg (Ne.symm hne), Int.mul_zero]
  · have hK0 : Part.K_skew (Part.conj lam) (Part.conj μ) α = 0 := by
      by_cases hpos : 0 < Part.K_skew (Part.conj lam) (Part.conj μ) α
      · exfalso; apply hmem
        rw [Part.mem_subParts_iff]
        have h := (Part.K_skew_size_eq hpos).2
        rw [Part.size_conj, Part.size_conj] at h
        exact Part.le_rectPart hlamN (by omega)
      · omega
    rw [hK0]
    have hz : sumListInt (fun ν => (Part.K_skew (Part.conj ν) (Part.conj μ) α : Int) * alt N (Part.lamPlusDelta N ν) (Part.lamPlusDelta N lam))
        (Part.subParts (Part.rectPart N (μ.size + Part.listSum α))) =
      sumListInt (fun _ => 0) (Part.subParts (Part.rectPart N (μ.size + Part.listSum α))) := by
      apply sumListInt_congr; intro ν hν
      have hνN := Part.val_eq_zero_of_mem_subParts_rectPart hν
      have hne : lam ≠ ν := fun h => hmem (h ▸ hν)
      rw [alt_lamPlusDelta_strictDec N ν hνN _ hsd, hof, if_neg hne, Int.mul_zero]
    rw [hz, sumListInt_zero]; rfl

/-- **THEOREM (Ordinary Kostka Dominance):**
    If `K_skew lam empty (partRevList ν N) > 0` and `∀ r ≥ N, ν.val r = 0`, then `dom ν lam` (`ν ⊴ lam`)! -/
theorem Part.K_skew_empty_dom {lam ν : Part} {N : Nat}
    (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (hpos : 0 < Part.K_skew lam Part.empty (Part.partRevList ν N)) :
    Part.dom ν lam := by
  have hpeel : ∀ (hlist lo : List Nat) (top : Part),
      0 < Part.K_skew top Part.empty (hlist ++ lo) →
      ∃ ρ, Part.le ρ top ∧ 0 < Part.K_skew ρ Part.empty lo := by
    intro hlist lo
    induction hlist with
    | nil => intro top ht; exact ⟨top, Part.le_refl top, ht⟩
    | cons a as ih =>
      intro top ht
      obtain ⟨mid, hhs, _, hmid⟩ := (Part.K_skew_cons_pos_iff top Part.empty a (as ++ lo)).mp ht
      obtain ⟨ρ, hρmid, hρpos⟩ := ih mid hmid
      exact ⟨ρ, Part.le_trans hρmid (fun r => (hhs r).1), hρpos⟩
  have hsplit : ∀ (M k : Nat), k ≤ M → ∃ hi, Part.partRevList ν M = hi ++ Part.partRevList ν k := by
    intro M
    induction M with
    | zero => intro k hk; rw [show k = 0 by omega]; exact ⟨[], rfl⟩
    | succ m ihm =>
      intro k hk
      by_cases hkm : k ≤ m
      · obtain ⟨hi, hhi⟩ := ihm k hkm
        exact ⟨ν.val m :: hi, by simp [Part.partRevList, hhi]⟩
      · rw [show k = m + 1 by omega]; exact ⟨[], rfl⟩
  intro k
  by_cases hkN : k ≤ N
  · obtain ⟨hi, hhi⟩ := hsplit N k hkN
    rw [hhi] at hpos
    obtain ⟨ρ, hρlam, hρpos⟩ := hpeel hi (Part.partRevList ν k) lam hpos
    have hρlen := Part.K_skew_empty_len_le hρpos
    rw [Part.partRevList_length] at hρlen
    have hρsz := (Part.K_skew_size_eq hρpos).2
    rw [Part.size_empty, Nat.zero_add, Part.listSum_partRevList] at hρsz
    have hρeq : ρ.partialSum k = ρ.size := by
      rw [ρ.size_eq_sumRange k hρlen]; rfl
    rw [← hρsz, ← hρeq]
    unfold Part.partialSum
    exact sumRange_le (fun i _ => hρlam i)
  · have hνsz : ν.partialSum k = ν.size := by
      rw [ν.size_eq_sumRange k (fun r hr => hνN r (by omega))]; rfl
    have hlamsz : lam.size = ν.size := by
      have h := (Part.K_skew_size_eq hpos).2
      rw [Part.size_empty, Nat.zero_add, Part.listSum_partRevList] at h
      have hνN' : ν.partialSum N = ν.size := by rw [ν.size_eq_sumRange N hνN]; rfl
      omega
    have hlamlen := Part.K_skew_empty_len_le hpos
    rw [Part.partRevList_length] at hlamlen
    have hlameq : lam.partialSum k = lam.size := by
      rw [lam.size_eq_sumRange k (fun r hr => hlamlen r (by omega))]; rfl
    omega

/-- Dominance weight `domWeight N lam = ∑_{k=0}^N lam.partialSum k` (strictly monotone on `dom`!). -/
def domWeight (N : Nat) (lam : Part) : Nat :=
  sumRange (fun k => lam.partialSum k) (N + 1)

theorem domWeight_le (N : Nat) (lam : Part) : domWeight N lam ≤ (N + 1) * lam.size := by
  unfold domWeight
  have haux : ∀ m, sumRange (fun k => lam.partialSum k) m ≤ m * lam.size := by
    intro m
    induction m with
    | zero => simp [sumRange]
    | succ r ihr =>
      rw [sumRange_succ]
      have hle : lam.partialSum r ≤ lam.size := by
        let M := max r lam.lenBound
        rw [lam.size_eq_sumRange M (fun i hi => lam.val_eq_zero_of_lenBound (by omega))]
        unfold Part.partialSum
        have hmono : ∀ a b, a ≤ b → sumRange lam.val a ≤ sumRange lam.val b := by
          intro a b hab
          induction b with
          | zero => rw [show a = 0 by omega]; exact Nat.le_refl 0
          | succ s ihs =>
            by_cases h1 : a ≤ s
            · rw [sumRange_succ]; have := ihs h1; omega
            · rw [show a = s + 1 by omega]; exact Nat.le_refl _
        exact hmono r M (by omega)
      have hmul : (r + 1) * lam.size = r * lam.size + lam.size := Nat.succ_mul r lam.size
      omega
  exact haux (N + 1)

theorem domWeight_lt_of_dom_ne {N : Nat} {ν lam : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (hdom : Part.dom ν lam) (hne : lam ≠ ν) :
    domWeight N ν < domWeight N lam := by
  have hex : ∃ k < N + 1, ν.partialSum k < lam.partialSum k := by
    exact Classical.byContradiction fun hno => by
      apply hne; apply Part.ext; intro r
      by_cases hr : r < N
      · have h1 : ν.partialSum (r + 1) = lam.partialSum (r + 1) := by
          have ha := hdom (r + 1)
          have hb : ¬ (ν.partialSum (r + 1) < lam.partialSum (r + 1)) := fun h => hno ⟨r + 1, by omega, h⟩
          omega
        have h2 : ν.partialSum r = lam.partialSum r := by
          have ha := hdom r
          have hb : ¬ (ν.partialSum r < lam.partialSum r) := fun h => hno ⟨r, by omega, h⟩
          omega
        unfold Part.partialSum at h1 h2
        rw [sumRange_succ, sumRange_succ] at h1
        omega
      · rw [hlamN r (by omega), hνN r (by omega)]
  obtain ⟨k0, hk0, hlt0⟩ := hex
  unfold domWeight
  have hstrict : ∀ m, k0 < m → sumRange (fun k => ν.partialSum k) m < sumRange (fun k => lam.partialSum k) m := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ihr =>
      rw [sumRange_succ, sumRange_succ]
      by_cases h1 : k0 < r
      · have := ihr h1; have := hdom r; omega
      · have : r = k0 := by omega
        subst this
        have hle := sumRange_le (n := r) (f := fun k => ν.partialSum k) (g := fun k => lam.partialSum k) (fun i _ => hdom i)
        omega
  exact hstrict (N + 1) hk0

open Classical in
/-- Construct `schurPoly N ν` by inverting the unitriangular Kostka matrix `K_{lam, ν}`
    (structural recursion on `fuel = (N + 1) * d - domWeight N ν` — ZERO polynomial division!). -/
noncomputable def schurPolyAux (N d : Nat) : Nat → Part → Poly
  | 0, ν => polyProdHomog N (Part.partRevList ν N)
  | fuel + 1, ν =>
    fun α => polyProdHomog N (Part.partRevList ν N) α -
      sumListInt (fun lam =>
        if lam.size = d ∧ domWeight N ν < domWeight N lam then
          (Part.K_skew lam Part.empty (Part.partRevList ν N) : Int) * schurPolyAux N d fuel lam α
        else 0) (Part.subParts (Part.rectPart N d))

/-- Schur polynomial `s_ν(x_0, ..., x_{N-1})`! -/
noncomputable def schurPoly (N : Nat) (ν : Part) : Poly :=
  schurPolyAux N ν.size ((N + 1) * ν.size - domWeight N ν) ν

theorem schurPolyAux_spec (N d : Nat) : ∀ fuel (ν : Part),
    (∀ r, N ≤ r → ν.val r = 0) → ν.size = d → (N + 1) * d - domWeight N ν ≤ fuel →
    IsSym N (schurPolyAux N d fuel ν) ∧
    (∀ α, sumRange α N ≠ d → schurPolyAux N d fuel ν α = 0) ∧
    (∀ γ, polyMul N (schurPolyAux N d fuel ν) (alt N (Part.lamPlusDelta N Part.empty)) γ =
          alt N (Part.lamPlusDelta N ν) γ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ν hνN hνd hfuel
    unfold schurPolyAux
    have hsum_rev : Part.listSum (Part.partRevList ν N) = d := by
      rw [Part.listSum_partRevList, ← hνd, ν.size_eq_sumRange N hνN]; rfl
    refine ⟨isSym_polyProdHomog N _, fun α hne => polyProdHomog_deg N _ α (by omega), fun γ => ?_⟩
    rw [iterated_pieri N (Part.partRevList ν N) Part.empty (fun _ _ => rfl) γ]
    rw [Part.size_empty, Nat.zero_add, hsum_rev]
    have hmem : ν ∈ Part.subParts (Part.rectPart N d) :=
      (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hνN (by omega))
    rw [sumListInt_eq_single (Part.nodup_subParts _) ν hmem]
    · rw [Part.K_skew_empty_diag ν N hνN]; simp
    · intro lam hlam hne
      have hlamN := Part.val_eq_zero_of_mem_subParts_rectPart hlam
      by_cases hpos : 0 < Part.K_skew lam Part.empty (Part.partRevList ν N)
      · exfalso
        have hdom := Part.K_skew_empty_dom hνN hpos
        have hlt := domWeight_lt_of_dom_ne hlamN hνN hdom hne
        have hlamsz : lam.size = d := by
          have := (Part.K_skew_size_eq hpos).2
          rw [Part.size_empty, Nat.zero_add, hsum_rev] at this; exact this
        have hle := domWeight_le N lam
        rw [hlamsz] at hle
        omega
      · have : Part.K_skew lam Part.empty (Part.partRevList ν N) = 0 := by omega
        rw [this]; simp
  | succ f ihf =>
    intro ν hνN hνd hfuel
    classical
    unfold schurPolyAux
    have hsum_rev : Part.listSum (Part.partRevList ν N) = d := by
      rw [Part.listSum_partRevList, ← hνd, ν.size_eq_sumRange N hνN]; rfl
    have hih_term : ∀ lam ∈ Part.subParts (Part.rectPart N d),
        lam.size = d ∧ domWeight N ν < domWeight N lam →
        IsSym N (schurPolyAux N d f lam) ∧
        (∀ α, sumRange α N ≠ d → schurPolyAux N d f lam α = 0) ∧
        (∀ γ, polyMul N (schurPolyAux N d f lam) (alt N (Part.lamPlusDelta N Part.empty)) γ =
              alt N (Part.lamPlusDelta N lam) γ) := by
      intro lam hlam ⟨hlamsz, hlt⟩
      have hlamN := Part.val_eq_zero_of_mem_subParts_rectPart hlam
      have hle_lam := domWeight_le N lam
      rw [hlamsz] at hle_lam
      exact ihf lam hlamN hlamsz (by omega)
    refine ⟨?_, ?_, ?_⟩
    · -- Symmetry:
      intro p hp α
      dsimp only
      rw [isSym_polyProdHomog N _ p hp α]
      congr 1
      apply sumListInt_congr; intro lam hlam
      by_cases hc : lam.size = d ∧ domWeight N ν < domWeight N lam
      · rw [if_pos hc, if_pos hc, (hih_term lam hlam hc).1 p hp α]
      · rw [if_neg hc, if_neg hc]
    · -- Degree `d`:
      intro α hne
      rw [polyProdHomog_deg N _ α (by omega)]
      have hz : sumListInt (fun lam =>
          if lam.size = d ∧ domWeight N ν < domWeight N lam then
            (Part.K_skew lam Part.empty (Part.partRevList ν N) : Int) * schurPolyAux N d f lam α
          else 0) (Part.subParts (Part.rectPart N d)) =
        sumListInt (fun _ => 0) (Part.subParts (Part.rectPart N d)) := by
        apply sumListInt_congr; intro lam hlam
        by_cases hc : lam.size = d ∧ domWeight N ν < domWeight N lam
        · rw [if_pos hc, (hih_term lam hlam hc).2.1 α hne, Int.mul_zero]
        · rw [if_neg hc]
      rw [hz, sumListInt_zero]; rfl
    · -- `s_ν * a_δ = a_{ν + δ}`!
      intro γ
      have hsub_mul : ∀ (F G H : Poly), polyMul N (fun α => F α - G α) H γ =
          polyMul N F H γ - polyMul N G H γ := by
        intro F G H
        have heq : (fun α => F α - G α) = polyAdd F (polyNeg G) := funext fun α => by unfold polyAdd polyNeg; omega
        rw [heq, polyAdd_mul]
        unfold polyAdd
        have hneg : polyMul N (polyNeg G) H γ = -polyMul N G H γ := by
          have : polyNeg G = polySmul (-1) G := funext fun α => by unfold polyNeg polySmul; omega
          rw [this, polyMul_smul_left]; unfold polySmul; omega
        rw [hneg]; omega
      rw [hsub_mul]
      rw [iterated_pieri N (Part.partRevList ν N) Part.empty (fun _ _ => rfl) γ]
      rw [Part.size_empty, Nat.zero_add, hsum_rev]
      rw [polyMul_comm, polyMul_sumListInt_right]
      have hterm_eq : ∀ lam ∈ Part.subParts (Part.rectPart N d),
          polyMul N (alt N (Part.lamPlusDelta N Part.empty))
            (fun α => if lam.size = d ∧ domWeight N ν < domWeight N lam then
              (Part.K_skew lam Part.empty (Part.partRevList ν N) : Int) * schurPolyAux N d f lam α else 0) γ =
          if lam.size = d ∧ domWeight N ν < domWeight N lam then
            (Part.K_skew lam Part.empty (Part.partRevList ν N) : Int) * alt N (Part.lamPlusDelta N lam) γ else 0 := by
        intro lam hlam
        by_cases hc : lam.size = d ∧ domWeight N ν < domWeight N lam
        · rw [if_pos hc]
          have hfn : (fun α => if lam.size = d ∧ domWeight N ν < domWeight N lam then
              (Part.K_skew lam Part.empty (Part.partRevList ν N) : Int) * schurPolyAux N d f lam α else 0) =
            polySmul (Part.K_skew lam Part.empty (Part.partRevList ν N) : Int) (schurPolyAux N d f lam) :=
            funext fun α => by rw [if_pos hc]; rfl
          rw [hfn, polyMul_comm, polyMul_smul_left]
          unfold polySmul
          rw [(hih_term lam hlam hc).2.2 γ]
        · rw [if_neg hc]
          have hfn : (fun α => if lam.size = d ∧ domWeight N ν < domWeight N lam then
              (Part.K_skew lam Part.empty (Part.partRevList ν N) : Int) * schurPolyAux N d f lam α else 0) = polyZero :=
            funext fun α => if_neg hc
          rw [hfn, polyMul_zero_right]
      rw [sumListInt_congr hterm_eq]
      -- Now subtract the two `sumListInt`s over `subParts (rectPart N d)`: only `lam = ν` survives!
      have hdiff_sum : ∀ (L : List Part) (F G : Part → Int),
          sumListInt F L - sumListInt G L = sumListInt (fun x => F x - G x) L := by
        intro L F G
        induction L with
        | nil => rfl
        | cons x xs ihx => simp only [sumListInt]; omega
      rw [hdiff_sum]
      have hmem : ν ∈ Part.subParts (Part.rectPart N d) :=
        (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hνN (by omega))
      rw [sumListInt_eq_single (Part.nodup_subParts _) ν hmem]
      · have hnot : ¬ (ν.size = d ∧ domWeight N ν < domWeight N ν) := fun h => Nat.lt_irrefl _ h.2
        rw [if_neg hnot, Part.K_skew_empty_diag ν N hνN]; simp
      · intro lam hlam hne
        have hlamN := Part.val_eq_zero_of_mem_subParts_rectPart hlam
        by_cases hpos : 0 < Part.K_skew lam Part.empty (Part.partRevList ν N)
        · have hdom := Part.K_skew_empty_dom hνN hpos
          have hlt := domWeight_lt_of_dom_ne hlamN hνN hdom hne
          have hlamsz : lam.size = d := by
            have := (Part.K_skew_size_eq hpos).2
            rw [Part.size_empty, Nat.zero_add, hsum_rev] at this; exact this
          rw [if_pos ⟨hlamsz, hlt⟩]; omega
        · have h0 : Part.K_skew lam Part.empty (Part.partRevList ν N) = 0 := by omega
          by_cases hc : lam.size = d ∧ domWeight N ν < domWeight N lam
          · rw [if_pos hc, h0]; simp
          · rw [if_neg hc, h0]; simp

theorem isSym_schurPoly {N : Nat} {ν : Part} (hνN : ∀ r, N ≤ r → ν.val r = 0) :
    IsSym N (schurPoly N ν) :=
  (schurPolyAux_spec N ν.size _ ν hνN rfl (Nat.le_refl _)).1

theorem schurPoly_deg {N : Nat} {ν : Part} (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (α : Nat → Nat) (hne : sumRange α N ≠ ν.size) : schurPoly N ν α = 0 :=
  (schurPolyAux_spec N ν.size _ ν hνN rfl (Nat.le_refl _)).2.1 α hne

theorem schurPoly_mul_alt_empty {N : Nat} {ν : Part} (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (γ : Nat → Nat) :
    polyMul N (schurPoly N ν) (alt N (Part.lamPlusDelta N Part.empty)) γ =
    alt N (Part.lamPlusDelta N ν) γ :=
  (schurPolyAux_spec N ν.size _ ν hνN rfl (Nat.le_refl _)).2.2 γ

/-- Littlewood–Richardson coefficient `lrCoeff N lam μ ν` = coefficient of `a_{lam + δ}` in `s_μ · a_{ν + δ}`! -/
noncomputable def lrCoeff (N : Nat) (lam μ ν : Part) : Int :=
  polyMul N (schurPoly N μ) (alt N (Part.lamPlusDelta N ν)) (Part.lamPlusDelta N lam)

theorem lrCoeff_size_eq {N : Nat} {lam μ ν : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (hνN : ∀ r, N ≤ r → ν.val r = 0) (hne : lrCoeff N lam μ ν ≠ 0) :
    lam.size = μ.size + ν.size := by
  exact Classical.byContradiction fun hsz => hne <| by
    unfold lrCoeff
    apply polyMul_deg (d1 := μ.size) (d2 := ν.size + sumRange (fun i => N - 1 - i) N)
      (schurPoly_deg hμN) (alt_lamPlusDelta_deg N ν hνN)
    rw [sumRange_lamPlusDelta N lam hlamN]; omega

/-- **THEOREM (Schur Multiplication Expansion):**
    `s_μ · alt_N(ν + δ) = ∑_{lam} c^lam_{μ, ν} · alt_N(lam + δ)`! -/
theorem schurPoly_mul_alt {N : Nat} {μ ν : Part}
    (hμN : ∀ r, N ≤ r → μ.val r = 0) (hνN : ∀ r, N ≤ r → ν.val r = 0) (γ : Nat → Nat) :
    polyMul N (schurPoly N μ) (alt N (Part.lamPlusDelta N ν)) γ =
    sumListInt (fun lam => lrCoeff N lam μ ν * alt N (Part.lamPlusDelta N lam) γ)
      (Part.subParts (Part.rectPart N (μ.size + ν.size))) := by
  apply isAlt_eq_of_strictDec
    (isAlt_polyMul (isSym_schurPoly hμN) (isAlt_alt (strictDec_lamPlusDelta N ν)))
    (isAlt_sumListInt (fun lam _ => fun p hp β => by
      rw [isAlt_alt (strictDec_lamPlusDelta N lam) p hp β, Int.mul_neg]))
  intro α hα
  let lam0 := Part.ofStrictDec N α hα
  have hlam0N := Part.ofStrictDec_ge N α hα
  have hlam0_eq : ∀ i < N, Part.lamPlusDelta N lam0 i = α i := Part.lamPlusDelta_ofStrictDec N α hα
  have hpoly_eq : polyMul N (schurPoly N μ) (alt N (Part.lamPlusDelta N ν)) α = lrCoeff N lam0 μ ν := by
    unfold lrCoeff polyMul
    rw [sumBox_eq_of_eq_lt (v := Part.lamPlusDelta N lam0) (fun i hi => (hlam0_eq i hi).symm)]
    apply sumBox_congr; intro β _ _
    congr 2; funext i
    by_cases hi : i < N
    · rw [if_pos hi, if_pos hi, hlam0_eq i hi]
    · rw [if_neg hi, if_neg hi]
  rw [hpoly_eq]
  by_cases hmem : lam0 ∈ Part.subParts (Part.rectPart N (μ.size + ν.size))
  · rw [sumListInt_eq_single (Part.nodup_subParts _) lam0 hmem]
    · rw [alt_lamPlusDelta_strictDec N lam0 hlam0N α hα, if_pos rfl, Int.mul_one]
    · intro lam hlam hne
      have hlamN := Part.val_eq_zero_of_mem_subParts_rectPart hlam
      rw [alt_lamPlusDelta_strictDec N lam hlamN α hα, if_neg (Ne.symm hne), Int.mul_zero]
  · have h0 : lrCoeff N lam0 μ ν = 0 :=
      Classical.byContradiction fun hne =>
        hmem ((Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hlam0N (Nat.le_of_eq (lrCoeff_size_eq hlam0N hμN hνN hne))))
    rw [h0]
    have hz : sumListInt (fun lam => lrCoeff N lam μ ν * alt N (Part.lamPlusDelta N lam) α)
        (Part.subParts (Part.rectPart N (μ.size + ν.size))) =
      sumListInt (fun _ => 0) (Part.subParts (Part.rectPart N (μ.size + ν.size))) := by
      apply sumListInt_congr; intro lam hlam
      have hlamN := Part.val_eq_zero_of_mem_subParts_rectPart hlam
      have hne : lam0 ≠ lam := fun h => hmem (h ▸ hlam)
      rw [alt_lamPlusDelta_strictDec N lam hlamN α hα, if_neg hne, Int.mul_zero]
    rw [hz, sumListInt_zero]

/-- **THEOREM (Symmetry of LR Coefficients):** `c^lam_{μ, ν} = c^lam_{ν, μ}`! -/
theorem lrCoeff_comm {N : Nat} {lam μ ν : Part}
    (hμN : ∀ r, N ≤ r → μ.val r = 0) (hνN : ∀ r, N ≤ r → ν.val r = 0) :
    lrCoeff N lam μ ν = lrCoeff N lam ν μ := by
  unfold lrCoeff
  have h1 : alt N (Part.lamPlusDelta N ν) = polyMul N (schurPoly N ν) (alt N (Part.lamPlusDelta N Part.empty)) :=
    (funext (schurPoly_mul_alt_empty hνN)).symm
  have h2 : alt N (Part.lamPlusDelta N μ) = polyMul N (schurPoly N μ) (alt N (Part.lamPlusDelta N Part.empty)) :=
    (funext (schurPoly_mul_alt_empty hμN)).symm
  rw [h1, h2, ← polyMul_assoc, ← polyMul_assoc]
  have hcomm : polyMul N (schurPoly N μ) (schurPoly N ν) = polyMul N (schurPoly N ν) (schurPoly N μ) :=
    funext (polyMul_comm N _ _)
  rw [hcomm]

/-- **THEOREM (Adjointness — Ordinary Kostka Expansion of Skew Kostka):**
    `K_skew lam μ α = ∑_ν lrCoeff N lam μ ν * K_skew ν empty α`! -/
theorem K_skew_eq_sum_lr {N : Nat} {lam μ : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0) (α : List Nat) :
    (Part.K_skew lam μ α : Int) =
    sumListInt (fun ν => lrCoeff N lam μ ν * (Part.K_skew ν Part.empty α : Int))
      (Part.subParts (Part.rectPart N (Part.listSum α))) := by
  rw [← iterated_pieri_eval N α lam μ hlamN hμN]
  have h1 : alt N (Part.lamPlusDelta N μ) = polyMul N (schurPoly N μ) (alt N (Part.lamPlusDelta N Part.empty)) :=
    (funext (schurPoly_mul_alt_empty hμN)).symm
  rw [h1, ← polyMul_assoc]
  have hcomm : polyMul N (polyProdHomog N α) (schurPoly N μ) = polyMul N (schurPoly N μ) (polyProdHomog N α) :=
    funext (polyMul_comm N _ _)
  rw [hcomm, polyMul_assoc]
  have hp : polyMul N (polyProdHomog N α) (alt N (Part.lamPlusDelta N Part.empty)) =
      fun β => sumListInt (fun ν => (Part.K_skew ν Part.empty α : Int) * alt N (Part.lamPlusDelta N ν) β)
        (Part.subParts (Part.rectPart N (Part.listSum α))) := by
    funext β
    have h := iterated_pieri N α Part.empty (fun _ _ => rfl) β
    rw [Part.size_empty, Nat.zero_add] at h
    exact h
  rw [hp, polyMul_sumListInt_right]
  apply sumListInt_congr; intro ν _
  rw [polyMul_comm]
  have hsm := polyMul_smul_left N (Part.K_skew ν Part.empty α : Int) (alt N (Part.lamPlusDelta N ν)) (schurPoly N μ) (Part.lamPlusDelta N lam)
  unfold polySmul at hsm
  rw [hsm, polyMul_comm]
  exact Int.mul_comm _ _

/-- **THEOREM (Dual Adjointness — Conjugate Skew Kostka Expansion):**
    `K_skew (conj lam) (conj μ) α = ∑_ν lrCoeff N lam μ ν * K_skew (conj ν) empty α`! -/
theorem K_skew_conj_eq_sum_lr {N : Nat} {lam μ : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0) (α : List Nat) :
    (Part.K_skew (Part.conj lam) (Part.conj μ) α : Int) =
    sumListInt (fun ν => lrCoeff N lam μ ν * (Part.K_skew (Part.conj ν) Part.empty α : Int))
      (Part.subParts (Part.rectPart N (Part.listSum α))) := by
  rw [← iterated_dual_pieri_eval N α lam μ hlamN hμN]
  have h1 : alt N (Part.lamPlusDelta N μ) = polyMul N (schurPoly N μ) (alt N (Part.lamPlusDelta N Part.empty)) :=
    (funext (schurPoly_mul_alt_empty hμN)).symm
  rw [h1, ← polyMul_assoc]
  have hcomm : polyMul N (polyProdElem N α) (schurPoly N μ) = polyMul N (schurPoly N μ) (polyProdElem N α) :=
    funext (polyMul_comm N _ _)
  rw [hcomm, polyMul_assoc]
  have hp : polyMul N (polyProdElem N α) (alt N (Part.lamPlusDelta N Part.empty)) =
      fun β => sumListInt (fun ν => (Part.K_skew (Part.conj ν) Part.empty α : Int) * alt N (Part.lamPlusDelta N ν) β)
        (Part.subParts (Part.rectPart N (Part.listSum α))) := by
    funext β
    have h := iterated_dual_pieri N α Part.empty (fun _ _ => rfl) β
    rw [Part.size_empty, Nat.zero_add, Part.conj_empty] at h
    exact h
  rw [hp, polyMul_sumListInt_right]
  apply sumListInt_congr; intro ν _
  rw [polyMul_comm]
  have hsm := polyMul_smul_left N (Part.K_skew (Part.conj ν) Part.empty α : Int) (alt N (Part.lamPlusDelta N ν)) (schurPoly N μ) (Part.lamPlusDelta N lam)
  unfold polySmul at hsm
  rw [hsm, polyMul_comm]
  exact Int.mul_comm _ _

/-- Helper: if `lam.size ≤ N`, then `lam.val r = 0` for all `r ≥ N`! -/
theorem Part.val_eq_zero_of_size_le (lam : Part) (N : Nat) (h : lam.size ≤ N) :
    ∀ r, N ≤ r → lam.val r = 0 := by
  intro r hr
  by_cases hpos : 0 < lam.val r
  · exfalso
    have hall : ∀ i ≤ r, 1 ≤ lam.val i := fun i hi => by have := lam.anti_le hi; omega
    have hsum : r + 1 ≤ lam.partialSum (r + 1) := by
      unfold Part.partialSum
      have haux : ∀ m, m ≤ r + 1 → m ≤ sumRange lam.val m := by
        intro m hm; induction m with
        | zero => simp [sumRange]
        | succ k ihk => rw [sumRange_succ]; have := ihk (by omega); have := hall k (by omega); omega
      exact haux (r + 1) (Nat.le_refl _)
    have hle_sz : lam.partialSum (r + 1) ≤ lam.size := by
      let M := max (r + 1) lam.lenBound
      rw [lam.size_eq_sumRange M (fun i hi => lam.val_eq_zero_of_lenBound (by omega))]
      unfold Part.partialSum
      have hmono : ∀ a b, a ≤ b → sumRange lam.val a ≤ sumRange lam.val b := by
        intro a b hab
        induction b with
        | zero => rw [show a = 0 by omega]; exact Nat.le_refl 0
        | succ s ihs =>
          by_cases h2 : a ≤ s
          · rw [sumRange_succ]; have := ihs h2; omega
          · rw [show a = s + 1 by omega]; exact Nat.le_refl _
      exact hmono (r + 1) M (by omega)
    omega
  · omega

/-- **MASTER UNITRIANGULARITY LEMMA:**
    If `∑_{ν ∈ subParts (rectPart M d)} c ν * K_skew ν empty α = 0` for ALL `α` with `listSum α = d`,
    then `c ν = 0` for all `ν ∈ subParts (rectPart M d)` with `ν.size = d`! -/
theorem eq_zero_of_sum_K_skew_eq_zero (M d : Nat) (c : Part → Int)
    (hsz : ∀ ν ∈ Part.subParts (Part.rectPart M d), c ν ≠ 0 → ν.size = d)
    (hzero : ∀ α : List Nat, Part.listSum α = d →
      sumListInt (fun ν => c ν * (Part.K_skew ν Part.empty α : Int)) (Part.subParts (Part.rectPart M d)) = 0) :
    ∀ ν ∈ Part.subParts (Part.rectPart M d), c ν = 0 := by
  have hstrong : ∀ fuel (ν : Part), ν ∈ Part.subParts (Part.rectPart M d) →
      (M + 1) * d - domWeight M ν ≤ fuel → c ν = 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro ν hν hfuel
      by_cases h0 : c ν = 0
      · exact h0
      · have hνsz := hsz ν hν h0
        have hνM := Part.val_eq_zero_of_mem_subParts_rectPart hν
        have hsum_rev : Part.listSum (Part.partRevList ν M) = d := by
          rw [Part.listSum_partRevList, ← hνsz, ν.size_eq_sumRange M hνM]; rfl
        have hspec := hzero (Part.partRevList ν M) hsum_rev
        rw [sumListInt_eq_single (Part.nodup_subParts _) ν hν] at hspec
        · rw [Part.K_skew_empty_diag ν M hνM] at hspec; omega
        · intro τ hτ hne
          by_cases hτ0 : c τ = 0
          · rw [hτ0, Int.zero_mul]
          · by_cases hpos : 0 < Part.K_skew τ Part.empty (Part.partRevList ν M)
            · exfalso
              have hτM := Part.val_eq_zero_of_mem_subParts_rectPart hτ
              have hτsz := hsz τ hτ hτ0
              have hdom := Part.K_skew_empty_dom hνM hpos
              have hlt := domWeight_lt_of_dom_ne hτM hνM hdom hne
              have hle := domWeight_le M τ; rw [hτsz] at hle; omega
            · have : Part.K_skew τ Part.empty (Part.partRevList ν M) = 0 := by omega
              rw [this]; simp
    | succ f ihf =>
      intro ν hν hfuel
      by_cases h0 : c ν = 0
      · exact h0
      · have hνsz := hsz ν hν h0
        have hνM := Part.val_eq_zero_of_mem_subParts_rectPart hν
        have hsum_rev : Part.listSum (Part.partRevList ν M) = d := by
          rw [Part.listSum_partRevList, ← hνsz, ν.size_eq_sumRange M hνM]; rfl
        have hspec := hzero (Part.partRevList ν M) hsum_rev
        rw [sumListInt_eq_single (Part.nodup_subParts _) ν hν] at hspec
        · rw [Part.K_skew_empty_diag ν M hνM] at hspec; omega
        · intro τ hτ hne
          by_cases hτ0 : c τ = 0
          · rw [hτ0, Int.zero_mul]
          · by_cases hpos : 0 < Part.K_skew τ Part.empty (Part.partRevList ν M)
            · exfalso
              have hτM := Part.val_eq_zero_of_mem_subParts_rectPart hτ
              have hτsz := hsz τ hτ hτ0
              have hdom := Part.K_skew_empty_dom hνM hpos
              have hlt := domWeight_lt_of_dom_ne hτM hνM hdom hne
              have hle := domWeight_le M τ; rw [hτsz] at hle
              exact hτ0 (ihf τ hτ (by omega))
            · have : Part.K_skew τ Part.empty (Part.partRevList ν M) = 0 := by omega
              rw [this]; simp
  intro ν hν
  exact hstrong ((M + 1) * d - domWeight M ν) ν hν (Nat.le_refl _)

/-- **THEOREM (Conjugation Invariance of LR Coefficients):**
    `lrCoeff N (conj lam) (conj μ) (conj ν) = lrCoeff N lam μ ν` (for `N ≥ lam.size`, `lam, μ, ν` & conjugates supported on `< N`)! -/
theorem lrCoeff_conj {N : Nat} {lam μ ν : Part}
    (hN : lam.size ≤ N)
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (hlam'N : ∀ r, N ≤ r → (Part.conj lam).val r = 0) (hμ'N : ∀ r, N ≤ r → (Part.conj μ).val r = 0)
    (hν'N : ∀ r, N ≤ r → (Part.conj ν).val r = 0) :
    lrCoeff N (Part.conj lam) (Part.conj μ) (Part.conj ν) = lrCoeff N lam μ ν := by
  by_cases hsz : lam.size = μ.size + ν.size
  · let d := ν.size
    let c : Part → Int := fun τ =>
      if τ.size = d then lrCoeff N (Part.conj lam) (Part.conj μ) τ - lrCoeff N lam μ (Part.conj τ) else 0
    have hdiff_zero : ∀ α : List Nat, Part.listSum α = d →
        sumListInt (fun τ => c τ * (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) = 0 := by
      intro α hα
      have h1 := K_skew_eq_sum_lr hlam'N hμ'N α
      have h2 := K_skew_conj_eq_sum_lr hlamN hμN α
      rw [hα] at h1 h2
      have hnd_map : ((Part.subParts (Part.rectPart N d)).map Part.conj).Nodup :=
        Part.nodup_map_of_inj (Part.nodup_subParts _) (fun a _ b _ h => by
          rw [← Part.conj_conj a, ← Part.conj_conj b, h])
      have h2' : (Part.K_skew (Part.conj lam) (Part.conj μ) α : Int) =
          sumListInt (fun τ => lrCoeff N lam μ (Part.conj τ) * (Part.K_skew τ Part.empty α : Int))
            (Part.subParts (Part.rectPart N d)) := by
        rw [h2]
        have hmap_eq : ∀ (L : List Part) (F : Part → Int),
            sumListInt F (L.map Part.conj) = sumListInt (fun x => F (Part.conj x)) L := by
          intro L F; induction L with | nil => rfl | cons x xs ihx => simp only [List.map_cons, sumListInt, ihx]
        have hrew : sumListInt (fun τ => lrCoeff N lam μ (Part.conj τ) * (Part.K_skew τ Part.empty α : Int))
            (Part.subParts (Part.rectPart N d)) =
          sumListInt (fun ρ => lrCoeff N lam μ ρ * (Part.K_skew (Part.conj ρ) Part.empty α : Int))
            ((Part.subParts (Part.rectPart N d)).map Part.conj) := by
          rw [hmap_eq]
          apply sumListInt_congr; intro τ _; rw [Part.conj_conj]
        rw [hrew]
        apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) hnd_map
        intro ρ hne
        have hpos : 0 < Part.K_skew (Part.conj ρ) Part.empty α := by
          by_cases h0 : Part.K_skew (Part.conj ρ) Part.empty α = 0
          · exfalso; rw [h0] at hne; simp at hne
          · omega
        have hρsz : ρ.size = d := by
          have h := (Part.K_skew_size_eq hpos).2
          rw [Part.size_conj, Part.size_empty, Nat.zero_add, hα] at h; exact h
        have hρN' := Part.val_eq_zero_of_size_le (Part.conj ρ) N (by rw [Part.size_conj]; omega)
        have hρN := Part.val_eq_zero_of_size_le ρ N (by omega)
        rw [Part.mem_subParts_iff, List.mem_map]
        constructor
        · intro _
          refine ⟨Part.conj ρ, (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hρN' (by rw [Part.size_conj]; omega)), Part.conj_conj ρ⟩
        · intro _; exact Part.le_rectPart hρN (by omega)
      have hcongr : sumListInt (fun τ => c τ * (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) =
          sumListInt (fun τ => (lrCoeff N (Part.conj lam) (Part.conj μ) τ - lrCoeff N lam μ (Part.conj τ)) *
            (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) := by
        apply sumListInt_congr; intro τ _
        by_cases hpos : 0 < Part.K_skew τ Part.empty α
        · have hτsz : τ.size = d := by
            have h := (Part.K_skew_size_eq hpos).2; rw [Part.size_empty, Nat.zero_add, hα] at h; exact h
          unfold c; rw [if_pos hτsz]
        · have h0 : Part.K_skew τ Part.empty α = 0 := by omega
          rw [h0]; simp
      have hdiff_sum : ∀ (L : List Part) (F G : Part → Int),
          sumListInt (fun x => (F x - G x) * (Part.K_skew x Part.empty α : Int)) L =
          sumListInt (fun x => F x * (Part.K_skew x Part.empty α : Int)) L -
          sumListInt (fun x => G x * (Part.K_skew x Part.empty α : Int)) L := by
        intro L F G
        induction L with
        | nil => rfl
        | cons x xs ihx => simp only [sumListInt]; rw [Int.sub_mul, ihx]; omega
      rw [hcongr, hdiff_sum, ← h1, ← h2']; omega
    have hres := eq_zero_of_sum_K_skew_eq_zero N d c
      (fun τ _ hne => by
        unfold c at hne
        by_cases h : τ.size = d
        · exact h
        · rw [if_neg h] at hne; exact absurd rfl hne)
      hdiff_zero (Part.conj ν) ((Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hν'N (by rw [Part.size_conj]; exact Nat.le_refl _)))
    unfold c at hres
    rw [if_pos (Part.size_conj ν), Part.conj_conj] at hres
    omega
  · have h1 : lrCoeff N lam μ ν = 0 :=
      Classical.byContradiction fun hne => hsz (lrCoeff_size_eq hlamN hμN hνN hne)
    have h2 : lrCoeff N (Part.conj lam) (Part.conj μ) (Part.conj ν) = 0 :=
      Classical.byContradiction fun hne => by
        have := lrCoeff_size_eq hlam'N hμ'N hν'N hne
        rw [Part.size_conj, Part.size_conj, Part.size_conj] at this; exact hsz this
    rw [h1, h2]

/-- **COROLLARY (Containment):** If `lrCoeff N lam μ ν ≠ 0`, then `Part.le μ lam` and `Part.le ν lam`! -/
theorem lrCoeff_le_left {N : Nat} {lam μ ν : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (hνN : ∀ r, N ≤ r → ν.val r = 0) (hne : lrCoeff N lam μ ν ≠ 0) :
    Part.le μ lam := by
  exact Classical.byContradiction fun hnot => by
    have hsz := lrCoeff_size_eq hlamN hμN hνN hne
    let d := ν.size
    let c : Part → Int := fun τ => if τ.size = d then lrCoeff N lam μ τ else 0
    have hzero : ∀ α : List Nat, Part.listSum α = d →
        sumListInt (fun τ => c τ * (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) = 0 := by
      intro α hα
      have hK0 : Part.K_skew lam μ α = 0 := by
        by_cases hpos : 0 < Part.K_skew lam μ α
        · exact absurd (Part.K_skew_size_eq hpos).1 hnot
        · omega
      have hsum := K_skew_eq_sum_lr hlamN hμN α
      rw [hK0, hα] at hsum
      have hcongr : sumListInt (fun τ => c τ * (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) =
          sumListInt (fun τ => lrCoeff N lam μ τ * (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) := by
        apply sumListInt_congr; intro τ _
        by_cases hpos : 0 < Part.K_skew τ Part.empty α
        · have hτsz : τ.size = d := by have := (Part.K_skew_size_eq hpos).2; rw [Part.size_empty, Nat.zero_add, hα] at this; exact this
          unfold c; rw [if_pos hτsz]
        · have : Part.K_skew τ Part.empty α = 0 := by omega
          rw [this]; simp
      rw [hcongr, ← hsum]; rfl
    have hres := eq_zero_of_sum_K_skew_eq_zero N d c
      (fun τ _ hne' => by
        unfold c at hne'
        by_cases h : τ.size = d
        · exact h
        · rw [if_neg h] at hne'; exact absurd rfl hne')
      hzero ν ((Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hνN (Nat.le_refl d)))
    unfold c at hres; rw [if_pos rfl] at hres
    exact hne hres

theorem lrCoeff_le_right {N : Nat} {lam μ ν : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (hνN : ∀ r, N ≤ r → ν.val r = 0) (hne : lrCoeff N lam μ ν ≠ 0) :
    Part.le ν lam := by
  rw [lrCoeff_comm hμN hνN] at hne
  exact lrCoeff_le_left hlamN hνN hμN hne

/-- **THEOREM (Universal Skew-Shape Dominance — `c^β_{η, ρ} ≠ 0 → dom (rowSort β ρ) η`):**
    For EVERY `ρ ⊆ β` and `N ≥ β.size`, every `η` with `lrCoeff N β η ρ ≠ 0` satisfies
    `Part.dom (Part.rowSort β ρ) η` (i.e., `rowSort β ρ ⊴ η`)! -/
theorem lrCoeff_dom_rowSort {N : Nat} {β ρ η : Part} (hN : β.size ≤ N) (hρβ : Part.le ρ β)
    (hηN : ∀ r, N ≤ r → η.val r = 0) (hne : lrCoeff N β η ρ ≠ 0) :
    Part.dom (Part.rowSort β ρ) η := by
  have hβN := Part.val_eq_zero_of_size_le β N hN
  have hρN := Part.val_eq_zero_of_size_le ρ N (Nat.le_trans (Part.size_le_of_le hρβ) hN)
  let η0 := Part.rowSort β ρ
  let d := β.size - ρ.size
  have hη0sz : η0.size = d := by unfold η0 d; have h := Part.size_rowSort β ρ hρβ; omega
  have hsplit_rev : ∀ (p : Part) (M m : Nat), m ≤ M → ∃ hi, Part.partRevList p M = hi ++ Part.partRevList p m := by
    intro p M
    induction M with
    | zero => intro m hm; rw [show m = 0 by omega]; exact ⟨[], rfl⟩
    | succ r ihr =>
      intro m hm
      by_cases h1 : m ≤ r
      · obtain ⟨hi, hhi⟩ := ihr m h1; exact ⟨p.val r :: hi, by simp [Part.partRevList, hhi]⟩
      · rw [show m = r + 1 by omega]; exact ⟨[], rfl⟩
  have hstrong : ∀ fuel (η : Part), η.size = d →
      (N + 1) * d - domWeight N (Part.conj η) ≤ fuel →
      ¬ Part.dom (Part.conj η) (Part.conj η0) → lrCoeff N β ρ η = 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro η hηsz hfuel hndom
      have hηN' := Part.val_eq_zero_of_size_le η N (by omega)
      have hη'N := Part.val_eq_zero_of_size_le (Part.conj η) N (by rw [Part.size_conj]; omega)
      have hsum_rev : Part.listSum (Part.partRevList (Part.conj η) N) = d := by
        rw [Part.listSum_partRevList]; unfold Part.partialSum
        rw [← (Part.conj η).size_eq_sumRange N hη'N, Part.size_conj, hηsz]
      have hLHS0 : Part.K_skew (Part.conj β) (Part.conj ρ) (Part.partRevList (Part.conj η) N) = 0 := by
        by_cases hpos : 0 < Part.K_skew (Part.conj β) (Part.conj ρ) (Part.partRevList (Part.conj η) N)
        · exfalso; apply hndom; intro k
          by_cases hkN : k ≤ N
          · obtain ⟨hi, hhi⟩ := hsplit_rev (Part.conj η) N k hkN
            rw [hhi] at hpos
            have hdom_k := Part.K_skew_conj_prefix_dom hρβ hpos
            rw [Part.listSum_partRevList, Part.partRevList_length] at hdom_k
            exact hdom_k
          · have h1 : (Part.conj η).partialSum k = d := by
              unfold Part.partialSum; rw [← (Part.conj η).size_eq_sumRange k (fun r hr => hη'N r (by omega)), Part.size_conj, hηsz]
            have hη0'N := Part.val_eq_zero_of_size_le (Part.conj η0) N (by rw [Part.size_conj]; omega)
            have h2 : (Part.conj η0).partialSum k = d := by
              unfold Part.partialSum; rw [← (Part.conj η0).size_eq_sumRange k (fun r hr => hη0'N r (by omega)), Part.size_conj, hη0sz]
            omega
        · omega
      have hsum := K_skew_conj_eq_sum_lr hβN hρN (Part.partRevList (Part.conj η) N)
      rw [hLHS0, hsum_rev] at hsum
      have hmem : η ∈ Part.subParts (Part.rectPart N d) :=
        (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hηN' (by omega))
      rw [sumListInt_eq_single (Part.nodup_subParts _) η hmem] at hsum
      · rw [Part.K_skew_empty_diag (Part.conj η) N hη'N] at hsum; simp at hsum; exact hsum.symm
      · intro τ hτ hne
        by_cases hpos : 0 < Part.K_skew (Part.conj τ) Part.empty (Part.partRevList (Part.conj η) N)
        · exfalso
          have hτsz : τ.size = d := by
            have := (Part.K_skew_size_eq hpos).2
            rw [Part.size_conj, Part.size_empty, Nat.zero_add, hsum_rev] at this; exact this
          have hτ'N := Part.val_eq_zero_of_size_le (Part.conj τ) N (by rw [Part.size_conj]; omega)
          have hdom := Part.K_skew_empty_dom hη'N hpos
          have hne' : Part.conj τ ≠ Part.conj η := fun h => hne (by rw [← Part.conj_conj τ, ← Part.conj_conj η, h])
          have hlt := domWeight_lt_of_dom_ne hτ'N hη'N hdom hne'
          have hle := domWeight_le N (Part.conj τ); rw [Part.size_conj, hτsz] at hle; omega
        · have : Part.K_skew (Part.conj τ) Part.empty (Part.partRevList (Part.conj η) N) = 0 := by omega
          rw [this]; simp
    | succ f ihf =>
      intro η hηsz hfuel hndom
      have hηN' := Part.val_eq_zero_of_size_le η N (by omega)
      have hη'N := Part.val_eq_zero_of_size_le (Part.conj η) N (by rw [Part.size_conj]; omega)
      have hsum_rev : Part.listSum (Part.partRevList (Part.conj η) N) = d := by
        rw [Part.listSum_partRevList]; unfold Part.partialSum
        rw [← (Part.conj η).size_eq_sumRange N hη'N, Part.size_conj, hηsz]
      have hLHS0 : Part.K_skew (Part.conj β) (Part.conj ρ) (Part.partRevList (Part.conj η) N) = 0 := by
        by_cases hpos : 0 < Part.K_skew (Part.conj β) (Part.conj ρ) (Part.partRevList (Part.conj η) N)
        · exfalso; apply hndom; intro k
          by_cases hkN : k ≤ N
          · obtain ⟨hi, hhi⟩ := hsplit_rev (Part.conj η) N k hkN
            rw [hhi] at hpos
            have hdom_k := Part.K_skew_conj_prefix_dom hρβ hpos
            rw [Part.listSum_partRevList, Part.partRevList_length] at hdom_k
            exact hdom_k
          · have h1 : (Part.conj η).partialSum k = d := by
              unfold Part.partialSum; rw [← (Part.conj η).size_eq_sumRange k (fun r hr => hη'N r (by omega)), Part.size_conj, hηsz]
            have hη0'N := Part.val_eq_zero_of_size_le (Part.conj η0) N (by rw [Part.size_conj]; omega)
            have h2 : (Part.conj η0).partialSum k = d := by
              unfold Part.partialSum; rw [← (Part.conj η0).size_eq_sumRange k (fun r hr => hη0'N r (by omega)), Part.size_conj, hη0sz]
            omega
        · omega
      have hsum := K_skew_conj_eq_sum_lr hβN hρN (Part.partRevList (Part.conj η) N)
      rw [hLHS0, hsum_rev] at hsum
      have hmem : η ∈ Part.subParts (Part.rectPart N d) :=
        (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hηN' (by omega))
      rw [sumListInt_eq_single (Part.nodup_subParts _) η hmem] at hsum
      · rw [Part.K_skew_empty_diag (Part.conj η) N hη'N] at hsum; simp at hsum; exact hsum.symm
      · intro τ hτ hne
        by_cases hpos : 0 < Part.K_skew (Part.conj τ) Part.empty (Part.partRevList (Part.conj η) N)
        · have hτsz : τ.size = d := by
            have := (Part.K_skew_size_eq hpos).2
            rw [Part.size_conj, Part.size_empty, Nat.zero_add, hsum_rev] at this; exact this
          have hτ'N := Part.val_eq_zero_of_size_le (Part.conj τ) N (by rw [Part.size_conj]; omega)
          have hdom := Part.K_skew_empty_dom hη'N hpos
          have hne' : Part.conj τ ≠ Part.conj η := fun h => hne (by rw [← Part.conj_conj τ, ← Part.conj_conj η, h])
          have hlt := domWeight_lt_of_dom_ne hτ'N hη'N hdom hne'
          have hle := domWeight_le N (Part.conj τ); rw [Part.size_conj, hτsz] at hle
          have hndom_τ : ¬ Part.dom (Part.conj τ) (Part.conj η0) := fun h =>
            hndom (fun k => Nat.le_trans (hdom k) (h k))
          rw [ihf τ hτsz (by omega) hndom_τ, Int.zero_mul]
        · have : Part.K_skew (Part.conj τ) Part.empty (Part.partRevList (Part.conj η) N) = 0 := by omega
          rw [this]; simp
  have hηsz : η.size = d := by
    have h := lrCoeff_size_eq hβN hηN hρN hne
    have := Part.size_le_of_le hρβ
    omega
  have hne' : lrCoeff N β ρ η ≠ 0 := by rw [lrCoeff_comm hρN hηN]; exact hne
  have hdom_conj : Part.dom (Part.conj η) (Part.conj η0) :=
    Classical.byContradiction fun hndom =>
      hne' (hstrong ((N + 1) * d - domWeight N (Part.conj η)) η hηsz (Nat.le_refl _) hndom)
  exact Part.dom_of_conj_dom (by rw [hη0sz, hηsz]) hdom_conj

/-- **THEOREM (Universal Skew-Shape Top Multiplicity = 1 — `c^β_{rowSort β ρ, ρ} = 1`):**
    For EVERY `ρ ⊆ β` and `N ≥ β.size`, `lrCoeff N β (Part.rowSort β ρ) ρ = 1`! -/
theorem lrCoeff_rowSort_eq_one {N : Nat} {β ρ : Part} (hN : β.size ≤ N) (hρβ : Part.le ρ β) :
    lrCoeff N β (Part.rowSort β ρ) ρ = 1 := by
  let η0 := Part.rowSort β ρ
  let d := β.size - ρ.size
  have hβN := Part.val_eq_zero_of_size_le β N hN
  have hρN := Part.val_eq_zero_of_size_le ρ N (Nat.le_trans (Part.size_le_of_le hρβ) hN)
  have hη0sz : η0.size = d := by unfold η0 d; have := Part.size_rowSort β ρ hρβ; omega
  have hη0N := Part.val_eq_zero_of_size_le η0 N (by omega)
  have hη0'N := Part.val_eq_zero_of_size_le (Part.conj η0) N (by rw [Part.size_conj]; omega)
  have hsum_rev : Part.listSum (Part.partRevList (Part.conj η0) N) = d := by
    rw [Part.listSum_partRevList]; unfold Part.partialSum
    rw [← (Part.conj η0).size_eq_sumRange N hη0'N, Part.size_conj, hη0sz]
  have hLHS1 : Part.K_skew (Part.conj β) (Part.conj ρ) (Part.partRevList (Part.conj η0) N) = 1 :=
    Part.K_skew_conj_rowSort_eq_one β ρ hρβ N hη0'N
  have hsum := K_skew_conj_eq_sum_lr hβN hρN (Part.partRevList (Part.conj η0) N)
  rw [hLHS1, hsum_rev] at hsum
  have hmem : η0 ∈ Part.subParts (Part.rectPart N d) :=
    (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hη0N (by omega))
  rw [sumListInt_eq_single (Part.nodup_subParts _) η0 hmem] at hsum
  · rw [Part.K_skew_empty_diag (Part.conj η0) N hη0'N] at hsum
    simp at hsum
    rw [lrCoeff_comm hη0N hρN]
    exact hsum.symm
  · intro τ hτ hne
    by_cases h0 : lrCoeff N β ρ τ = 0
    · rw [h0, Int.zero_mul]
    · by_cases hpos : 0 < Part.K_skew (Part.conj τ) Part.empty (Part.partRevList (Part.conj η0) N)
      · exfalso
        have hτN := Part.val_eq_zero_of_mem_subParts_rectPart hτ
        have hτsz : τ.size = d := by
          have := (Part.K_skew_size_eq hpos).2
          rw [Part.size_conj, Part.size_empty, Nat.zero_add, hsum_rev] at this; exact this
        have hdom1 : Part.dom (Part.conj η0) (Part.conj τ) := Part.K_skew_empty_dom hη0'N hpos
        have hdom2 : Part.dom η0 τ := lrCoeff_dom_rowSort hN hρβ hτN (by rw [lrCoeff_comm hτN hρN]; exact h0)
        have hdom2' : Part.dom (Part.conj τ) (Part.conj η0) := by
          have h := Part.dom_of_conj_dom (μ := Part.conj τ) (lam := Part.conj η0)
          rw [Part.conj_conj, Part.conj_conj] at h
          exact h (by rw [Part.size_conj, Part.size_conj, hη0sz, hτsz]) hdom2
        have heq_conj : Part.conj τ = Part.conj η0 := by
          apply Part.ext; intro r
          have h1 : (Part.conj τ).partialSum (r + 1) = (Part.conj η0).partialSum (r + 1) :=
            Nat.le_antisymm (hdom2' (r + 1)) (hdom1 (r + 1))
          have h2 : (Part.conj τ).partialSum r = (Part.conj η0).partialSum r :=
            Nat.le_antisymm (hdom2' r) (hdom1 r)
          unfold Part.partialSum at h1 h2
          rw [sumRange_succ, sumRange_succ] at h1
          omega
        exact hne (by rw [← Part.conj_conj τ, ← Part.conj_conj η0, heq_conj])
      · have : Part.K_skew (Part.conj τ) Part.empty (Part.partRevList (Part.conj η0) N) = 0 := by omega
        rw [this]; simp

/-! ## Section 7: Complement in `(m^m)`, 180° Rotation Invariance, and Row/Column Bounds -/

/-- Complement `comp m lam` of a partition `lam ⊆ (m^m)` inside the `m × m` square:
    `(comp m lam)_r = m - lam_{m - 1 - r}` for `r < m`, and `0` for `r ≥ m`. -/
def Part.comp (m : Nat) (lam : Part) : Part where
  val r := if r < m then m - lam.val (m - 1 - r) else 0
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < m
    · rw [if_pos h1, if_pos (by omega)]
      have hle : m - 1 - (r + 1) ≤ m - 1 - r := by omega
      have ha := lam.anti_le hle
      omega
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨m, fun r hr => by dsimp only; rw [if_neg (by omega)]⟩

/-- `InSquare m lam` means `lam ⊆ (m^m)` (i.e. `lam.val 0 ≤ m` and `∀ r ≥ m, lam.val r = 0`). -/
def Part.InSquare (m : Nat) (lam : Part) : Prop :=
  lam.val 0 ≤ m ∧ ∀ r, m ≤ r → lam.val r = 0

theorem Part.inSquare_val_le {m : Nat} {lam : Part} (h : Part.InSquare m lam) (r : Nat) :
    lam.val r ≤ m :=
  Nat.le_trans (lam.anti_le (Nat.zero_le r)) h.1

theorem Part.inSquare_comp {m : Nat} {lam : Part} : Part.InSquare m (Part.comp m lam) := by
  constructor
  · unfold Part.comp; dsimp only
    by_cases h : 0 < m
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  · intro r hr; unfold Part.comp; dsimp only; rw [if_neg (by omega)]

theorem Part.comp_comp {m : Nat} {lam : Part} (h : Part.InSquare m lam) :
    Part.comp m (Part.comp m lam) = lam := by
  apply Part.ext; intro r
  unfold Part.comp; dsimp only
  by_cases hr : r < m
  · rw [if_pos hr, if_pos (by omega)]
    have hidx : m - 1 - (m - 1 - r) = r := by omega
    rw [hidx]
    have hle := Part.inSquare_val_le h r
    omega
  · rw [if_neg hr, h.2 r (by omega)]

theorem Part.size_comp {m : Nat} {lam : Part} (h : Part.InSquare m lam) :
    (Part.comp m lam).size + lam.size = m * m := by
  rw [(Part.comp m lam).size_eq_sumRange m (fun r hr => by unfold Part.comp; dsimp only; rw [if_neg (by omega)]),
      lam.size_eq_sumRange m h.2]
  -- Reverse `sumRange lam.val m`:
  have hrev : ∀ (f : Nat → Nat) (n : Nat), sumRange (fun i => f (n - 1 - i)) n = sumRange f n := by
    intro f n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hshift : ∀ s (g : Nat → Nat), sumRange g (s + 1) = g 0 + sumRange (fun i => g (i + 1)) s := by
        intro s g; induction s with
        | zero => simp [sumRange]
        | succ j ihj => rw [sumRange_succ, ihj, sumRange_succ]; omega
      rw [hshift k (fun i => f (k + 1 - 1 - i)), sumRange_succ]
      have h0 : k + 1 - 1 - 0 = k := by omega
      rw [h0]
      have hrest : sumRange (fun i => f (k + 1 - 1 - (i + 1))) k = sumRange (fun i => f (k - 1 - i)) k :=
        sumRange_congr (fun i hi => congrArg f (by omega))
      rw [hrest, ih]; omega
  rw [← hrev lam.val m, ← sumRange_add]
  have hconst : sumRange (fun r => (Part.comp m lam).val r + lam.val (m - 1 - r)) m = sumRange (fun _ => m) m := by
    apply sumRange_congr; intro r hr
    unfold Part.comp; dsimp only; rw [if_pos hr]
    have hle := Part.inSquare_val_le h (m - 1 - r)
    omega
  rw [hconst]
  have hsum_const : ∀ n, sumRange (fun _ => m) n = n * m := by
    intro n; induction n with
    | zero => simp [sumRange]
    | succ k ihk => rw [sumRange_succ, ihk, Nat.succ_mul]
  exact hsum_const m

theorem Part.comp_le_comp_iff {m : Nat} {lam μ : Part}
    (hlam : Part.InSquare m lam) (hμ : Part.InSquare m μ) :
    Part.le (Part.comp m lam) (Part.comp m μ) ↔ Part.le μ lam := by
  constructor
  · intro h r
    by_cases hr : r < m
    · have h1 := h (m - 1 - r)
      unfold Part.comp at h1; dsimp only at h1; rw [if_pos (by omega), if_pos (by omega)] at h1
      have hidx : m - 1 - (m - 1 - r) = r := by omega
      rw [hidx] at h1
      have h2 := Part.inSquare_val_le hlam r
      have h3 := Part.inSquare_val_le hμ r
      omega
    · rw [hlam.2 r (by omega), hμ.2 r (by omega)]; exact Nat.le_refl 0
  · intro h r
    unfold Part.comp; dsimp only
    by_cases hr : r < m
    · rw [if_pos hr, if_pos hr]
      have := h (m - 1 - r)
      omega
    · rw [if_neg hr, if_neg hr]; exact Nat.le_refl 0

theorem Part.isHorizStrip_comp_iff {m : Nat} {lam μ : Part}
    (hlam : Part.InSquare m lam) (hμ : Part.InSquare m μ) :
    Part.IsHorizStrip (Part.comp m μ) (Part.comp m lam) ↔ Part.IsHorizStrip lam μ := by
  constructor
  · intro h r
    constructor
    · exact (Part.comp_le_comp_iff hlam hμ).mp (fun i => (h i).1) r
    · by_cases hr1 : r + 1 < m
      · have h1 := (h (m - 1 - (r + 1))).2
        unfold Part.comp at h1; dsimp only at h1
        rw [if_pos (by omega), if_pos (by omega)] at h1
        have hidx1 : m - 1 - (m - 1 - (r + 1) + 1) = r := by omega
        have hidx2 : m - 1 - (m - 1 - (r + 1)) = r + 1 := by omega
        rw [hidx1, hidx2] at h1
        have h2 := Part.inSquare_val_le hlam (r + 1)
        have h3 := Part.inSquare_val_le hμ r
        omega
      · rw [hlam.2 (r + 1) (by omega)]; exact Nat.zero_le _
  · intro h r
    constructor
    · exact (Part.comp_le_comp_iff hlam hμ).mpr (fun i => (h i).1) r
    · unfold Part.comp; dsimp only
      by_cases hr1 : r + 1 < m
      · rw [if_pos hr1, if_pos (by omega)]
        have hidx : m - 1 - r = (m - 1 - (r + 1)) + 1 := by omega
        rw [hidx]
        have := (h (m - 1 - (r + 1))).2
        omega
      · rw [if_neg hr1]; exact Nat.zero_le _

/-- `polyProdHomog` is invariant under reversing the list `α` (by commutativity & associativity of `polyMul`)! -/
theorem polyProdHomog_append (N : Nat) (α β : List Nat) (γ : Nat → Nat) :
    polyProdHomog N (α ++ β) γ = polyMul N (polyProdHomog N α) (polyProdHomog N β) γ := by
  induction α generalizing γ with
  | nil =>
    simp only [List.nil_append, polyProdHomog]
    rw [polyMul_homogZero]
    -- `polyProdHomog N β` only depends on `γ` on `< N`!
    have hres : ∀ (L : List Nat) (u : Nat → Nat),
        polyProdHomog N L (fun i => if i < N then u i else 0) = polyProdHomog N L u := by
      intro L u
      cases L with
      | nil =>
        unfold polyProdHomog homogPoly
        have heq : sumRange (fun i => if i < N then u i else 0) N = sumRange u N :=
          sumRange_congr (fun i hi => by rw [if_pos hi])
        rw [heq]
      | cons a as =>
        unfold polyProdHomog polyMul
        rw [sumBox_eq_of_eq_lt (v := u) (fun i hi => by rw [if_pos hi])]
        apply sumBox_congr; intro v _ _
        congr 2; funext i
        by_cases hi : i < N <;> simp [hi]
    exact (hres β γ).symm
  | cons a as ih =>
    simp only [List.cons_append, polyProdHomog]
    have hih : polyProdHomog N (as ++ β) = polyMul N (polyProdHomog N as) (polyProdHomog N β) :=
      funext ih
    change polyMul N (homogPoly N a) (polyProdHomog N (as ++ β)) γ = _
    rw [hih, ← polyMul_assoc]

theorem polyProdHomog_reverse (N : Nat) (α : List Nat) (γ : Nat → Nat) :
    polyProdHomog N α.reverse γ = polyProdHomog N α γ := by
  induction α generalizing γ with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, polyProdHomog_append, polyMul_comm]
    have h1 : polyProdHomog N [a] = fun u => polyMul N (homogPoly N a) (homogPoly N 0) u := rfl
    have h2 : polyProdHomog N [a] = homogPoly N a := by
      funext u; rw [h1]; dsimp only
      rw [polyMul_comm, polyMul_homogZero]
      unfold homogPoly
      have heq : sumRange (fun i => if i < N then u i else 0) N = sumRange u N :=
        sumRange_congr (fun i hi => by rw [if_pos hi])
      rw [heq]
    have hih : polyProdHomog N as.reverse = polyProdHomog N as := funext ih
    rw [h2, hih]; rfl

theorem Part.K_skew_reverse (lam μ : Part) (α : List Nat) :
    Part.K_skew lam μ α.reverse = Part.K_skew lam μ α := by
  let N := max lam.lenBound μ.lenBound
  have hlamN : ∀ r, N ≤ r → lam.val r = 0 := fun r hr => lam.val_eq_zero_of_lenBound (by omega)
  have hμN : ∀ r, N ≤ r → μ.val r = 0 := fun r hr => μ.val_eq_zero_of_lenBound (by omega)
  have h1 := iterated_pieri_eval N α.reverse lam μ hlamN hμN
  have h2 := iterated_pieri_eval N α lam μ hlamN hμN
  have hrev : polyProdHomog N α.reverse = polyProdHomog N α := funext (polyProdHomog_reverse N α)
  rw [hrev, h2] at h1
  omega

/-- **THEOREM (180° Rotation Invariance of `K_skew`):**
    For `lam, μ ⊆ (m^m)` and any `α : List Nat`, `K_skew (comp m μ) (comp m lam) α = K_skew lam μ α`! -/
theorem Part.K_skew_comp (m : Nat) (lam μ : Part)
    (hlam : Part.InSquare m lam) (hμ : Part.InSquare m μ) (α : List Nat) :
    Part.K_skew (Part.comp m μ) (Part.comp m lam) α = Part.K_skew lam μ α := by
  -- First prove `K_skew (comp m μ) (comp m lam) α = K_skew lam μ α.reverse` by induction on `α`!
  have haux : ∀ (L : List Nat) (A B : Part),
      Part.InSquare m A → Part.InSquare m B →
      Part.K_skew (Part.comp m B) (Part.comp m A) L = Part.K_skew A B L.reverse := by
    intro L
    induction L with
    | nil =>
      intro A B hA hB
      classical
      simp only [List.reverse_nil, Part.K_skew_nil]
      by_cases h : A = B
      · subst h; rw [if_pos rfl, if_pos rfl]
      · have hne : Part.comp m B ≠ Part.comp m A := fun hc => h (by rw [← Part.comp_comp hA, ← Part.comp_comp hB, hc])
        rw [if_neg hne, if_neg h]
    | cons a rest ih =>
      intro A B hA hB
      -- Peel `a` from the TOP of `comp m B / comp m A`, which is peeling `a` from the BOTTOM of `A / B`!
      -- Use a helper `K_skew_append_singleton` for `K_skew A B (rest.reverse ++ [a])`:
      have hbot : ∀ (M : List Nat) (X Y : Part),
          Part.K_skew X Y (M ++ [a]) =
          Part.sumList (fun Z => open Classical in
            if Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then Part.K_skew X Z M else 0) (Part.subParts X) := by
        intro M
        induction M with
        | nil =>
          intro X Y
          classical
          simp only [List.nil_append, Part.K_skew_cons, Part.K_skew_nil]
          by_cases hXY : Part.IsHorizStrip X Y ∧ X.size = Y.size + a
          · have hmemY : Y ∈ Part.subParts X := (Part.mem_subParts_iff _ _).mpr (fun r => (hXY.1 r).1)
            have hmemX : X ∈ Part.subParts X := (Part.mem_subParts_iff _ _).mpr (Part.le_refl X)
            rw [Part.sumList_eq_single (Part.nodup_subParts X) Y hmemY (fun ν _ hne => by
              by_cases hc : Part.IsHorizStrip X ν ∧ X.size = ν.size + a
              · rw [if_pos hc, if_neg hne]
              · rw [if_neg hc])]
            rw [Part.sumList_eq_single (Part.nodup_subParts X) X hmemX (fun Z _ hne => by
              by_cases hc : Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a
              · rw [if_pos hc, if_neg (Ne.symm hne)]
              · rw [if_neg hc])]
            rw [if_pos hXY, if_pos rfl, if_pos hXY, if_pos rfl]
          · have h1 : Part.sumList (fun ν => if Part.IsHorizStrip X ν ∧ X.size = ν.size + a then (if ν = Y then 1 else 0) else 0) (Part.subParts X) = 0 :=
              Part.sumList_eq_zero_iff.mpr fun ν _ => by
                by_cases hc : Part.IsHorizStrip X ν ∧ X.size = ν.size + a
                · rw [if_pos hc, if_neg (fun (heq : ν = Y) => hXY (heq ▸ hc))]
                · rw [if_neg hc]
            have h2 : Part.sumList (fun Z => if Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then (if X = Z then 1 else 0) else 0) (Part.subParts X) = 0 :=
              Part.sumList_eq_zero_iff.mpr fun Z _ => by
                by_cases hc : Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a
                · rw [if_pos hc, if_neg (fun (heq : X = Z) => hXY (heq ▸ hc))]
                · rw [if_neg hc]
            rw [h1, h2]
        | cons b bs ihb =>
          intro X Y
          classical
          simp only [List.cons_append]
          rw [Part.K_skew_cons X Y b (bs ++ [a])]
          have hK_int : ∀ (Ls : List Part) (f : Part → Nat),
              (Part.sumList f Ls : Int) = sumListInt (fun x => (f x : Int)) Ls := by
            intro Ls f; induction Ls with | nil => rfl | cons x xs ihx => simp only [Part.sumList, sumListInt, Int.natCast_add, ihx]
          suffices hsuff : (Part.sumList (fun ν => if Part.IsHorizStrip X ν ∧ X.size = ν.size + b then Part.K_skew ν Y (bs ++ [a]) else 0) (Part.subParts X) : Int) =
              (Part.sumList (fun Z => if Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then Part.K_skew X Z (b :: bs) else 0) (Part.subParts X) : Int) by
            omega
          rw [hK_int, hK_int]
          have hL : sumListInt (fun ν => ((if Part.IsHorizStrip X ν ∧ X.size = ν.size + b then Part.K_skew ν Y (bs ++ [a]) else 0 : Nat) : Int)) (Part.subParts X) =
              sumListInt (fun ν => sumListInt (fun Z =>
                if Part.IsHorizStrip X ν ∧ X.size = ν.size + b ∧ Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a
                then (Part.K_skew ν Z bs : Int) else 0) (Part.subParts X)) (Part.subParts X) := by
            apply sumListInt_congr; intro ν hν
            by_cases hc1 : Part.IsHorizStrip X ν ∧ X.size = ν.size + b
            · rw [if_pos hc1, ihb ν Y, hK_int]
              have hcongr : sumListInt (fun Z => ((if Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then Part.K_skew ν Z bs else 0 : Nat) : Int)) (Part.subParts ν) =
                  sumListInt (fun Z => if Part.IsHorizStrip X ν ∧ X.size = ν.size + b ∧ Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then (Part.K_skew ν Z bs : Int) else 0) (Part.subParts ν) := by
                apply sumListInt_congr; intro Z _
                by_cases hc2 : Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a
                · rw [if_pos hc2, if_pos ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩]
                · rw [if_neg hc2, if_neg (fun h => hc2 ⟨h.2.2.1, h.2.2.2⟩)]; rfl
              rw [hcongr]
              apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
              intro Z hne
              have hc2 : Part.IsHorizStrip X ν ∧ X.size = ν.size + b ∧ Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a ∧ 0 < Part.K_skew ν Z bs := by
                by_cases h : Part.IsHorizStrip X ν ∧ X.size = ν.size + b ∧ Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a
                · rw [if_pos h] at hne; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by omega⟩
                · exfalso; rw [if_neg h] at hne; exact hne rfl
              rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
              have hZν := (Part.K_skew_size_eq hc2.2.2.2.2).1
              have hνX := (Part.mem_subParts_iff X ν).mp hν
              exact ⟨fun _ => Part.le_trans hZν hνX, fun _ => hZν⟩
            · rw [if_neg hc1]
              have hz : sumListInt (fun Z => if Part.IsHorizStrip X ν ∧ X.size = ν.size + b ∧ Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then (Part.K_skew ν Z bs : Int) else 0) (Part.subParts X) =
                  sumListInt (fun _ => 0) (Part.subParts X) := by
                apply sumListInt_congr; intro Z _; rw [if_neg (fun h => hc1 ⟨h.1, h.2.1⟩)]
              rw [hz, sumListInt_zero]; rfl
          have hR : sumListInt (fun Z => ((if Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then Part.K_skew X Z (b :: bs) else 0 : Nat) : Int)) (Part.subParts X) =
              sumListInt (fun Z => sumListInt (fun ν =>
                if Part.IsHorizStrip X ν ∧ X.size = ν.size + b ∧ Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a
                then (Part.K_skew ν Z bs : Int) else 0) (Part.subParts X)) (Part.subParts X) := by
            apply sumListInt_congr; intro Z _
            by_cases hc2 : Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a
            · rw [if_pos hc2, Part.K_skew_cons, hK_int]
              apply sumListInt_congr; intro ν _
              by_cases hc1 : Part.IsHorizStrip X ν ∧ X.size = ν.size + b
              · rw [if_pos hc1, if_pos ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩]
              · rw [if_neg hc1, if_neg (fun h => hc1 ⟨h.1, h.2.1⟩)]; rfl
            · rw [if_neg hc2]
              have hz : sumListInt (fun ν => if Part.IsHorizStrip X ν ∧ X.size = ν.size + b ∧ Part.IsHorizStrip Z Y ∧ Z.size = Y.size + a then (Part.K_skew ν Z bs : Int) else 0) (Part.subParts X) =
                  sumListInt (fun _ => 0) (Part.subParts X) := by
                apply sumListInt_congr; intro ν _; rw [if_neg (fun h => hc2 ⟨h.2.2.1, h.2.2.2⟩)]
              rw [hz, sumListInt_zero]; rfl
          rw [hL, hR, sumListInt_swap]
      rw [List.reverse_cons, hbot rest.reverse A B, Part.K_skew_cons]
      -- Now match the two sums via the bijection `Z ↦ comp m Z`!
      classical
      have hK_int : ∀ (Ls : List Part) (f : Part → Nat),
          (Part.sumList f Ls : Int) = sumListInt (fun x => (f x : Int)) Ls := by
        intro Ls f; induction Ls with | nil => rfl | cons x xs ihx => simp only [Part.sumList, sumListInt, Int.natCast_add, ihx]
      suffices hsuff : (Part.sumList (fun ν => if Part.IsHorizStrip (Part.comp m B) ν ∧ (Part.comp m B).size = ν.size + a
            then Part.K_skew ν (Part.comp m A) rest else 0) (Part.subParts (Part.comp m B)) : Int) =
          (Part.sumList (fun Z => if Part.IsHorizStrip Z B ∧ Z.size = B.size + a
            then Part.K_skew A Z rest.reverse else 0) (Part.subParts A) : Int) by
        omega
      rw [hK_int, hK_int]
      have hmap_eq : ∀ (Ls : List Part) (F : Part → Int),
          sumListInt F (Ls.map (Part.comp m)) = sumListInt (fun x => F (Part.comp m x)) Ls := by
        intro Ls F; induction Ls with | nil => rfl | cons x xs ihx => simp only [List.map_cons, sumListInt, ihx]
      have hnd_map : ((Part.subParts A).map (Part.comp m)).Nodup :=
        Part.nodup_map_of_inj (Part.nodup_subParts A) (fun x hx y hy h => by
          have hxA := (Part.mem_subParts_iff A x).mp hx
          have hyA := (Part.mem_subParts_iff A y).mp hy
          have hxS : Part.InSquare m x := ⟨Nat.le_trans (hxA 0) hA.1, fun r hr => by have := hxA r; have := hA.2 r hr; omega⟩
          have hyS : Part.InSquare m y := ⟨Nat.le_trans (hyA 0) hA.1, fun r hr => by have := hyA r; have := hA.2 r hr; omega⟩
          rw [← Part.comp_comp hxS, ← Part.comp_comp hyS, h])
      have hdom : sumListInt (fun ν => ((if Part.IsHorizStrip (Part.comp m B) ν ∧ (Part.comp m B).size = ν.size + a
            then Part.K_skew ν (Part.comp m A) rest else 0 : Nat) : Int)) (Part.subParts (Part.comp m B)) =
          sumListInt (fun ν => ((if Part.IsHorizStrip (Part.comp m B) ν ∧ (Part.comp m B).size = ν.size + a
            then Part.K_skew ν (Part.comp m A) rest else 0 : Nat) : Int)) ((Part.subParts A).map (Part.comp m)) := by
        apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) hnd_map
        intro ν hne
        have hc : Part.IsHorizStrip (Part.comp m B) ν ∧ (Part.comp m B).size = ν.size + a ∧ 0 < Part.K_skew ν (Part.comp m A) rest := by
          by_cases h : Part.IsHorizStrip (Part.comp m B) ν ∧ (Part.comp m B).size = ν.size + a
          · rw [if_pos h] at hne; exact ⟨h.1, h.2, by omega⟩
          · exfalso; rw [if_neg h] at hne; simp at hne
        have hνleB : Part.le ν (Part.comp m B) := fun r => (hc.1 r).1
        have hAleν : Part.le (Part.comp m A) ν := (Part.K_skew_size_eq hc.2.2).1
        have hνS : Part.InSquare m ν := ⟨Nat.le_trans (hνleB 0) Part.inSquare_comp.1,
          fun r hr => by have := hνleB r; have := (@Part.inSquare_comp m B).2 r hr; omega⟩
        rw [Part.mem_subParts_iff, List.mem_map]
        constructor
        · intro _
          refine ⟨Part.comp m ν, (Part.mem_subParts_iff A (Part.comp m ν)).mpr ?_, Part.comp_comp hνS⟩
          rw [← Part.comp_le_comp_iff hA Part.inSquare_comp, Part.comp_comp hνS]
          exact hAleν
        · intro _; exact hνleB
      rw [hdom, hmap_eq]
      apply sumListInt_congr; intro Z hZ
      have hZA := (Part.mem_subParts_iff A Z).mp hZ
      have hZS : Part.InSquare m Z := ⟨Nat.le_trans (hZA 0) hA.1, fun r hr => by have := hZA r; have := hA.2 r hr; omega⟩
      have hiff : (Part.IsHorizStrip (Part.comp m B) (Part.comp m Z) ∧ (Part.comp m B).size = (Part.comp m Z).size + a) ↔
                  (Part.IsHorizStrip Z B ∧ Z.size = B.size + a) := by
        rw [Part.isHorizStrip_comp_iff hZS hB]
        have hs1 := Part.size_comp hB
        have hs2 := Part.size_comp hZS
        constructor <;> (intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
      by_cases hc : Part.IsHorizStrip Z B ∧ Z.size = B.size + a
      · rw [if_pos (hiff.mpr hc), if_pos hc, ih A Z hA hZS]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  rw [haux α lam μ hlam hμ, Part.K_skew_reverse]

/-- **THEOREM (180° Rotation Invariance of LR Coefficients):**
    For `lam, μ ⊆ (m^m)`, `N ≥ m * m`, and `ν` supported on `< N`:
    `lrCoeff N (comp m μ) (comp m lam) ν = lrCoeff N lam μ ν`! -/
theorem lrCoeff_comp {N m : Nat} {lam μ ν : Part}
    (hN : m * m ≤ N) (hlam : Part.InSquare m lam) (hμ : Part.InSquare m μ)
    (hνN : ∀ r, N ≤ r → ν.val r = 0) :
    lrCoeff N (Part.comp m μ) (Part.comp m lam) ν = lrCoeff N lam μ ν := by
  have hlamN : ∀ r, N ≤ r → lam.val r = 0 := Part.val_eq_zero_of_size_le lam N (by have := Part.size_comp hlam; omega)
  have hμN : ∀ r, N ≤ r → μ.val r = 0 := Part.val_eq_zero_of_size_le μ N (by have := Part.size_comp hμ; omega)
  have hcμN : ∀ r, N ≤ r → (Part.comp m μ).val r = 0 := Part.val_eq_zero_of_size_le _ N (by have := Part.size_comp hμ; omega)
  have hclamN : ∀ r, N ≤ r → (Part.comp m lam).val r = 0 := Part.val_eq_zero_of_size_le _ N (by have := Part.size_comp hlam; omega)
  by_cases hsz : lam.size = μ.size + ν.size
  · let d := ν.size
    let c : Part → Int := fun τ =>
      if τ.size = d then lrCoeff N (Part.comp m μ) (Part.comp m lam) τ - lrCoeff N lam μ τ else 0
    have hzero : ∀ α : List Nat, Part.listSum α = d →
        sumListInt (fun τ => c τ * (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) = 0 := by
      intro α hα
      have h1 := K_skew_eq_sum_lr hcμN hclamN α
      have h2 := K_skew_eq_sum_lr hlamN hμN α
      rw [hα, Part.K_skew_comp m lam μ hlam hμ α] at h1
      rw [hα] at h2
      have hcongr : sumListInt (fun τ => c τ * (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) =
          sumListInt (fun τ => (lrCoeff N (Part.comp m μ) (Part.comp m lam) τ - lrCoeff N lam μ τ) *
            (Part.K_skew τ Part.empty α : Int)) (Part.subParts (Part.rectPart N d)) := by
        apply sumListInt_congr; intro τ _
        by_cases hpos : 0 < Part.K_skew τ Part.empty α
        · have hτsz : τ.size = d := by have := (Part.K_skew_size_eq hpos).2; rw [Part.size_empty, Nat.zero_add, hα] at this; exact this
          unfold c; rw [if_pos hτsz]
        · have : Part.K_skew τ Part.empty α = 0 := by omega
          rw [this]; simp
      have hdiff_sum : ∀ (L : List Part) (F G : Part → Int),
          sumListInt (fun x => (F x - G x) * (Part.K_skew x Part.empty α : Int)) L =
          sumListInt (fun x => F x * (Part.K_skew x Part.empty α : Int)) L -
          sumListInt (fun x => G x * (Part.K_skew x Part.empty α : Int)) L := by
        intro L F G; induction L with
        | nil => rfl
        | cons x xs ihx => simp only [sumListInt]; rw [Int.sub_mul, ihx]; omega
      rw [hcongr, hdiff_sum, ← h1, ← h2]; omega
    have hres := eq_zero_of_sum_K_skew_eq_zero N d c
      (fun τ _ hne => by
        unfold c at hne
        by_cases h : τ.size = d
        · exact h
        · rw [if_neg h] at hne; exact absurd rfl hne)
      hzero ν ((Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hνN (Nat.le_refl d)))
    unfold c at hres; rw [if_pos rfl] at hres; omega
  · have hs1 := Part.size_comp hlam
    have hs2 := Part.size_comp hμ
    have h1 : lrCoeff N lam μ ν = 0 :=
      Classical.byContradiction fun hne => hsz (lrCoeff_size_eq hlamN hμN hνN hne)
    have h2 : lrCoeff N (Part.comp m μ) (Part.comp m lam) ν = 0 :=
      Classical.byContradiction fun hne => by
        have := lrCoeff_size_eq hcμN hclamN hνN hne; omega
    rw [h1, h2]

/-! ## Section 8: Row/Column Bounds, Branching Rule (`skewSchur`), and Disjoint-Union Factorization -/

/-- Each horizontal strip increases every column height by at most 1! -/
theorem Part.K_skew_col_height_bound {lam μ : Part} {α : List Nat}
    (hpos : 0 < Part.K_skew lam μ α) :
    ∀ c, (Part.conj lam).val c ≤ (Part.conj μ).val c + α.length := by
  have hpos' : 0 < Part.K_skew (Part.conj (Part.conj lam)) (Part.conj (Part.conj μ)) α := by
    rw [Part.conj_conj, Part.conj_conj]; exact hpos
  exact Part.K_skew_conj_col_bound hpos'

theorem Part.K_skew_zero_cons (lam μ : Part) (rest : List Nat) :
    Part.K_skew lam μ (0 :: rest) = Part.K_skew lam μ rest := by
  classical
  rw [Part.K_skew_cons]
  have hmem : lam ∈ Part.subParts lam := (Part.mem_subParts_iff _ _).mpr (Part.le_refl lam)
  rw [Part.sumList_eq_single (Part.nodup_subParts lam) lam hmem]
  · have hhs : Part.IsHorizStrip lam lam := fun r => ⟨Nat.le_refl _, lam.anti r⟩
    rw [if_pos ⟨hhs, rfl⟩]
  · intro ν _ hne
    by_cases hc : Part.IsHorizStrip lam ν ∧ lam.size = ν.size + 0
    · exfalso; exact hne (Part.eq_of_le_of_size_eq (fun r => (hc.1 r).1) (by have := hc.2; omega))
    · rw [if_neg hc]

theorem Part.K_skew_partRevList_trunc (lam μ τ : Part) (N K : Nat)
    (hKN : K ≤ N) (hτK : ∀ r, K ≤ r → τ.val r = 0) :
    Part.K_skew lam μ (Part.partRevList τ N) = Part.K_skew lam μ (Part.partRevList τ K) := by
  induction N with
  | zero => rw [show K = 0 by omega]
  | succ m ihm =>
    by_cases hKm : K ≤ m
    · simp only [Part.partRevList]
      rw [hτK m hKm, Part.K_skew_zero_cons, ihm hKm]
    · rw [show K = m + 1 by omega]

/-- **THEOREM (Row-Bound on LR Coefficients):**
    If `lrCoeff N lam ν μ ≠ 0` and `∀ r ≥ K, μ.val r = 0`, then
    `∀ c, (conj lam)_c ≤ (conj ν)_c + K`! -/
theorem lrCoeff_col_height_bound {N K : Nat} {lam ν μ : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (hμN : ∀ r, N ≤ r → μ.val r = 0) (hμK : ∀ r, K ≤ r → μ.val r = 0)
    (hne : lrCoeff N lam ν μ ≠ 0) :
    ∀ c, (Part.conj lam).val c ≤ (Part.conj ν).val c + K := by
  -- Prove by induction on `fuel` that `polyMul N (schurPolyAux N d fuel τ) (alt N (ν + δ)) (lam + δ) = 0`
  -- whenever `(conj lam)_c > (conj ν)_c + K` and `∀ r ≥ K, τ.val r = 0`!
  intro c
  exact Classical.byContradiction fun hgt => by
    have hlt : (Part.conj ν).val c + K < (Part.conj lam).val c := by omega
    have hKN : min K N ≤ N := Nat.min_le_right K N
    have hKmin : ∀ τ : Part, (∀ r, K ≤ r → τ.val r = 0) → (∀ r, N ≤ r → τ.val r = 0) →
        ∀ r, min K N ≤ r → τ.val r = 0 := fun τ h1 h2 r hr => by
      by_cases h : K ≤ N
      · exact h1 r (by omega)
      · exact h2 r (by omega)
    have haux : ∀ fuel (τ : Part), (∀ r, N ≤ r → τ.val r = 0) → (∀ r, K ≤ r → τ.val r = 0) →
        τ.size = μ.size →
        polyMul N (schurPolyAux N μ.size fuel τ) (alt N (Part.lamPlusDelta N ν)) (Part.lamPlusDelta N lam) = 0 := by
      intro fuel
      induction fuel with
      | zero =>
        intro τ hτN hτK _
        unfold schurPolyAux
        rw [iterated_pieri_eval N _ lam ν hlamN hνN]
        rw [Part.K_skew_partRevList_trunc lam ν τ N (min K N) hKN (hKmin τ hτK hτN)]
        by_cases hpos : 0 < Part.K_skew lam ν (Part.partRevList τ (min K N))
        · exfalso
          have hb := Part.K_skew_col_height_bound hpos c
          rw [Part.partRevList_length] at hb
          omega
        · have : Part.K_skew lam ν (Part.partRevList τ (min K N)) = 0 := by omega
          rw [this]; rfl
      | succ f ihf =>
        intro τ hτN hτK hτsz
        classical
        unfold schurPolyAux
        have hsub_mul : ∀ (F G H : Poly), polyMul N (fun α => F α - G α) H (Part.lamPlusDelta N lam) =
            polyMul N F H (Part.lamPlusDelta N lam) - polyMul N G H (Part.lamPlusDelta N lam) := by
          intro F G H
          have heq : (fun α => F α - G α) = polyAdd F (polyNeg G) := funext fun α => by unfold polyAdd polyNeg; omega
          rw [heq, polyAdd_mul]; unfold polyAdd
          have hneg : polyMul N (polyNeg G) H (Part.lamPlusDelta N lam) = -polyMul N G H (Part.lamPlusDelta N lam) := by
            have : polyNeg G = polySmul (-1) G := funext fun α => by unfold polyNeg polySmul; omega
            rw [this, polyMul_smul_left]; unfold polySmul; omega
          rw [hneg]; omega
        rw [hsub_mul]
        have h1 : polyMul N (polyProdHomog N (Part.partRevList τ N)) (alt N (Part.lamPlusDelta N ν)) (Part.lamPlusDelta N lam) = 0 := by
          rw [iterated_pieri_eval N _ lam ν hlamN hνN]
          rw [Part.K_skew_partRevList_trunc lam ν τ N (min K N) hKN (hKmin τ hτK hτN)]
          by_cases hpos : 0 < Part.K_skew lam ν (Part.partRevList τ (min K N))
          · exfalso
            have hb := Part.K_skew_col_height_bound hpos c
            rw [Part.partRevList_length] at hb; omega
          · have : Part.K_skew lam ν (Part.partRevList τ (min K N)) = 0 := by omega
            rw [this]; rfl
        rw [h1, polyMul_comm, polyMul_sumListInt_right]
        have hz : sumListInt (fun ρ => polyMul N (alt N (Part.lamPlusDelta N ν))
            (fun α => if ρ.size = μ.size ∧ domWeight N τ < domWeight N ρ then
              (Part.K_skew ρ Part.empty (Part.partRevList τ N) : Int) * schurPolyAux N μ.size f ρ α else 0)
            (Part.lamPlusDelta N lam)) (Part.subParts (Part.rectPart N μ.size)) =
          sumListInt (fun _ => 0) (Part.subParts (Part.rectPart N μ.size)) := by
          apply sumListInt_congr; intro ρ hρ
          by_cases hc : ρ.size = μ.size ∧ domWeight N τ < domWeight N ρ
          · by_cases hpos : 0 < Part.K_skew ρ Part.empty (Part.partRevList τ N)
            · have hρN := Part.val_eq_zero_of_mem_subParts_rectPart hρ
              have hρK : ∀ r, K ≤ r → ρ.val r = 0 := by
                rw [Part.K_skew_partRevList_trunc ρ Part.empty τ N (min K N) hKN (hKmin τ hτK hτN)] at hpos
                have hlen := Part.K_skew_empty_len_le hpos
                rw [Part.partRevList_length] at hlen
                intro r hr; exact hlen r (by omega)
              have hfn : (fun α => if ρ.size = μ.size ∧ domWeight N τ < domWeight N ρ then
                  (Part.K_skew ρ Part.empty (Part.partRevList τ N) : Int) * schurPolyAux N μ.size f ρ α else 0) =
                polySmul (Part.K_skew ρ Part.empty (Part.partRevList τ N) : Int) (schurPolyAux N μ.size f ρ) :=
                funext fun α => by rw [if_pos hc]; rfl
              rw [hfn, polyMul_comm, polyMul_smul_left]
              unfold polySmul
              rw [ihf ρ hρN hρK hc.1, Int.mul_zero]
            · have h0 : Part.K_skew ρ Part.empty (Part.partRevList τ N) = 0 := by omega
              have hfn : (fun α => if ρ.size = μ.size ∧ domWeight N τ < domWeight N ρ then
                  (Part.K_skew ρ Part.empty (Part.partRevList τ N) : Int) * schurPolyAux N μ.size f ρ α else 0) = polyZero :=
                funext fun α => by rw [if_pos hc, h0]; simp [polyZero]
              rw [hfn, polyMul_zero_right]
          · have hfn : (fun α => if ρ.size = μ.size ∧ domWeight N τ < domWeight N ρ then
                (Part.K_skew ρ Part.empty (Part.partRevList τ N) : Int) * schurPolyAux N μ.size f ρ α else 0) = polyZero :=
              funext fun α => if_neg hc
            rw [hfn, polyMul_zero_right]
        rw [hz, sumListInt_zero]; rfl
    apply hne
    rw [lrCoeff_comm hνN hμN]
    unfold lrCoeff schurPoly
    exact haux _ μ hμN hμK rfl

/-- Corollary: if `lrCoeff N lam ν μ ≠ 0`, `ν.val 0 ≤ m`, and `∀ r ≥ K, μ.val r = 0`, then `lam.val K ≤ m`! -/
theorem lrCoeff_row_bound {N m K : Nat} {lam ν μ : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (hμN : ∀ r, N ≤ r → μ.val r = 0) (hνw : ν.val 0 ≤ m) (hμK : ∀ r, K ≤ r → μ.val r = 0)
    (hne : lrCoeff N lam ν μ ≠ 0) :
    lam.val K ≤ m := by
  have hb := lrCoeff_col_height_bound hlamN hνN hμN hμK hne m
  have hνm : (Part.conj ν).val m = 0 := by
    by_cases hpos : 0 < (Part.conj ν).val m
    · exfalso
      have h1 : m < ν.val 0 := (Part.conj_lt_iff ν 0 m).mp hpos
      omega
    · omega
  rw [hνm, Nat.zero_add] at hb
  by_cases hle : lam.val K ≤ m
  · exact hle
  · exfalso
    have hlt : m < lam.val K := by omega
    have h2 : K < (Part.conj lam).val m := (Part.conj_lt_iff lam K m).mpr hlt
    omega

/-- Corollary (dual): if `lrCoeff N lam ν μ ≠ 0`, `∀ r ≥ m, ν.val r = 0`, and `μ.val 0 ≤ L`, then `lam.val m ≤ L`! -/
theorem lrCoeff_col_bound {N m L : Nat} {lam ν μ : Part}
    (hN : lam.size ≤ N)
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hνN : ∀ r, N ≤ r → ν.val r = 0)
    (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (hlam'N : ∀ r, N ≤ r → (Part.conj lam).val r = 0)
    (hν'N : ∀ r, N ≤ r → (Part.conj ν).val r = 0)
    (hμ'N : ∀ r, N ≤ r → (Part.conj μ).val r = 0)
    (hνm : ∀ r, m ≤ r → ν.val r = 0) (hμL : μ.val 0 ≤ L)
    (hne : lrCoeff N lam ν μ ≠ 0) :
    lam.val m ≤ L := by
  rw [← lrCoeff_conj hN hlamN hνN hμN hlam'N hν'N hμ'N] at hne
  have hν'w : (Part.conj ν).val 0 ≤ m := by
    by_cases hle : (Part.conj ν).val 0 ≤ m
    · exact hle
    · exfalso
      have hlt : m < (Part.conj ν).val 0 := by omega
      have h1 : 0 < ν.val m := (Part.conj_lt_iff ν m 0).mp hlt
      have := hνm m (Nat.le_refl m); omega
  have hμ'L : ∀ r, L ≤ r → (Part.conj μ).val r = 0 := fun r hr => by
    by_cases hpos : 0 < (Part.conj μ).val r
    · exfalso
      have h1 : r < μ.val 0 := (Part.conj_lt_iff μ 0 r).mp hpos
      omega
    · omega
  have hb := lrCoeff_row_bound hlam'N hν'N hμ'N hν'w hμ'L hne
  by_cases hle : lam.val m ≤ L
  · exact hle
  · exfalso
    have hlt : L < lam.val m := by omega
    have h1 : m < (Part.conj lam).val L := (Part.conj_lt_iff lam m L).mpr hlt
    omega

/-- Reverse list of the first `N` coordinates of a monomial `α : Nat → Nat`: `[α (N-1), ..., α 0]`. -/
def vecToRevList : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | k + 1, α => α k :: vecToRevList k α

/-- Skew Schur polynomial `skewSchur N lam μ α = K_skew lam μ [α (N-1), ..., α 0]`. -/
noncomputable def skewSchur (N : Nat) (lam μ : Part) : Poly :=
  fun α => (Part.K_skew lam μ (vecToRevList N α) : Int)

theorem vecToRevList_congr {N : Nat} {α β : Nat → Nat} (h : ∀ i < N, α i = β i) :
    vecToRevList N α = vecToRevList N β := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [vecToRevList, h k (Nat.lt_succ_self k), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem vecToRevList_upd_last (N : Nat) (β : Nat → Nat) (b : Nat) :
    vecToRevList (N + 1) (upd β N b) = b :: vecToRevList N β := by
  simp only [vecToRevList]
  have h1 : upd β N b N = b := by unfold upd; simp
  rw [h1]
  congr 1
  exact vecToRevList_congr (fun i hi => by unfold upd; rw [if_neg (Nat.ne_of_lt hi)])

open Classical in
/-- Vandermonde one-variable step:
    `alt (N + 1) δ_{N+1} α = ∑_{j=0}^N (-1)^j · [α N = j] · (e_{N-j} * alt N δ_N) α`! -/
theorem alt_succ_empty (N : Nat) (α : Nat → Nat) :
    alt (N + 1) (Part.lamPlusDelta (N + 1) Part.empty) α =
    if α N ≤ N then
      signPow (α N) * polyMul N (elemPoly N (N - α N)) (alt N (Part.lamPlusDelta N Part.empty)) α
    else 0 := by
  -- Both sides are `IsAlt N` (in the first `N` coordinates `0 .. N - 1`, holding `α N` fixed)!
  have hL_alt : IsAlt N (alt (N + 1) (Part.lamPlusDelta (N + 1) Part.empty)) := fun p hp β =>
    isAlt_alt (strictDec_lamPlusDelta (N + 1) Part.empty) p (Nat.lt_succ_of_lt hp) β
  have hR_alt : IsAlt N (fun β => if β N ≤ N then
      signPow (β N) * polyMul N (elemPoly N (N - β N)) (alt N (Part.lamPlusDelta N Part.empty)) β else 0) := by
    intro p hp β
    have hN : swapAdj p β N = β N := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
    dsimp only; rw [hN]
    by_cases hle : β N ≤ N
    · rw [if_pos hle, if_pos hle]
      rw [isAlt_polyMul (isSym_elemPoly N (N - β N)) (isAlt_alt (strictDec_lamPlusDelta N Part.empty)) p hp β, Int.mul_neg]
    · rw [if_neg hle, if_neg hle]; rfl
  -- Apply `isAlt_eq_of_strictDec` on `N` variables!
  apply isAlt_eq_of_strictDec hL_alt hR_alt
  intro γ hγ
  let lam := Part.ofStrictDec N γ hγ
  have hlamN := Part.ofStrictDec_ge N γ hγ
  have hlam_eq := Part.lamPlusDelta_ofStrictDec N γ hγ
  -- Evaluate `polyMul N (elemPoly N (N - γ N)) (alt N δ_N) γ` using `dual_pieri`:
  have hdp : ∀ k, polyMul N (elemPoly N k) (alt N (Part.lamPlusDelta N Part.empty)) γ =
      if Part.IsVertStrip lam Part.empty ∧ lam.size = k then 1 else 0 := by
    classical
    intro k
    rw [dual_pieri N k Part.empty (fun _ _ => rfl) γ]
    rw [Part.size_empty, Nat.zero_add]
    by_cases hc : Part.IsVertStrip lam Part.empty ∧ lam.size = k
    · rw [if_pos hc]
      have hmem : lam ∈ Part.subParts (Part.addKToAll N 1 Part.empty) :=
        (Part.mem_subParts_iff _ _).mpr (Part.le_addKToAll hlamN (fun r _ => (hc.1 r).2))
      rw [sumListInt_eq_single (Part.nodup_subParts _) lam hmem]
      · rw [if_pos hc, alt_lamPlusDelta_strictDec N lam hlamN γ hγ, if_pos rfl]
      · intro ρ hρ hne
        have hρN : ∀ r, N ≤ r → ρ.val r = 0 := fun r hr => by
          have := (Part.mem_subParts_iff _ _).mp hρ r; unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        by_cases hc' : Part.IsVertStrip ρ Part.empty ∧ ρ.size = k
        · rw [if_pos hc', alt_lamPlusDelta_strictDec N ρ hρN γ hγ, if_neg (Ne.symm hne)]
        · rw [if_neg hc']
    · rw [if_neg hc]
      have hz : sumListInt (fun ρ => if Part.IsVertStrip ρ Part.empty ∧ ρ.size = k then alt N (Part.lamPlusDelta N ρ) γ else 0)
          (Part.subParts (Part.addKToAll N 1 Part.empty)) =
        sumListInt (fun _ => 0) (Part.subParts (Part.addKToAll N 1 Part.empty)) := by
        apply sumListInt_congr; intro ρ hρ
        have hρN : ∀ r, N ≤ r → ρ.val r = 0 := fun r hr => by
          have := (Part.mem_subParts_iff _ _).mp hρ r; unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
        by_cases hc' : Part.IsVertStrip ρ Part.empty ∧ ρ.size = k
        · rw [if_pos hc', alt_lamPlusDelta_strictDec N ρ hρN γ hγ, if_neg (fun (h : lam = ρ) => hc (h ▸ hc'))]
        · rw [if_neg hc']
      rw [hz, sumListInt_zero]
  -- Characterize `sameMult (N + 1) γ δ_{N+1}` when `StrictDec N γ`!
  -- `δ_{N+1} i = N - i` for `i < N + 1` (exact set `{0, 1, ..., N}`).
  have hδ_mult : ∀ x, multN (N + 1) (Part.lamPlusDelta (N + 1) Part.empty) x = if x ≤ N then 1 else 0 := by
    intro x
    unfold multN
    have haux : ∀ m, m ≤ N + 1 →
        sumRange (fun i => if Part.lamPlusDelta (N + 1) Part.empty i = x then 1 else 0) m =
        if N + 1 - m ≤ x ∧ x ≤ N then 1 else 0 := by
      intro m hm
      induction m with
      | zero =>
        simp only [sumRange, Nat.sub_zero]
        rw [if_neg (by omega)]
      | succ k ihk =>
        rw [sumRange_succ, ihk (by omega)]
        have hval : Part.lamPlusDelta (N + 1) Part.empty k = N - k := by
          unfold Part.lamPlusDelta Part.empty; dsimp only; rw [if_pos (by omega)]; omega
        rw [hval]
        by_cases hx : N - k = x
        · rw [if_pos hx, if_neg (by omega), if_pos (by omega)]
        · rw [if_neg hx, Nat.add_zero]
          by_cases h1 : N + 1 - k ≤ x ∧ x ≤ N
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
    have h := haux (N + 1) (Nat.le_refl _)
    rw [Nat.sub_self] at h
    rw [h]
    by_cases hx : x ≤ N
    · rw [if_pos ⟨Nat.zero_le x, hx⟩, if_pos hx]
    · rw [if_neg (fun h => hx h.2), if_neg hx]
  -- Now compare `sameMult (N + 1) γ δ_{N+1}` with `γ N ≤ N ∧ IsVertStrip lam empty ∧ lam.size = N - γ N`!
  have hiff_sm : sameMult (N + 1) γ (Part.lamPlusDelta (N + 1) Part.empty) ↔
      γ N ≤ N ∧ Part.IsVertStrip lam Part.empty ∧ lam.size = N - γ N := by
    constructor
    · intro hsm
      have hd_le : γ N ≤ N := by
        have hpos : 0 < multN (N + 1) (Part.lamPlusDelta (N + 1) Part.empty) (γ N) := by
          rw [← hsm]; exact multN_pos_of_lt (Nat.lt_succ_self N) γ
        rw [hδ_mult] at hpos
        by_cases h : γ N ≤ N
        · exact h
        · rw [if_neg h] at hpos; omega
      have hγ_le : ∀ i < N, γ i ≤ N ∧ γ i ≠ γ N := by
        intro i hi
        have hpos : 0 < multN (N + 1) (Part.lamPlusDelta (N + 1) Part.empty) (γ i) := by
          rw [← hsm]; exact multN_pos_of_lt (Nat.lt_succ_of_lt hi) γ
        rw [hδ_mult] at hpos
        have hle : γ i ≤ N := by
          by_cases h : γ i ≤ N
          · exact h
          · rw [if_neg h] at hpos; omega
        have hne : γ i ≠ γ N := by
          intro heq
          have h2 := multN_ge_two_of_dup hi (Nat.lt_succ_self N) heq
          have h1 := multN_le_one_of_strictDec (strictDec_lamPlusDelta (N + 1) Part.empty) (γ i)
          rw [hsm (γ i)] at h2; omega
        exact ⟨hle, hne⟩
      have hγ_top : ∀ i < N, γ i ≤ N - i := by
        intro i hi
        induction i with
        | zero => exact (hγ_le 0 hi).1
        | succ k ihk =>
          have h1 := ihk (by omega)
          have h2 := hγ k hi
          omega
      have hvs : Part.IsVertStrip lam Part.empty := by
        intro r
        by_cases hr : r < N
        · have h1 : lam.val r + (N - 1 - r) = γ r := by
            have := hlam_eq r hr; unfold Part.lamPlusDelta at this; rw [if_pos hr] at this; exact this
          have h2 := hγ_top r hr
          change Part.empty.val r ≤ lam.val r ∧ lam.val r ≤ Part.empty.val r + 1
          unfold Part.empty; dsimp only; omega
        · rw [hlamN r (by omega)]; unfold Part.empty; dsimp only; omega
      have hsz : lam.size = N - γ N := by
        have hsum_all := sumRange_eq_of_sameMult (N + 1) γ (Part.lamPlusDelta (N + 1) Part.empty) hsm
        rw [sumRange_succ, sumRange_lamPlusDelta (N + 1) Part.empty (fun _ _ => rfl), Part.size_empty, Nat.zero_add] at hsum_all
        have hsum_γ : sumRange γ N = lam.size + sumRange (fun i => N - 1 - i) N := by
          rw [← sumRange_lamPlusDelta N lam hlamN]
          exact sumRange_congr (fun i hi => (hlam_eq i hi).symm)
        have hδ_diff : sumRange (fun i => N + 1 - 1 - i) (N + 1) = N + sumRange (fun i => N - 1 - i) N := by
          have hshift : ∀ m (g : Nat → Nat), sumRange g (m + 1) = g 0 + sumRange (fun i => g (i + 1)) m := by
            intro m g; induction m with
            | zero => simp [sumRange]
            | succ s ihs => rw [sumRange_succ, ihs, sumRange_succ]; omega
          rw [hshift N]
          have h0 : N + 1 - 1 - 0 = N := by omega
          rw [h0]; congr 1
          exact sumRange_congr (fun i hi => by omega)
        omega
      exact ⟨hd_le, hvs, hsz⟩
    · rintro ⟨hd_le, hvs, hsz⟩
      -- If `IsVertStrip lam empty` (`lam_i ∈ {0, 1}`) and `lam.size = N - γ N`,
      -- then `lam_i = 1` for `i < N - γ N` and `lam_i = 0` for `i ≥ N - γ N`!
      have hlam_form : ∀ i < N, lam.val i = if i < N - γ N then 1 else 0 := by
        -- Let `k = N - γ N`. Since `lam` is decreasing and `≤ 1` and has sum `k`:
        intro i hi
        have h01 : ∀ r, lam.val r ≤ 1 := fun r => by have := (hvs r).2; unfold Part.empty at this; dsimp only at this; omega
        by_cases hlt : i < N - γ N
        · rw [if_pos hlt]
          by_cases h1 : lam.val i = 1
          · exact h1
          · exfalso
            have h0 : lam.val i = 0 := by have := h01 i; omega
            have hall0 : ∀ r, i ≤ r → lam.val r = 0 := fun r hr => by have := lam.anti_le hr; omega
            have hsz_le : lam.size ≤ i := by
              rw [lam.size_eq_sumRange i hall0]
              have haux : ∀ m, sumRange lam.val m ≤ m := by
                intro m; induction m with
                | zero => simp [sumRange]
                | succ s ihs => rw [sumRange_succ]; have := h01 s; omega
              exact haux i
            omega
        · rw [if_neg hlt]
          by_cases h0 : lam.val i = 0
          · exact h0
          · exfalso
            have h1 : lam.val i = 1 := by have := h01 i; omega
            have hall1 : ∀ r ≤ i, lam.val r = 1 := fun r hr => by have := lam.anti_le hr; have := h01 r; omega
            have hsz_ge : i + 1 ≤ lam.size := by
              rw [lam.size_eq_sumRange N hlamN]
              have haux : ∀ m, m ≤ i + 1 → m ≤ sumRange lam.val m := by
                intro m hm; induction m with
                | zero => simp [sumRange]
                | succ s ihs => rw [sumRange_succ]; have := ihs (by omega); have := hall1 s (by omega); omega
              have hmono : ∀ a b, a ≤ b → sumRange lam.val a ≤ sumRange lam.val b := by
                intro a b hab
                induction b with
                | zero => rw [show a = 0 by omega]; exact Nat.le_refl 0
                | succ s ihs =>
                  by_cases h2 : a ≤ s
                  · rw [sumRange_succ]; have := ihs h2; omega
                  · rw [show a = s + 1 by omega]; exact Nat.le_refl _
              exact Nat.le_trans (haux (i + 1) (Nat.le_refl _)) (hmono (i + 1) N (by omega))
            omega
      -- Therefore `γ i = N - i` for `i < N - γ N`, and `γ i = N - 1 - i` for `N - γ N ≤ i < N`!
      have hγ_form : ∀ i < N, γ i = if i < N - γ N then N - i else N - 1 - i := by
        intro i hi
        have h1 := hlam_eq i hi; unfold Part.lamPlusDelta at h1; rw [if_pos hi, hlam_form i hi] at h1
        by_cases hlt : i < N - γ N
        · rw [if_pos hlt] at h1 ⊢; omega
        · rw [if_neg hlt] at h1 ⊢; omega
      have hzero_sr : ∀ m, sumRange (fun _ => 0) m = 0 := by
        intro m; induction m with | zero => rfl | succ k ihk => rw [sumRange_succ, ihk]
      intro x
      rw [hδ_mult x]
      unfold multN; rw [sumRange_succ]
      by_cases hx : x ≤ N
      · rw [if_pos hx]
        by_cases hxd : γ N = x
        · rw [if_pos hxd]
          have hz : sumRange (fun i => if γ i = x then 1 else 0) N = 0 := by
            have h0 : ∀ i < N, γ i ≠ x := fun i hi => by rw [hγ_form i hi]; by_cases h : i < N - γ N <;> simp [h] <;> omega
            rw [sumRange_congr (fun i hi => by rw [if_neg (h0 i hi)]), hzero_sr]
          rw [hz]
        · rw [if_neg hxd, Nat.add_zero]
          let i0 := if γ N < x then N - x else N - 1 - x
          have hi0_lt : i0 < N := by unfold i0; by_cases h : γ N < x <;> simp [h] <;> omega
          have hi0_eq : γ i0 = x := by
            rw [hγ_form i0 hi0_lt]; unfold i0
            by_cases h : γ N < x
            · rw [if_pos h, if_pos (by omega)]; omega
            · rw [if_neg h, if_neg (by omega)]; omega
          have huniq : ∀ i < N, i ≠ i0 → γ i ≠ x := fun i hi hne => by
            rw [hγ_form i hi]; unfold i0 at hne
            by_cases h1 : i < N - γ N <;> by_cases h2 : γ N < x <;> simp [h1, h2] at hne ⊢ <;> omega
          have hsingle : ∀ m, i0 < m → (∀ i < m, i ≠ i0 → γ i ≠ x) →
              sumRange (fun i => if γ i = x then 1 else 0) m = 1 := by
            intro m hm hu
            induction m with
            | zero => omega
            | succ k ihk =>
              rw [sumRange_succ]
              by_cases h1 : i0 < k
              · rw [ihk h1 (fun i hi hne => hu i (Nat.lt_succ_of_lt hi) hne), if_neg (hu k (Nat.lt_succ_self k) (by omega))]
              · have heq : i0 = k := by omega
                subst heq
                rw [if_pos hi0_eq]
                have hz0 : ∀ n, n ≤ i0 → sumRange (fun i => if γ i = x then 1 else 0) n = 0 := by
                  intro n hn; induction n with
                  | zero => rfl
                  | succ s ihs => rw [sumRange_succ, if_neg (hu s (by omega) (by omega)), ihs (by omega)]
                rw [hz0 i0 (Nat.le_refl _)]
          exact hsingle N hi0_lt huniq
      · rw [if_neg hx, if_neg (by omega), Nat.add_zero]
        have h0 : ∀ i < N, γ i ≠ x := fun i hi => by rw [hγ_form i hi]; by_cases h : i < N - γ N <;> simp [h] <;> omega
        rw [sumRange_congr (fun i hi => by rw [if_neg (h0 i hi)]), hzero_sr]
  -- Now finish `alt_succ_empty`:
  by_cases hsm : sameMult (N + 1) γ (Part.lamPlusDelta (N + 1) Part.empty)
  · obtain ⟨hd_le, hvs, hsz⟩ := hiff_sm.mp hsm
    rw [if_pos hd_le, hdp (N - γ N), if_pos ⟨hvs, hsz⟩, Int.mul_one]
    unfold alt; rw [if_pos hsm]
    -- Show `invCount (N + 1) γ = γ N`!
    have hinv : invCount (N + 1) γ = γ N := by
      unfold invCount; rw [sumRange_succ]
      have hpre : invCount N γ = 0 := invCount_eq_zero_of_strictDec hγ
      unfold invCount at hpre; rw [hpre, Nat.zero_add]
      -- Count `i < N` with `γ i < γ N`: those are `i = N - γ N .. N - 1`, exact count `γ N`!
      have h01 : ∀ r, lam.val r ≤ 1 := fun r => by have := (hvs r).2; unfold Part.empty at this; dsimp only at this; omega
      have hlam_form : ∀ i < N, lam.val i = if i < N - γ N then 1 else 0 := by
        intro i hi
        by_cases hlt : i < N - γ N
        · rw [if_pos hlt]
          by_cases h1 : lam.val i = 1
          · exact h1
          · exfalso
            have h0 : lam.val i = 0 := by have := h01 i; omega
            have hall0 : ∀ r, i ≤ r → lam.val r = 0 := fun r hr => by have := lam.anti_le hr; omega
            have hsz_le : lam.size ≤ i := by
              rw [lam.size_eq_sumRange i hall0]
              have haux : ∀ m, sumRange lam.val m ≤ m := by
                intro m; induction m with | zero => simp [sumRange] | succ s ihs => rw [sumRange_succ]; have := h01 s; omega
              exact haux i
            omega
        · rw [if_neg hlt]
          by_cases h0 : lam.val i = 0
          · exact h0
          · exfalso
            have h1 : lam.val i = 1 := by have := h01 i; omega
            have hall1 : ∀ r ≤ i, lam.val r = 1 := fun r hr => by have := lam.anti_le hr; have := h01 r; omega
            have hsz_ge : i + 1 ≤ lam.size := by
              rw [lam.size_eq_sumRange N hlamN]
              have haux : ∀ m, m ≤ i + 1 → m ≤ sumRange lam.val m := by
                intro m hm; induction m with | zero => simp [sumRange] | succ s ihs => rw [sumRange_succ]; have := ihs (by omega); have := hall1 s (by omega); omega
              have hmono : ∀ a b, a ≤ b → sumRange lam.val a ≤ sumRange lam.val b := by
                intro a b hab
                induction b with
                | zero => rw [show a = 0 by omega]; exact Nat.le_refl 0
                | succ s ihs =>
                  by_cases h2 : a ≤ s
                  · rw [sumRange_succ]; have := ihs h2; omega
                  · rw [show a = s + 1 by omega]; exact Nat.le_refl _
              exact Nat.le_trans (haux (i + 1) (Nat.le_refl _)) (hmono (i + 1) N (by omega))
            omega
      have hγ_lt : ∀ i < N, (γ i < γ N) ↔ N - γ N ≤ i := by
        intro i hi
        have h1 := hlam_eq i hi; unfold Part.lamPlusDelta at h1; rw [if_pos hi, hlam_form i hi] at h1
        by_cases hlt : i < N - γ N
        · rw [if_pos hlt] at h1; constructor <;> omega
        · rw [if_neg hlt] at h1; constructor <;> omega
      have hcongr : sumRange (fun i => if γ i < γ N then 1 else 0) N =
          sumRange (fun i => if N - γ N ≤ i then 1 else 0) N :=
        sumRange_congr (fun i hi => by
          by_cases h : N - γ N ≤ i
          · rw [if_pos ((hγ_lt i hi).mpr h), if_pos h]
          · rw [if_neg (fun h' => h ((hγ_lt i hi).mp h')), if_neg h])
      rw [hcongr]
      have hcnt : ∀ m k, k ≤ m → sumRange (fun i => if k ≤ i then 1 else 0) m = m - k := by
        intro m k hkm
        induction m with
        | zero => simp [sumRange]
        | succ r ihr =>
          rw [sumRange_succ]
          by_cases h1 : k ≤ r
          · rw [if_pos h1, ihr h1]; omega
          · rw [if_neg h1, Nat.add_zero]
            have hz : ∀ n, n ≤ k → sumRange (fun i => if k ≤ i then 1 else 0) n = 0 := by
              intro n hn; induction n with | zero => rfl | succ s ihs => rw [sumRange_succ, if_neg (by omega), ihs (by omega)]
            rw [hz r (by omega)]; omega
      have := hcnt N (N - γ N) (Nat.sub_le N (γ N))
      omega
    rw [hinv]
  · by_cases hd_le : γ N ≤ N
    · rw [if_pos hd_le, hdp (N - γ N)]
      have hnot : ¬ (Part.IsVertStrip lam Part.empty ∧ lam.size = N - γ N) := fun hc => hsm (hiff_sm.mpr ⟨hd_le, hc.1, hc.2⟩)
      rw [if_neg hnot, Int.mul_zero]
      unfold alt; rw [if_neg hsm]
    · rw [if_neg hd_le]; unfold alt; rw [if_neg hsm]

open Classical in
/-- Combinatorial branching cancellation lemma:
    for `lam` (`∀ r ≥ N, lam_r = 0`), `ν` (`∀ r ≥ N + 1, ν_r = 0`), and `α` (`StrictDec N α` with `lam = ofStrictDec N α`),
    `∑_{μ ⊆ ν} (if IsHorizStrip ν μ ∧ IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
                then signPow (N - (lam.size - μ.size)) else 0) = alt (N + 1) (ν + δ_{N+1}) α`! -/
theorem branching_combinatorial_identity (N : Nat) (ν : Part) (hνN : ∀ r, N + 1 ≤ r → ν.val r = 0)
    (α : Nat → Nat) (hα : StrictDec N α) :
    let lam := Part.ofStrictDec N α hα
    sumListInt (fun μ =>
      if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
      then signPow (N - (lam.size - μ.size)) else 0) (Part.subParts ν) =
    alt (N + 1) (Part.lamPlusDelta (N + 1) ν) α := by
  intro lam
  have hlamN := Part.ofStrictDec_ge N α hα
  have hlam_eq := Part.lamPlusDelta_ofStrictDec N α hα
  -- Helper: check if there exists a free index `i < N` where `max (ν_{i+1}) (lam_i - 1) < min (ν_i) (lam_i)`.
  -- Case 1: `∃ i < N, max (ν.val (i+1)) (lam.val i - 1) < min (ν.val i) (lam.val i)`:
  --   LHS = 0 (by involution toggling `μ_i`!) AND RHS = 0 (since `lam_i` is neither `ν_i + 1` nor `ν_{i+1}`!).
  -- Case 2: `∀ i < N, min (ν.val i) (lam.val i) ≤ max (ν.val (i+1)) (lam.val i - 1)`:
  --   Subcase 2a: `∃ i < N, min (ν.val i) (lam.val i) < max (ν.val (i+1)) (lam.val i - 1)` → NO valid `μ`, LHS = 0 = RHS!
  --   Subcase 2b: `∀ i < N, min (ν.val i) (lam.val i) = max (ν.val (i+1)) (lam.val i - 1)` →
  --     there is a UNIQUE cutoff `r ≤ N` with `lam_i = ν_i + 1` for `i < r` and `lam_i = ν_{i+1}` for `i ≥ r`,
  --     and a UNIQUE `μ` (`μ_i = ν_i` for `i < r`, `μ_i = ν_{i+1}` for `i ≥ r`), giving LHS = RHS!
  -- First, characterize when `sameMult (N + 1) α (ν + δ_{N+1})` holds!
  have hRHS_char : sameMult (N + 1) α (Part.lamPlusDelta (N + 1) ν) ↔
      ∃ r ≤ N, (∀ i < N, lam.val i = if i < r then ν.val i + 1 else ν.val (i + 1)) ∧
               α N = ν.val r + (N - r) := by
    constructor
    · intro hsm
      -- `α N` must appear in `ν + δ_{N+1}` at some unique `r < N + 1`:
      have hpos : 0 < multN (N + 1) (Part.lamPlusDelta (N + 1) ν) (α N) := by
        rw [← hsm]; exact multN_pos_of_lt (Nat.lt_succ_self N) α
      obtain ⟨r, hr, hαN⟩ := multN_pos_iff.mp hpos
      unfold Part.lamPlusDelta at hαN; rw [if_pos hr] at hαN
      have hrN : r ≤ N := Nat.le_of_lt_succ hr
      -- Define `v : Nat → Nat` by deleting index `r` from `ν + δ_{N+1}`:
      let v : Nat → Nat := fun i => if i < r then Part.lamPlusDelta (N + 1) ν i else Part.lamPlusDelta (N + 1) ν (i + 1)
      have hv_sd : StrictDec N v := by
        intro i hi; unfold v
        have hsd := strictDec_lamPlusDelta (N + 1) ν
        by_cases h1 : i + 1 < r
        · rw [if_pos h1, if_pos (by omega)]; exact hsd i (by omega)
        · by_cases h2 : i < r
          · rw [if_neg h1, if_pos h2]
            exact strictDec_lt hsd i (i + 2) (by omega) (by omega)
          · rw [if_neg h1, if_neg h2]; exact hsd (i + 1) (by omega)
      have hsm_N : sameMult N α v := by
        intro x
        have hx := hsm x
        unfold multN at hx ⊢
        rw [sumRange_succ] at hx
        -- Split `sumRange (fun i => if (ν+δ)_{N+1} i = x then 1 else 0) (N + 1)` at `r`!
        have hsplit_r : ∀ (m : Nat), r < m →
            sumRange (fun i => if Part.lamPlusDelta (N + 1) ν i = x then 1 else 0) m =
            (if Part.lamPlusDelta (N + 1) ν r = x then 1 else 0) +
            sumRange (fun i => if v i = x then 1 else 0) (m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ihk =>
            rw [sumRange_succ]
            by_cases hrk : r < k
            · rw [ihk hrk]
              have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
              rw [hk1, sumRange_succ]
              have hv_k : v (k - 1) = Part.lamPlusDelta (N + 1) ν k := by
                unfold v; rw [if_neg (by omega)]; congr 1; omega
              rw [hv_k]; omega
            · have heq : r = k := by omega
              subst heq
              have hpre : sumRange (fun i => if Part.lamPlusDelta (N + 1) ν i = x then 1 else 0) r =
                  sumRange (fun i => if v i = x then 1 else 0) r :=
                sumRange_congr (fun i hi => by unfold v; rw [if_pos hi])
              rw [hpre, Nat.add_sub_cancel]; omega
        rw [hsplit_r (N + 1) hr] at hx
        have h1 : Part.lamPlusDelta (N + 1) ν r = α N := by unfold Part.lamPlusDelta; rw [if_pos hr]; exact hαN
        rw [h1] at hx
        have : N + 1 - 1 = N := Nat.add_sub_cancel N 1
        rw [this] at hx
        omega
      have heq_lt := eq_of_sameMult_of_strictDec hα hv_sd hsm_N
      refine ⟨r, hrN, fun i hi => ?_, by omega⟩
      have h1 := heq_lt i hi
      have h2 : lam.val i + (N - 1 - i) = α i := by
        have := hlam_eq i hi; unfold Part.lamPlusDelta at this; rw [if_pos hi] at this; exact this
      change lam.val i = if i < r then ν.val i + 1 else ν.val (i + 1)
      unfold v Part.lamPlusDelta at h1
      by_cases hir : i < r
      · rw [if_pos hir, if_pos (by omega)] at h1; rw [if_pos hir]; omega
      · rw [if_neg hir, if_pos (by omega)] at h1; rw [if_neg hir]; omega
    · rintro ⟨r, hrN, hlam_f, hαN⟩
      let v : Nat → Nat := fun i => if i < r then Part.lamPlusDelta (N + 1) ν i else Part.lamPlusDelta (N + 1) ν (i + 1)
      have hα_eq : ∀ i < N, α i = v i := by
        intro i hi
        have h2 := hlam_eq i hi
        have h3 : lam.val i = if i < r then ν.val i + 1 else ν.val (i + 1) := hlam_f i hi
        unfold v Part.lamPlusDelta at h2 ⊢
        rw [if_pos hi, h3] at h2
        by_cases hir : i < r
        · rw [if_pos hir] at h2; rw [if_pos hir, if_pos (by omega)]; omega
        · rw [if_neg hir] at h2; rw [if_neg hir, if_pos (by omega)]; omega
      intro x
      unfold multN; rw [sumRange_succ]
      have hsplit_r : ∀ (m : Nat), r < m →
          sumRange (fun i => if Part.lamPlusDelta (N + 1) ν i = x then 1 else 0) m =
          (if Part.lamPlusDelta (N + 1) ν r = x then 1 else 0) +
          sumRange (fun i => if v i = x then 1 else 0) (m - 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ihk =>
          rw [sumRange_succ]
          by_cases hrk : r < k
          · rw [ihk hrk]
            have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [hk1, sumRange_succ]
            have hv_k : v (k - 1) = Part.lamPlusDelta (N + 1) ν k := by
              unfold v; rw [if_neg (by omega)]; congr 1; omega
            rw [hv_k]; omega
          · have heq : r = k := by omega
            subst heq
            have hpre : sumRange (fun i => if Part.lamPlusDelta (N + 1) ν i = x then 1 else 0) r =
                sumRange (fun i => if v i = x then 1 else 0) r :=
              sumRange_congr (fun i hi => by unfold v; rw [if_pos hi])
            rw [hpre, Nat.add_sub_cancel]; omega
      rw [hsplit_r (N + 1) (Nat.lt_succ_of_le hrN)]
      have h1 : Part.lamPlusDelta (N + 1) ν r = α N := by unfold Part.lamPlusDelta; rw [if_pos (Nat.lt_succ_of_le hrN)]; omega
      rw [h1, Nat.add_sub_cancel]
      have hcongr : sumRange (fun i => if α i = x then 1 else 0) N = sumRange (fun i => if v i = x then 1 else 0) N :=
        sumRange_congr (fun i hi => by rw [hα_eq i hi])
      rw [hcongr]; omega
  -- Now split on whether `∃ i < N, max (ν.val (i+1)) (lam.val i - 1) < min (ν.val i) (lam.val i)`!
  by_cases hfree : ∃ i < N, max (ν.val (i + 1)) (lam.val i - 1) < min (ν.val i) (lam.val i)
  · obtain ⟨i0, hi0N, hlt0⟩ := hfree
    -- RHS = 0:
    have hRHS0 : alt (N + 1) (Part.lamPlusDelta (N + 1) ν) α = 0 := by
      unfold alt
      have hnsm : ¬ sameMult (N + 1) α (Part.lamPlusDelta (N + 1) ν) := by
        intro hsm
        obtain ⟨r, _, hlam_f, _⟩ := hRHS_char.mp hsm
        have h1 := hlam_f i0 hi0N
        by_cases h : i0 < r
        · rw [if_pos h] at h1; omega
        · rw [if_neg h] at h1; omega
      rw [if_neg hnsm]
    rw [hRHS0]
    -- LHS = 0 by toggling `μ.val i0` between `min (ν.val i0) (lam.val i0)` and `min (ν.val i0) (lam.val i0) - 1`!
    let hi0 := min (ν.val i0) (lam.val i0)
    let toggle : Part → Part := fun μ =>
      if h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N then
        if hhi0 : μ.val i0 = hi0 then
          { val := fun r => if r = i0 then hi0 - 1 else μ.val r
            anti := fun r => by
              dsimp only
              by_cases h1 : r + 1 = i0
              · rw [if_pos h1, if_neg (by omega)]; have := μ.anti r; rw [h1, hhi0] at this; omega
              · by_cases h2 : r = i0
                · rw [if_neg h1, if_pos h2]; subst h2
                  have hμ_next : μ.val (r + 1) ≤ ν.val (r + 1) := (h.1 (r + 1)).1
                  unfold hi0; omega
                · rw [if_neg h1, if_neg h2]; exact μ.anti r
            bound := ⟨N, fun r hr => by
              dsimp only; rw [if_neg (by omega)]
              have h1 := (h.2.1 r).1; rw [hlamN r hr] at h1; omega⟩ }
        else
          { val := fun r => if r = i0 then hi0 else μ.val r
            anti := fun r => by
              dsimp only
              by_cases h1 : r + 1 = i0
              · rw [if_pos h1, if_neg (by omega)]
                have hν_r : ν.val i0 ≤ μ.val r := by rw [← h1]; exact (h.1 r).2
                unfold hi0; omega
              · by_cases h2 : r = i0
                · rw [if_neg h1, if_pos h2]; subst h2
                  have := μ.anti r; have := (h.1 r).1; have := (h.2.1 r).1; unfold hi0; omega
                · rw [if_neg h1, if_neg h2]; exact μ.anti r
            bound := ⟨N, fun r hr => by
              dsimp only; rw [if_neg (by omega)]
              have h1 := (h.2.1 r).1; rw [hlamN r hr] at h1; omega⟩ }
      else μ
    have htv : ∀ μ, (h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N) →
        (Part.IsHorizStrip ν (toggle μ) ∧ Part.IsVertStrip lam (toggle μ) ∧ lam.size ≤ (toggle μ).size + N ∧ ν.size + N = lam.size + α N) ∧
        toggle (toggle μ) = μ ∧
        signPow (N - (lam.size - (toggle μ).size)) = -signPow (N - (lam.size - μ.size)) := by
      intro μ h
      have hμN : ∀ r, N ≤ r → μ.val r = 0 := fun r hr => by have h1 := (h.2.1 r).1; rw [hlamN r hr] at h1; omega
      have hμ_bounds : hi0 - 1 ≤ μ.val i0 ∧ μ.val i0 ≤ hi0 := by
        have h1 := h.1 i0; have h2 := h.2.1 i0; unfold hi0; omega
      by_cases hhi : μ.val i0 = hi0
      · have htval : ∀ r, (toggle μ).val r = if r = i0 then hi0 - 1 else μ.val r := fun r => by
          unfold toggle; rw [dif_pos h, dif_pos hhi]
        have htN : ∀ r, N ≤ r → (toggle μ).val r = 0 := fun r hr => by rw [htval, if_neg (by omega)]; exact hμN r hr
        have hhs' : Part.IsHorizStrip ν (toggle μ) := by
          intro r; rw [htval r]
          have hr := h.1 r
          by_cases h1 : r = i0
          · subst h1; rw [if_pos rfl]; unfold hi0; omega
          · rw [if_neg h1]; exact hr
        have hvs' : Part.IsVertStrip lam (toggle μ) := by
          intro r; rw [htval r]
          have hr := h.2.1 r
          by_cases h1 : r = i0
          · subst h1; rw [if_pos rfl]; unfold hi0; omega
          · rw [if_neg h1]; exact hr
        have hsz : μ.size = (toggle μ).size + 1 := by
          rw [μ.size_eq_sumRange N hμN, (toggle μ).size_eq_sumRange N htN]
          have hdiff : ∀ m, (i0 < m → sumRange μ.val m = sumRange (toggle μ).val m + 1) ∧
                            (m ≤ i0 → sumRange μ.val m = sumRange (toggle μ).val m) := by
            intro m; induction m with
            | zero => simp [sumRange]
            | succ k ihk =>
              rw [sumRange_succ, sumRange_succ, htval k]
              constructor
              · intro hk
                by_cases h1 : i0 < k
                · rw [if_neg (by omega), ihk.1 h1]; omega
                · have hki : k = i0 := by omega
                  have h2 := ihk.2 (by omega)
                  rw [hki, if_pos rfl]; rw [hki] at h2; unfold hi0 at hhi ⊢; omega
              · intro hk; rw [if_neg (by omega), ihk.2 (by omega)]
          exact (hdiff N).1 hi0N
        have hlam_diff_lt : lam.size - μ.size < N := by
          have hhi0_eq : hi0 = lam.val i0 := by unfold hi0; omega
          rw [lam.size_eq_sumRange N hlamN, μ.size_eq_sumRange N hμN]
          have hadd : sumRange μ.val N + sumRange (fun r => lam.val r - μ.val r) N = sumRange lam.val N := by
            rw [← sumRange_add]; apply sumRange_congr; intro r _; have := (h.2.1 r).1; omega
          have hlt_N : sumRange (fun r => lam.val r - μ.val r) N < N := by
            have haux : ∀ m, (i0 < m → sumRange (fun r => lam.val r - μ.val r) m < m) ∧
                             (sumRange (fun r => lam.val r - μ.val r) m ≤ m) := by
              intro m; induction m with
              | zero => simp [sumRange]
              | succ k ihk =>
                rw [sumRange_succ]
                have hstep : lam.val k - μ.val k ≤ 1 := by have := (h.2.1 k).2; omega
                constructor
                · intro hk
                  by_cases h1 : i0 < k
                  · have := ihk.1 h1; omega
                  · have hki : k = i0 := by omega
                    have h2 := ihk.2; rw [hki] at h2
                    rw [hki, hhi, hhi0_eq, Nat.sub_self]; omega
                · have := ihk.2; omega
            exact (haux N).1 hi0N
          omega
        have hle_sz : μ.size ≤ lam.size := Part.size_le_of_le (fun r => (h.2.1 r).1)
        have hle_t : lam.size ≤ (toggle μ).size + N := by omega
        have hne' : ¬ ((toggle μ).val i0 = hi0) := by rw [htval, if_pos rfl]; omega
        have hinv : toggle (toggle μ) = μ := by
          apply Part.ext; intro r
          have h1 : (toggle (toggle μ)).val r = if r = i0 then hi0 else (toggle μ).val r := by
            unfold toggle; rw [dif_pos ⟨hhs', hvs', hle_t, h.2.2.2⟩, dif_neg hne']
          rw [h1, htval r]
          by_cases hr : r = i0
          · subst hr; rw [if_pos rfl]; exact hhi.symm
          · rw [if_neg hr, if_neg hr]
        have hsign : signPow (N - (lam.size - (toggle μ).size)) = -signPow (N - (lam.size - μ.size)) := by
          have heq : N - (lam.size - μ.size) = (N - (lam.size - (toggle μ).size)) + 1 := by omega
          rw [heq, signPow_succ]; omega
        exact ⟨⟨hhs', hvs', hle_t, h.2.2.2⟩, hinv, hsign⟩
      · have hlo : μ.val i0 = hi0 - 1 := by omega
        have htval : ∀ r, (toggle μ).val r = if r = i0 then hi0 else μ.val r := fun r => by
          unfold toggle; rw [dif_pos h, dif_neg hhi]
        have htN : ∀ r, N ≤ r → (toggle μ).val r = 0 := fun r hr => by rw [htval, if_neg (by omega)]; exact hμN r hr
        have hhs' : Part.IsHorizStrip ν (toggle μ) := by
          intro r; rw [htval r]
          have hr := h.1 r
          by_cases h1 : r = i0
          · subst h1; rw [if_pos rfl]; unfold hi0; omega
          · rw [if_neg h1]; exact hr
        have hvs' : Part.IsVertStrip lam (toggle μ) := by
          intro r; rw [htval r]
          have hr := h.2.1 r
          by_cases h1 : r = i0
          · subst h1; rw [if_pos rfl]; unfold hi0; omega
          · rw [if_neg h1]; exact hr
        have hsz : (toggle μ).size = μ.size + 1 := by
          rw [μ.size_eq_sumRange N hμN, (toggle μ).size_eq_sumRange N htN]
          have hdiff : ∀ m, (i0 < m → sumRange (toggle μ).val m = sumRange μ.val m + 1) ∧
                            (m ≤ i0 → sumRange (toggle μ).val m = sumRange μ.val m) := by
            intro m; induction m with
            | zero => simp [sumRange]
            | succ k ihk =>
              rw [sumRange_succ, sumRange_succ, htval k]
              constructor
              · intro hk
                by_cases h1 : i0 < k
                · rw [if_neg (by omega), ihk.1 h1]; omega
                · have hki : k = i0 := by omega
                  have h2 := ihk.2 (by omega)
                  rw [hki, if_pos rfl]; rw [hki] at h2; unfold hi0 at hlo ⊢; omega
              · intro hk; rw [if_neg (by omega), ihk.2 (by omega)]
          exact (hdiff N).1 hi0N
        have hle_sz : (toggle μ).size ≤ lam.size := Part.size_le_of_le (fun r => (hvs' r).1)
        have hle_t : lam.size ≤ (toggle μ).size + N := by omega
        have hhi' : (toggle μ).val i0 = hi0 := by rw [htval, if_pos rfl]
        have hinv : toggle (toggle μ) = μ := by
          apply Part.ext; intro r
          have h1 : (toggle (toggle μ)).val r = if r = i0 then hi0 - 1 else (toggle μ).val r := by
            unfold toggle; rw [dif_pos ⟨hhs', hvs', hle_t, h.2.2.2⟩, dif_pos hhi']
          rw [h1, htval r]
          by_cases hr : r = i0
          · subst hr; rw [if_pos rfl]; exact hlo.symm
          · rw [if_neg hr, if_neg hr]
        have hsign : signPow (N - (lam.size - (toggle μ).size)) = -signPow (N - (lam.size - μ.size)) := by
          have heq : N - (lam.size - (toggle μ).size) = (N - (lam.size - μ.size)) + 1 := by omega
          rw [heq, signPow_succ]
        exact ⟨⟨hhs', hvs', hle_t, h.2.2.2⟩, hinv, hsign⟩
    apply sumListInt_eq_zero_of_invol (Part.subParts ν) (Part.nodup_subParts ν) _ toggle
    · intro μ _ hne
      by_cases h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
      · exact (Part.mem_subParts_iff _ _).mpr (fun r => ((htv μ h).1.1 r).1)
      · exfalso; rw [if_neg h] at hne; exact hne rfl
    · intro μ _ hne
      by_cases h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
      · exact (htv μ h).2.1
      · exfalso; rw [if_neg h] at hne; exact hne rfl
    · intro μ _ hne
      by_cases h : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
      · have hv := htv μ h; rw [if_pos hv.1, if_pos h]; exact hv.2.2
      · exfalso; rw [if_neg h] at hne; exact hne rfl
  · -- No free index: `∀ i < N, min (ν.val i) (lam.val i) ≤ max (ν.val (i + 1)) (lam.val i - 1)`!
    have hnofree : ∀ i < N, min (ν.val i) (lam.val i) ≤ max (ν.val (i + 1)) (lam.val i - 1) := by
      intro i hi; by_cases h : min (ν.val i) (lam.val i) ≤ max (ν.val (i + 1)) (lam.val i - 1)
      · exact h
      · exact absurd ⟨i, hi, by omega⟩ hfree
    by_cases hsm : sameMult (N + 1) α (Part.lamPlusDelta (N + 1) ν)
    · obtain ⟨r, hrN, hlam_f, hαN⟩ := hRHS_char.mp hsm
      -- Unique valid `μ0`: `μ0_i = if i < r then ν_i else ν_{i+1}` (for `i < N`, `0` for `i ≥ N`)!
      let μ0 : Part :=
        { val := fun i => if i < N then (if i < r then ν.val i else ν.val (i + 1)) else 0
          anti := fun i => by
            dsimp only
            by_cases h1 : i + 1 < N
            · rw [if_pos h1, if_pos (Nat.lt_of_succ_lt h1)]
              by_cases h2 : i + 1 < r
              · rw [if_pos h2, if_pos (Nat.lt_of_succ_lt h2)]; exact ν.anti i
              · by_cases h3 : i < r
                · rw [if_neg h2, if_pos h3]; exact ν.anti_le (by omega)
                · rw [if_neg h2, if_neg h3]; exact ν.anti (i + 1)
            · rw [if_neg h1]; exact Nat.zero_le _
          bound := ⟨N, fun i hi => by dsimp only; rw [if_neg (by omega)]⟩ }
      have hμ0N : ∀ i, N ≤ i → μ0.val i = 0 := fun i hi => by unfold μ0; dsimp only; rw [if_neg (by omega)]
      have hμ0_hs : Part.IsHorizStrip ν μ0 := by
        intro i; unfold μ0; dsimp only
        by_cases hi : i < N
        · rw [if_pos hi]
          by_cases hir : i < r
          · rw [if_pos hir]; exact ⟨Nat.le_refl _, ν.anti i⟩
          · rw [if_neg hir]; exact ⟨ν.anti i, Nat.le_refl _⟩
        · rw [if_neg hi]; exact ⟨Nat.zero_le _, by rw [hνN (i + 1) (by omega)]; exact Nat.le_refl 0⟩
      have hμ0_vs : Part.IsVertStrip lam μ0 := by
        intro i; unfold μ0; dsimp only
        by_cases hi : i < N
        · rw [if_pos hi]
          have hlf : lam.val i = if i < r then ν.val i + 1 else ν.val (i + 1) := hlam_f i hi
          rw [hlf]
          by_cases hir : i < r
          · rw [if_pos hir, if_pos hir]; omega
          · rw [if_neg hir, if_neg hir]; omega
        · rw [if_neg hi, hlamN i (by omega)]; omega
      have hdiff_sz : lam.size = μ0.size + r := by
        rw [lam.size_eq_sumRange N hlamN, μ0.size_eq_sumRange N hμ0N]
        have haux : ∀ m ≤ N, sumRange lam.val m = sumRange μ0.val m + min m r := by
          intro m hm; induction m with
          | zero => simp [sumRange]
          | succ k ihk =>
            rw [sumRange_succ, sumRange_succ, ihk (by omega)]
            have hlf : lam.val k = if k < r then ν.val k + 1 else ν.val (k + 1) := hlam_f k (by omega)
            rw [hlf]
            unfold μ0; dsimp only; rw [if_pos (Nat.lt_of_succ_le hm)]
            by_cases hkr : k < r
            · rw [if_pos hkr, if_pos hkr]; omega
            · rw [if_neg hkr, if_neg hkr]; omega
        have := haux N (Nat.le_refl N); omega
      have hν_sz : ν.size = μ0.size + ν.val r := by
        rw [ν.size_eq_sumRange (N + 1) hνN, μ0.size_eq_sumRange N hμ0N]
        have haux : ∀ m ≤ N, (r ≤ m → sumRange ν.val (m + 1) = sumRange μ0.val m + ν.val r) ∧
                             (m < r → sumRange ν.val m = sumRange μ0.val m) := by
          intro m hm; induction m with
          | zero =>
            constructor
            · intro hr0; rw [show r = 0 by omega]; simp [sumRange]
            · intro _; simp [sumRange]
          | succ k ihk =>
            constructor
            · intro hrk
              rw [sumRange_succ ν.val (k + 1), sumRange_succ μ0.val k]
              by_cases h1 : r ≤ k
              · rw [(ihk (by omega)).1 h1]
                unfold μ0; dsimp only; rw [if_pos (Nat.lt_of_succ_le hm), if_neg (by omega)]; omega
              · have heq : r = k + 1 := by omega
                rw [sumRange_succ ν.val k, (ihk (by omega)).2 (by omega)]
                unfold μ0; dsimp only; rw [if_pos (Nat.lt_of_succ_le hm), if_pos (by omega), heq]
            · intro hrk
              rw [sumRange_succ ν.val k, sumRange_succ μ0.val k, (ihk (by omega)).2 (by omega)]
              unfold μ0; dsimp only; rw [if_pos (Nat.lt_of_succ_le hm), if_pos (by omega)]
        exact (haux N (Nat.le_refl N)).1 hrN
      have hmem0 : μ0 ∈ Part.subParts ν := (Part.mem_subParts_iff _ _).mpr (fun i => (hμ0_hs i).1)
      rw [sumListInt_eq_single (Part.nodup_subParts ν) μ0 hmem0]
      · rw [if_pos ⟨hμ0_hs, hμ0_vs, by omega, by omega⟩]
        unfold alt; rw [if_pos hsm]
        have hinv : invCount (N + 1) α = N - r := by
          unfold invCount; rw [sumRange_succ]
          have hpre : invCount N α = 0 := invCount_eq_zero_of_strictDec hα
          unfold invCount at hpre; rw [hpre, Nat.zero_add]
          have hlt_iff : ∀ i < N, (α i < α N) ↔ r ≤ i := by
            intro i hi
            have h1 := hlam_eq i hi; have hlf : lam.val i = if i < r then ν.val i + 1 else ν.val (i + 1) := hlam_f i hi
            unfold Part.lamPlusDelta at h1; rw [if_pos hi, hlf] at h1
            by_cases hir : i < r
            · rw [if_pos hir] at h1
              have hν_le : ν.val r ≤ ν.val i := ν.anti_le (by omega)
              constructor <;> omega
            · rw [if_neg hir] at h1
              have hν_le : ν.val (i + 1) ≤ ν.val r := ν.anti_le (by omega)
              constructor <;> omega
          have hcongr : sumRange (fun i => if α i < α N then 1 else 0) N =
              sumRange (fun i => if r ≤ i then 1 else 0) N :=
            sumRange_congr (fun i hi => by
              by_cases h : r ≤ i
              · rw [if_pos ((hlt_iff i hi).mpr h), if_pos h]
              · rw [if_neg (fun h' => h ((hlt_iff i hi).mp h')), if_neg h])
          rw [hcongr]
          have hcnt : ∀ m k, k ≤ m → sumRange (fun i => if k ≤ i then 1 else 0) m = m - k := by
            intro m k hkm; induction m with
            | zero => simp [sumRange]
            | succ s ihs =>
              rw [sumRange_succ]
              by_cases h1 : k ≤ s
              · rw [if_pos h1, ihs h1]; omega
              · rw [if_neg h1, Nat.add_zero]
                have hz : ∀ n, n ≤ k → sumRange (fun i => if k ≤ i then 1 else 0) n = 0 := by
                  intro n hn; induction n with | zero => rfl | succ t iht => rw [sumRange_succ, if_neg (by omega), iht (by omega)]
                rw [hz s (by omega)]; omega
          exact hcnt N r hrN
        rw [hinv, show N - (lam.size - μ0.size) = N - r by omega]
      · intro μ _ hne
        by_cases hc : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
        · exfalso; apply hne; apply Part.ext; intro i
          unfold μ0; dsimp only
          by_cases hi : i < N
          · rw [if_pos hi]
            have h1 := hc.1 i; have h2 := hc.2.1 i; have h3 : lam.val i = if i < r then ν.val i + 1 else ν.val (i + 1) := hlam_f i hi
            by_cases hir : i < r
            · rw [if_pos hir] at h3 ⊢; omega
            · rw [if_neg hir] at h3 ⊢; omega
          · rw [if_neg hi]; have h1 := (hc.2.1 i).1; rw [hlamN i (by omega)] at h1; omega
        · rw [if_neg hc]
    · -- `¬ sameMult (N + 1) α (ν + δ_{N+1})`: RHS = 0, AND no valid `μ` exists so LHS = 0!
      unfold alt; rw [if_neg hsm]
      have hz : sumListInt (fun μ =>
          if Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
          then signPow (N - (lam.size - μ.size)) else 0) (Part.subParts ν) =
        sumListInt (fun _ => 0) (Part.subParts ν) := by
        apply sumListInt_congr; intro μ _
        by_cases hc : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + N ∧ ν.size + N = lam.size + α N
        · exfalso; apply hsm; rw [hRHS_char]
          -- For every `i < N`, `hc` + `hnofree i hi` forces EITHER `lam_i = ν_i + 1` OR `lam_i = ν_{i+1}`!
          have heither : ∀ i < N, lam.val i = ν.val i + 1 ∨ lam.val i = ν.val (i + 1) := by
            intro i hi
            have h1 := hc.1 i; have h2 := hc.2.1 i; have h3 := hnofree i hi
            omega
          -- Adjacent step: `lam.val (k + 1) = ν.val (k + 1) + 1 → lam.val k = ν.val k + 1`, hence monotone for all `i < j`!
          have hmono_adj : ∀ k, k + 1 < N → lam.val (k + 1) = ν.val (k + 1) + 1 → lam.val k = ν.val k + 1 := by
            intro k hk hlk1
            rcases heither k (by omega) with h | h
            · exact h
            · exfalso; have := lam.anti k; omega
          have hmono_cut : ∀ i j, i < j → j < N → lam.val j = ν.val j + 1 → lam.val i = ν.val i + 1 := by
            intro i j hij hj hlj
            induction j with
            | zero => omega
            | succ s ihs =>
              have hls := hmono_adj s hj hlj
              by_cases his : i = s
              · subst his; exact hls
              · exact ihs (by omega) (by omega) hls
          -- Find first `i < N` with `lam_i ≠ ν_i + 1`, or `r = N` if none!
          have hcut : ∃ r ≤ N, ∀ i < N, lam.val i = if i < r then ν.val i + 1 else ν.val (i + 1) := by
            have haux : ∀ m ≤ N, (∀ i < m, lam.val i = ν.val i + 1) ∨
                ∃ r < m, (∀ i < r, lam.val i = ν.val i + 1) ∧ lam.val r ≠ ν.val r + 1 := by
              intro m hm; induction m with
              | zero => exact Or.inl (fun _ h => by omega)
              | succ k ihk =>
                rcases ihk (by omega) with hall | ⟨r, hr, hpre, hne⟩
                · by_cases hk : lam.val k = ν.val k + 1
                  · refine Or.inl (fun i hi => ?_)
                    by_cases h1 : i < k
                    · exact hall i h1
                    · rw [show i = k by omega]; exact hk
                  · exact Or.inr ⟨k, Nat.lt_succ_self k, hall, hk⟩
                · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hpre, hne⟩
            rcases haux N (Nat.le_refl N) with hall | ⟨r, hr, hpre, hne⟩
            · exact ⟨N, Nat.le_refl N, fun i hi => by rw [if_pos hi]; exact hall i hi⟩
            · refine ⟨r, Nat.le_of_lt hr, fun i hi => ?_⟩
              by_cases hir : i < r
              · rw [if_pos hir]; exact hpre i hir
              · rw [if_neg hir]
                by_cases hri : i = r
                · subst hri; exact (heither i hi).resolve_left hne
                · rcases heither i hi with h1 | h2
                  · exact absurd (hmono_cut r i (by omega) hi h1) hne
                  · exact h2
          obtain ⟨r, hrN, hlam_f⟩ := hcut
          refine ⟨r, hrN, hlam_f, ?_⟩
          -- Compute `lam.size` vs `ν.size` to deduce `α N = ν.val r + (N - r)`!
          have hsz_rel : ν.size + r = lam.size + ν.val r := by
            rw [ν.size_eq_sumRange (N + 1) hνN, lam.size_eq_sumRange N hlamN]
            have haux : ∀ m ≤ N, (r ≤ m → sumRange ν.val (m + 1) + r = sumRange lam.val m + ν.val r) ∧
                                 (m < r → sumRange ν.val m + m = sumRange lam.val m) := by
              intro m hm; induction m with
              | zero =>
                constructor
                · intro hr0; rw [show r = 0 by omega]; simp [sumRange]
                · intro _; simp [sumRange]
              | succ k ihk =>
                constructor
                · intro hrk
                  rw [sumRange_succ ν.val (k + 1), sumRange_succ lam.val k]
                  have hlf : lam.val k = if k < r then ν.val k + 1 else ν.val (k + 1) := hlam_f k (by omega)
                  by_cases h1 : r ≤ k
                  · rw [hlf, if_neg (by omega)]
                    have := (ihk (by omega)).1 h1; omega
                  · have heq : r = k + 1 := by omega
                    rw [sumRange_succ ν.val k, hlf, if_pos (by omega)]
                    have := (ihk (by omega)).2 (by omega); rw [heq]; omega
                · intro hrk
                  rw [sumRange_succ ν.val k, sumRange_succ lam.val k]
                  have hlf : lam.val k = if k < r then ν.val k + 1 else ν.val (k + 1) := hlam_f k (by omega)
                  rw [hlf, if_pos (by omega)]
                  have := (ihk (by omega)).2 (by omega); omega
            exact (haux N (Nat.le_refl N)).1 hrN
          omega
        · rw [if_neg hc]
      rw [hz, sumListInt_zero]

/-- **THEOREM (Branching Rule — `skewSchur N ν empty * alt N δ = alt N (ν + δ)`):**
    For ALL `N` and ALL partitions `ν` with `∀ r ≥ N, ν.val r = 0`:
    `polyMul N (skewSchur N ν Part.empty) (alt N (Part.lamPlusDelta N Part.empty)) α = alt N (Part.lamPlusDelta N ν) α`! -/
theorem skewSchur_empty_mul_alt_empty :
    ∀ (N : Nat) (ν : Part), (∀ r, N ≤ r → ν.val r = 0) →
    ∀ α, polyMul N (skewSchur N ν Part.empty) (alt N (Part.lamPlusDelta N Part.empty)) α =
         alt N (Part.lamPlusDelta N ν) α := by
  intro N
  induction N with
  | zero =>
    intro ν hν0 α
    have hν : ν = Part.empty := Part.ext fun r => hν0 r (Nat.zero_le r)
    subst hν
    unfold polyMul sumBox skewSchur vecToRevList alt
    rw [Part.K_skew_nil, if_pos rfl]
    have hsm : sameMult 0 α (Part.lamPlusDelta 0 Part.empty) := fun _ => rfl
    have hsm0 : sameMult 0 (fun i => if i < 0 then α i - 0 else 0) (Part.lamPlusDelta 0 Part.empty) := fun _ => rfl
    dsimp only
    rw [if_pos hsm, if_pos hsm0]
    rfl
  | succ k ih =>
    intro ν hνN α
    classical
    -- Step 1: Expand `polyMul (k + 1)` on coordinate `k` for arbitrary `α`!
    -- LHS = ∑_{b=0}^{α k} [α k - b ≤ k] · signPow (α k - b) ·
    --       polyMul k (fun β => skewSchur (k+1) ν empty (upd β k b))
    --                 (polyMul k (elemPoly k (k - (α k - b))) (alt k δ_k)) α
    have hK_int : ∀ (Ls : List Part) (f : Part → Nat),
        (Part.sumList f Ls : Int) = sumListInt (fun x => (f x : Int)) Ls := by
      intro Ls f; induction Ls with | nil => rfl | cons x xs ihx => simp only [Part.sumList, sumListInt, Int.natCast_add, ihx]
    have hL_expand : ∀ α, polyMul (k + 1) (skewSchur (k + 1) ν Part.empty)
        (alt (k + 1) (Part.lamPlusDelta (k + 1) Part.empty)) α =
      sumInt (fun b =>
        if α k - b ≤ k then
          signPow (α k - b) *
          sumListInt (fun μ =>
            if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0) then
              polyMul k (elemPoly k (k - (α k - b))) (alt k (Part.lamPlusDelta k μ)) α
            else 0) (Part.subParts ν)
        else 0) (α k + 1) := by
      intro α
      unfold polyMul
      rw [sumBox_succ]
      apply sumInt_congr; intro b hb
      have hsub_eq : ∀ β, (fun i => if i < k + 1 then α i - upd β k b i else 0) =
          upd (fun i => if i < k then α i - β i else 0) k (α k - b) := by
        intro β; funext i; unfold upd
        by_cases hik : i = k
        · subst hik; rw [if_pos (Nat.lt_succ_self i), if_pos rfl, if_pos rfl]
        · rw [if_neg hik, if_neg hik]
          dsimp only
          by_cases hlt : i < k
          · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      have hbox_rew : sumBox k α (fun β =>
          skewSchur (k + 1) ν Part.empty (upd β k b) *
          alt (k + 1) (Part.lamPlusDelta (k + 1) Part.empty) (fun i => if i < k + 1 then α i - upd β k b i else 0)) =
        if α k - b ≤ k then
          signPow (α k - b) *
          polyMul k (fun β => skewSchur (k + 1) ν Part.empty (upd β k b))
            (polyMul k (elemPoly k (k - (α k - b))) (alt k (Part.lamPlusDelta k Part.empty))) α
        else 0 := by
        by_cases hle : α k - b ≤ k
        · rw [if_pos hle]
          unfold polyMul
          rw [← sumBox_mul_left]
          apply sumBox_congr; intro β _ _
          rw [hsub_eq β, alt_succ_empty k]
          have huk : upd (fun i => if i < k then α i - β i else 0) k (α k - b) k = α k - b := by unfold upd; simp
          rw [huk, if_pos hle]
          have hpm_upd : polyMul k (elemPoly k (k - (α k - b))) (alt k (Part.lamPlusDelta k Part.empty))
              (upd (fun i => if i < k then α i - β i else 0) k (α k - b)) =
            polyMul k (elemPoly k (k - (α k - b))) (alt k (Part.lamPlusDelta k Part.empty))
              (fun i => if i < k then α i - β i else 0) := by
            unfold polyMul
            rw [sumBox_eq_of_eq_lt (v := fun i => if i < k then α i - β i else 0)
              (fun i hi => by unfold upd; rw [if_neg (Nat.ne_of_lt hi)])]
            apply sumBox_congr; intro γ _ _
            congr 2; funext i
            by_cases hi : i < k
            · rw [if_pos hi, if_pos hi]; unfold upd; rw [if_neg (Nat.ne_of_lt hi)]
            · rw [if_neg hi, if_neg hi]
          rw [hpm_upd]
          have hmul : ∀ (x y z : Int), x * (y * z) = y * (x * z) := fun x y z => by
            rw [← Int.mul_assoc, Int.mul_comm x y, Int.mul_assoc]
          exact hmul _ _ _
        · rw [if_neg hle]
          have hz : sumBox k α (fun β =>
              skewSchur (k + 1) ν Part.empty (upd β k b) *
              alt (k + 1) (Part.lamPlusDelta (k + 1) Part.empty) (fun i => if i < k + 1 then α i - upd β k b i else 0)) =
            sumBox k α (fun _ => 0) := by
            apply sumBox_congr; intro β _ _
            rw [hsub_eq β, alt_succ_empty k]
            have huk : upd (fun i => if i < k then α i - β i else 0) k (α k - b) k = α k - b := by unfold upd; simp
            rw [huk, if_neg hle, Int.mul_zero]
          rw [hz, sumBox_zero]
      rw [hbox_rew]
      by_cases hle : α k - b ≤ k
      · rw [if_pos hle, if_pos hle]
        congr 1
        have hsk : (fun β => skewSchur (k + 1) ν Part.empty (upd β k b)) =
            fun β => sumListInt (fun μ => if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b then skewSchur k μ Part.empty β else 0) (Part.subParts ν) := by
          funext β; unfold skewSchur
          rw [vecToRevList_upd_last, Part.K_skew_cons, hK_int]
          apply sumListInt_congr; intro μ _
          by_cases hc : Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b
          · rw [if_pos hc, if_pos hc]
          · rw [if_neg hc, if_neg hc]; rfl
        rw [hsk, polyMul_comm, polyMul_sumListInt_right]
        apply sumListInt_congr; intro μ _
        by_cases hc : Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0)
        · have hfn : (fun β => if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b then skewSchur k μ Part.empty β else 0) =
              skewSchur k μ Part.empty := funext fun β => if_pos ⟨hc.1, hc.2.1⟩
          rw [if_pos hc, hfn, polyMul_comm]
          rw [← polyMul_assoc]
          have hcomm : polyMul k (skewSchur k μ Part.empty) (elemPoly k (k - (α k - b))) =
              polyMul k (elemPoly k (k - (α k - b))) (skewSchur k μ Part.empty) := funext (polyMul_comm k _ _)
          rw [hcomm, polyMul_assoc]
          have hih : polyMul k (skewSchur k μ Part.empty) (alt k (Part.lamPlusDelta k Part.empty)) =
              alt k (Part.lamPlusDelta k μ) := funext (ih μ hc.2.2)
          rw [hih]; rfl
        · rw [if_neg hc]
          by_cases hc1 : Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b
          · have hnotk : ¬ (∀ r, k ≤ r → μ.val r = 0) := fun hk => hc ⟨hc1.1, hc1.2, hk⟩
            have hsk0 : skewSchur k μ Part.empty = polyZero := by
              funext β; unfold skewSchur polyZero
              by_cases hpos : 0 < Part.K_skew μ Part.empty (vecToRevList k β)
              · exfalso; apply hnotk
                have hlen := Part.K_skew_empty_len_le hpos
                have hvlen : ∀ m (u : Nat → Nat), (vecToRevList m u).length = m := by
                  intro m u; induction m with | zero => rfl | succ j ihj => simp [vecToRevList, ihj]
                rw [hvlen] at hlen; exact hlen
              · have : Part.K_skew μ Part.empty (vecToRevList k β) = 0 := by omega
                rw [this]; rfl
            have hfn : (fun β => if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b then skewSchur k μ Part.empty β else 0) = polyZero := by
              funext β; rw [if_pos hc1, hsk0]
            rw [hfn, polyMul_zero_right]
          · have hfn : (fun β => if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b then skewSchur k μ Part.empty β else 0) = polyZero :=
              funext fun β => if_neg hc1
            rw [hfn, polyMul_zero_right]
      · rw [if_neg hle, if_neg hle]
    rw [hL_expand α]
    have h1_alt : IsAlt k (fun β => sumInt (fun b =>
        if β k - b ≤ k then
          signPow (β k - b) *
          sumListInt (fun μ =>
            if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0) then
              polyMul k (elemPoly k (k - (β k - b))) (alt k (Part.lamPlusDelta k μ)) β
            else 0) (Part.subParts ν)
        else 0) (β k + 1)) := by
      intro p hp β
      have hk : swapAdj p β k = β k := by unfold swapAdj; rw [if_neg (by omega), if_neg (by omega)]
      dsimp only; rw [hk, ← sumInt_neg]
      apply sumInt_congr; intro b _
      by_cases hle : β k - b ≤ k
      · rw [if_pos hle, if_pos hle, ← Int.mul_neg, ← sumListInt_neg]
        congr 1; apply sumListInt_congr; intro μ _
        by_cases hc : Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0)
        · rw [if_pos hc, if_pos hc]
          exact isAlt_polyMul (isSym_elemPoly k (k - (β k - b))) (isAlt_alt (strictDec_lamPlusDelta k μ)) p hp β
        · rw [if_neg hc, if_neg hc]; rfl
      · rw [if_neg hle, if_neg hle]; rfl
    have h2_alt : IsAlt k (alt (k + 1) (Part.lamPlusDelta (k + 1) ν)) := fun p hp β =>
      isAlt_alt (strictDec_lamPlusDelta (k + 1) ν) p (Nat.lt_succ_of_lt hp) β
    refine isAlt_eq_of_strictDec h1_alt h2_alt ?_ α
    intro γ hγ
    dsimp only
    let lam := Part.ofStrictDec k γ hγ
    have hlamk := Part.ofStrictDec_ge k γ hγ
    have hswap : ∀ (m : Nat) (F : Nat → Part → Int) (Ls : List Part),
        sumInt (fun b => sumListInt (fun μ => F b μ) Ls) m =
        sumListInt (fun μ => sumInt (fun b => F b μ) m) Ls := by
      intro m F Ls; induction m with
      | zero => simp [sumInt, sumListInt_zero]
      | succ s ihs => rw [sumInt_succ, ihs, ← sumListInt_add]; rfl
    have hpull : sumInt (fun b =>
        if γ k - b ≤ k then
          signPow (γ k - b) *
          sumListInt (fun μ =>
            if Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0) then
              polyMul k (elemPoly k (k - (γ k - b))) (alt k (Part.lamPlusDelta k μ)) γ
            else 0) (Part.subParts ν)
        else 0) (γ k + 1) =
      sumInt (fun b => sumListInt (fun μ =>
        if γ k - b ≤ k ∧ Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0) then
          signPow (γ k - b) * polyMul k (elemPoly k (k - (γ k - b))) (alt k (Part.lamPlusDelta k μ)) γ
        else 0) (Part.subParts ν)) (γ k + 1) := by
      apply sumInt_congr; intro b _
      by_cases hle : γ k - b ≤ k
      · rw [if_pos hle, ← sumListInt_mul_left]
        apply sumListInt_congr; intro μ _
        by_cases hc : Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0)
        · rw [if_pos hc, if_pos ⟨hle, hc⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.2), Int.mul_zero]
      · rw [if_neg hle]
        have hz : sumListInt (fun μ =>
            if γ k - b ≤ k ∧ Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0) then
              signPow (γ k - b) * polyMul k (elemPoly k (k - (γ k - b))) (alt k (Part.lamPlusDelta k μ)) γ
            else 0) (Part.subParts ν) = sumListInt (fun _ => 0) (Part.subParts ν) :=
          sumListInt_congr (fun μ _ => if_neg (fun h => hle h.1))
        rw [hz, sumListInt_zero]
    rw [hpull, hswap, ← branching_combinatorial_identity k ν hνN γ hγ]
    apply sumListInt_congr; intro μ _
    by_cases hvalid : Part.IsHorizStrip ν μ ∧ Part.IsVertStrip lam μ ∧ lam.size ≤ μ.size + k ∧ ν.size + k = lam.size + γ k
    · rw [if_pos hvalid]
      have hμk : ∀ r, k ≤ r → μ.val r = 0 := fun r hr => by have h1 := (hvalid.2.1 r).1; rw [hlamk r hr] at h1; omega
      have hμ_le_ν : μ.size ≤ ν.size := Part.size_le_of_le (fun r => (hvalid.1 r).1)
      have hμ_le_lam : μ.size ≤ lam.size := Part.size_le_of_le (fun r => (hvalid.2.1 r).1)
      let b0 := ν.size - μ.size
      have hb0_lt : b0 < γ k + 1 := by unfold b0; omega
      rw [sumInt_single _ (γ k + 1) b0 hb0_lt]
      · have hle_k : γ k - b0 ≤ k := by unfold b0; omega
        have hsz_b0 : ν.size = μ.size + b0 := by unfold b0; omega
        rw [if_pos ⟨hle_k, hvalid.1, hsz_b0, hμk⟩]
        rw [dual_pieri k (k - (γ k - b0)) μ hμk γ]
        have hmem_lam : lam ∈ Part.subParts (Part.addKToAll k 1 μ) :=
          (Part.mem_subParts_iff _ _).mpr (Part.le_addKToAll hlamk (fun r _ => (hvalid.2.1 r).2))
        rw [sumListInt_eq_single (Part.nodup_subParts _) lam hmem_lam]
        · have hsz_dp : lam.size = μ.size + (k - (γ k - b0)) := by unfold b0; omega
          rw [if_pos ⟨hvalid.2.1, hsz_dp⟩, alt_lamPlusDelta_strictDec k lam hlamk γ hγ, if_pos rfl, Int.mul_one]
          have hsign_eq : γ k - b0 = k - (lam.size - μ.size) := by unfold b0; have := hvalid.2.2.2; omega
          rw [hsign_eq]
        · intro ρ hρ hne
          have hρk : ∀ r, k ≤ r → ρ.val r = 0 := fun r hr => by
            have := (Part.mem_subParts_iff _ _).mp hρ r; unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
          by_cases hc : Part.IsVertStrip ρ μ ∧ ρ.size = μ.size + (k - (γ k - b0))
          · rw [if_pos hc, alt_lamPlusDelta_strictDec k ρ hρk γ hγ, if_neg (Ne.symm hne)]
          · rw [if_neg hc]
      · intro b _ hne
        have hnot : ¬ (γ k - b ≤ k ∧ Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0)) := by
          rintro ⟨_, _, hsz, _⟩; unfold b0 at hne; omega
        rw [if_neg hnot]
    · rw [if_neg hvalid]
      have hz : sumInt (fun b =>
          if γ k - b ≤ k ∧ Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0) then
            signPow (γ k - b) * polyMul k (elemPoly k (k - (γ k - b))) (alt k (Part.lamPlusDelta k μ)) γ
          else 0) (γ k + 1) = sumInt (fun _ => 0) (γ k + 1) := by
        apply sumInt_congr; intro b hb
        by_cases hc : γ k - b ≤ k ∧ Part.IsHorizStrip ν μ ∧ ν.size = μ.size + b ∧ (∀ r, k ≤ r → μ.val r = 0)
        · rw [if_pos hc, dual_pieri k (k - (γ k - b)) μ hc.2.2.2 γ]
          have hnot_dp : ¬ (Part.IsVertStrip lam μ ∧ lam.size = μ.size + (k - (γ k - b))) := by
            rintro ⟨hvs, hsz⟩
            apply hvalid
            refine ⟨hc.2.1, hvs, by omega, by omega⟩
          have hz2 : sumListInt (fun ρ =>
              if Part.IsVertStrip ρ μ ∧ ρ.size = μ.size + (k - (γ k - b)) then alt k (Part.lamPlusDelta k ρ) γ else 0)
              (Part.subParts (Part.addKToAll k 1 μ)) =
            sumListInt (fun _ => 0) (Part.subParts (Part.addKToAll k 1 μ)) := by
            apply sumListInt_congr; intro ρ hρ
            have hρk : ∀ r, k ≤ r → ρ.val r = 0 := fun r hr => by
              have := (Part.mem_subParts_iff _ _).mp hρ r; unfold Part.addKToAll at this; dsimp only at this; rw [if_neg (by omega)] at this; omega
            by_cases hc' : Part.IsVertStrip ρ μ ∧ ρ.size = μ.size + (k - (γ k - b))
            · rw [if_pos hc', alt_lamPlusDelta_strictDec k ρ hρk γ hγ, if_neg (fun (h : lam = ρ) => hnot_dp (h ▸ hc'))]
            · rw [if_neg hc']
          rw [hz2, sumListInt_zero, Int.mul_zero]
        · rw [if_neg hc]
      rw [hz, sumInt_zero_fn]

/-- **COROLLARY (`lrCoeff` from `skewSchur`):**
    For `lam, μ, ν` supported on `< N`:
    `polyMul N (skewSchur N lam μ) (alt N δ_N) (ν + δ_N) = lrCoeff N lam μ ν`! -/
theorem lrCoeff_eq_polyMul_skewSchur {N : Nat} {lam μ ν : Part}
    (hlamN : ∀ r, N ≤ r → lam.val r = 0) (hμN : ∀ r, N ≤ r → μ.val r = 0)
    (hνN : ∀ r, N ≤ r → ν.val r = 0) :
    polyMul N (skewSchur N lam μ) (alt N (Part.lamPlusDelta N Part.empty)) (Part.lamPlusDelta N ν) =
    lrCoeff N lam μ ν := by
  have hsk_exp : ∀ β, skewSchur N lam μ β =
      sumListInt (fun τ => lrCoeff N lam μ τ * skewSchur N τ Part.empty β)
        (Part.subParts (Part.rectPart N lam.size)) := by
    intro β
    unfold skewSchur
    rw [K_skew_eq_sum_lr hlamN hμN (vecToRevList N β)]
    apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
    intro τ hne
    have hpos : 0 < Part.K_skew τ Part.empty (vecToRevList N β) := by
      by_cases h0 : Part.K_skew τ Part.empty (vecToRevList N β) = 0
      · exfalso; rw [h0] at hne; simp at hne
      · omega
    have hτsz : τ.size = Part.listSum (vecToRevList N β) := by
      have := (Part.K_skew_size_eq hpos).2; rw [Part.size_empty, Nat.zero_add] at this; exact this
    have hτN : ∀ r, N ≤ r → τ.val r = 0 := by
      have hlen := Part.K_skew_empty_len_le hpos
      have hvlen : ∀ m (u : Nat → Nat), (vecToRevList m u).length = m := by
        intro m u; induction m with | zero => rfl | succ j ihj => simp [vecToRevList, ihj]
      rw [hvlen] at hlen; exact hlen
    have hlr_ne : lrCoeff N lam μ τ ≠ 0 := fun h => hne (by rw [h, Int.zero_mul])
    have hsz_lam := lrCoeff_size_eq hlamN hμN hτN hlr_ne
    rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
    exact ⟨fun _ => Part.le_rectPart hτN (by omega), fun _ => Part.le_rectPart hτN (by omega)⟩
  rw [show skewSchur N lam μ = _ from funext hsk_exp]
  rw [polyMul_comm, polyMul_sumListInt_right]
  have hterm : ∀ τ ∈ Part.subParts (Part.rectPart N lam.size),
      polyMul N (alt N (Part.lamPlusDelta N Part.empty))
        (fun β => lrCoeff N lam μ τ * skewSchur N τ Part.empty β) (Part.lamPlusDelta N ν) =
      lrCoeff N lam μ τ * alt N (Part.lamPlusDelta N τ) (Part.lamPlusDelta N ν) := by
    intro τ hτ
    have hτN := Part.val_eq_zero_of_mem_subParts_rectPart hτ
    have hsm := polyMul_smul_left N (lrCoeff N lam μ τ) (skewSchur N τ Part.empty)
      (alt N (Part.lamPlusDelta N Part.empty)) (Part.lamPlusDelta N ν)
    unfold polySmul at hsm
    rw [polyMul_comm, hsm, skewSchur_empty_mul_alt_empty N τ hτN]
  rw [sumListInt_congr hterm]
  have hsd := strictDec_lamPlusDelta N ν
  have hof : Part.ofStrictDec N (Part.lamPlusDelta N ν) hsd = ν := by
    apply Part.ext; intro r
    by_cases hr : r < N
    · unfold Part.ofStrictDec Part.lamPlusDelta; dsimp only; rw [if_pos hr, if_pos hr]; omega
    · rw [Part.ofStrictDec_ge N _ hsd r (by omega), hνN r (by omega)]
  by_cases hmem : ν ∈ Part.subParts (Part.rectPart N lam.size)
  · rw [sumListInt_eq_single (Part.nodup_subParts _) ν hmem]
    · rw [alt_lamPlusDelta_strictDec N ν hνN _ hsd, hof, if_pos rfl, Int.mul_one]
    · intro τ hτ hne
      have hτN := Part.val_eq_zero_of_mem_subParts_rectPart hτ
      rw [alt_lamPlusDelta_strictDec N τ hτN _ hsd, hof, if_neg (Ne.symm hne), Int.mul_zero]
  · have h0 : lrCoeff N lam μ ν = 0 :=
      Classical.byContradiction fun hne =>
        hmem ((Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hνN (by have := lrCoeff_size_eq hlamN hμN hνN hne; omega)))
    rw [h0]
    have hz : sumListInt (fun τ => lrCoeff N lam μ τ * alt N (Part.lamPlusDelta N τ) (Part.lamPlusDelta N ν))
        (Part.subParts (Part.rectPart N lam.size)) =
      sumListInt (fun _ => 0) (Part.subParts (Part.rectPart N lam.size)) := by
      apply sumListInt_congr; intro τ hτ
      have hτN := Part.val_eq_zero_of_mem_subParts_rectPart hτ
      have hne : ν ≠ τ := fun h => hmem (h ▸ hτ)
      rw [alt_lamPlusDelta_strictDec N τ hτN _ hsd, hof, if_neg hne, Int.mul_zero]
    rw [hz, sumListInt_zero]

/-! ## Section 8C: 3-Block Disjoint-Union Factorization for `(m^m)` Square Complements -/

/-- Clip a partition `Λ` to the `m × m` square: `(capM m Λ)_r = if r < m then min m (Λ_r) else 0`. -/
def Part.capM (m : Nat) (Λ : Part) : Part where
  val r := if r < m then min m (Λ.val r) else 0
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < m
    · rw [if_pos h1, if_pos (by omega)]; have := Λ.anti r; omega
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨m, fun r hr => by dsimp only; rw [if_neg (by omega)]⟩

/-- Right overhang of `Λ` past column `m`: `(rightPart m Λ)_r = Λ_r - m` (for `r < m`, `0` for `r ≥ m`). -/
def Part.rightPart (m : Nat) (Λ : Part) : Part where
  val r := if r < m then Λ.val r - m else 0
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < m
    · rw [if_pos h1, if_pos (by omega)]; have := Λ.anti r; omega
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨m, fun r hr => by dsimp only; rw [if_neg (by omega)]⟩

/-- Bottom overhang of `Λ` below row `m`: `(botPart m Λ)_r = Λ_{m + r}`. -/
def Part.botPart (m : Nat) (Λ : Part) : Part where
  val r := Λ.val (m + r)
  anti r := by dsimp only; have := Λ.anti (m + r); exact this
  bound := ⟨Λ.lenBound, fun r hr => by dsimp only; exact Λ.val_eq_zero_of_lenBound (by omega)⟩

theorem Part.inSquare_capM (m : Nat) (Λ : Part) : Part.InSquare m (Part.capM m Λ) := by
  constructor
  · unfold Part.capM; dsimp only
    by_cases h : 0 < m
    · rw [if_pos h]; exact Nat.min_le_left _ _
    · rw [if_neg h]; exact Nat.zero_le _
  · intro r hr; unfold Part.capM; dsimp only; rw [if_neg (by omega)]

theorem Part.size_decomp3 (m : Nat) (Λ : Part) :
    Λ.size = (Part.capM m Λ).size + (Part.rightPart m Λ).size + (Part.botPart m Λ).size := by
  let B := max m Λ.lenBound
  have hB_Λ : ∀ r, B ≤ r → Λ.val r = 0 := fun r hr => Λ.val_eq_zero_of_lenBound (by omega)
  have hB_cap : ∀ r, m ≤ r → (Part.capM m Λ).val r = 0 := fun r hr => by unfold Part.capM; dsimp only; rw [if_neg (by omega)]
  have hB_right : ∀ r, m ≤ r → (Part.rightPart m Λ).val r = 0 := fun r hr => by unfold Part.rightPart; dsimp only; rw [if_neg (by omega)]
  have hB_bot : ∀ r, B - m ≤ r → (Part.botPart m Λ).val r = 0 := fun r hr => by
    unfold Part.botPart; dsimp only; exact Λ.val_eq_zero_of_lenBound (by omega)
  rw [Λ.size_eq_sumRange B hB_Λ, (Part.capM m Λ).size_eq_sumRange m hB_cap,
      (Part.rightPart m Λ).size_eq_sumRange m hB_right, (Part.botPart m Λ).size_eq_sumRange (B - m) hB_bot]
  have hsplit : ∀ (a b : Nat) (f : Nat → Nat), sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b := by
    intro a b f
    induction b with
    | zero => simp [sumRange]
    | succ k ihk => rw [← Nat.add_assoc, sumRange_succ, sumRange_succ, ihk]; omega
  have hBm : m + (B - m) = B := by omega
  rw [← hBm, hsplit m (B - m) Λ.val, ← sumRange_add, Nat.add_sub_cancel_left]
  congr 1
  apply sumRange_congr; intro r hr
  unfold Part.capM Part.rightPart; dsimp only; rw [if_pos hr, if_pos hr]; omega

/-- Glue 3 disjoint pieces `(H, Γ, S)` back into a partition `Λ` whenever `H` covers `(comp m β)`,
    `Γ` is supported on `< β_0`, `S_0 ≤ ℓ(β)`, and `β_0 + ℓ(β) ≤ m`. -/
def Part.glue3 (m : Nat) (H Γ S : Part) (_hH : ∀ r < m, Γ.val r > 0 → H.val r = m)
    (hbot : m = 0 ∨ S.val 0 ≤ H.val (m - 1)) : Part where
  val r := if r < m then H.val r + Γ.val r else S.val (r - m)
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < m
    · rw [if_pos h1, if_pos (by omega)]; have := H.anti r; have := Γ.anti r; omega
    · by_cases h2 : r < m
      · rw [if_neg h1, if_pos h2]
        have hrm : r = m - 1 := by omega
        have hsub : r + 1 - m = 0 := by omega
        rw [hsub, hrm]
        rcases hbot with hm0 | hle
        · omega
        · omega
      · rw [if_neg h1, if_neg h2]
        have hsub : r + 1 - m = (r - m) + 1 := by omega
        rw [hsub]; exact S.anti (r - m)
  bound := ⟨m + S.lenBound, fun r hr => by
    dsimp only; rw [if_neg (by omega)]; exact S.val_eq_zero_of_lenBound (by omega)⟩

/-- **THEOREM (3-Block Disjoint-Union Factorization of `K_skew`):**
    If `β_0 + (conj β)_0 ≤ m`, `comp m β ⊆ Λ`, `Λ.val (β_0) ≤ m`, and `Λ.val m ≤ (conj β)_0`,
    then for ALL `N` and ALL `α : Nat → Nat`:
    `skewSchur N Λ (comp m β) α = polyMul N (skewSchur N (capM m Λ) (comp m β))
       (polyMul N (skewSchur N (rightPart m Λ) empty) (skewSchur N (botPart m Λ) empty)) α`! -/
theorem skewSchur_disj3 (m : Nat) (β : Part) (hm : β.val 0 + (Part.conj β).val 0 ≤ m) :
    ∀ (N : Nat) (Λ : Part),
      Part.le (Part.comp m β) Λ → Λ.val (β.val 0) ≤ m → Λ.val m ≤ (Part.conj β).val 0 →
      ∀ α, skewSchur N Λ (Part.comp m β) α =
        polyMul N (skewSchur N (Part.capM m Λ) (Part.comp m β))
          (polyMul N (skewSchur N (Part.rightPart m Λ) Part.empty)
                     (skewSchur N (Part.botPart m Λ) Part.empty)) α := by
  have hβ_len : ∀ r, (Part.conj β).val 0 ≤ r → β.val r = 0 := fun r hr => by
    by_cases hpos : 0 < β.val r
    · exfalso; have h1 : r < (Part.conj β).val 0 := (Part.conj_lt_iff β r 0).mpr hpos; omega
    · omega
  -- Helper: `(comp m β)_r = m` for `r < β.val 0`, and `(comp m β)_{m-1} = m - β.val 0 ≥ (conj β)_0`!
  have hcomp_top : ∀ r < β.val 0, (Part.comp m β).val r = m := fun r hr => by
    unfold Part.comp; dsimp only; rw [if_pos (by omega)]
    rw [hβ_len (m - 1 - r) (by omega)]; omega
  have hcomp_bot : m = 0 ∨ (Part.conj β).val 0 ≤ (Part.comp m β).val (m - 1) := by
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right; unfold Part.comp; dsimp only; rw [if_pos (by omega)]
      have hidx : m - 1 - (m - 1) = 0 := Nat.sub_self _; rw [hidx]; omega
  intro N
  induction N with
  | zero =>
    intro Λ hle hrow hcol α
    classical
    unfold polyMul sumBox skewSchur vecToRevList
    rw [Part.K_skew_nil, Part.K_skew_nil, Part.K_skew_nil, Part.K_skew_nil]
    have hiff : Λ = Part.comp m β ↔
        Part.capM m Λ = Part.comp m β ∧ Part.rightPart m Λ = Part.empty ∧ Part.botPart m Λ = Part.empty := by
      constructor
      · intro heq; subst heq
        refine ⟨Part.ext fun r => ?_, Part.ext fun r => ?_, Part.ext fun r => ?_⟩
        · unfold Part.capM Part.comp; dsimp only; by_cases hr : r < m <;> simp [hr] <;> omega
        · unfold Part.rightPart Part.comp Part.empty; dsimp only; by_cases hr : r < m <;> simp [hr] <;> omega
        · unfold Part.botPart Part.comp Part.empty; dsimp only; rw [if_neg (by omega)]
      · rintro ⟨h1, h2, h3⟩
        apply Part.ext; intro r
        by_cases hr : r < m
        · have hc := congrArg (fun p : Part => p.val r) h1
          have hrg := congrArg (fun p : Part => p.val r) h2
          unfold Part.capM at hc; unfold Part.rightPart Part.empty at hrg; dsimp only at hc hrg
          rw [if_pos hr] at hc hrg; omega
        · have hb := congrArg (fun p : Part => p.val (r - m)) h3
          unfold Part.botPart Part.empty at hb; dsimp only at hb
          have hadd : m + (r - m) = r := by omega
          rw [hadd] at hb
          unfold Part.comp; dsimp only; rw [if_neg hr]; exact hb
    by_cases h : Λ = Part.comp m β
    · obtain ⟨h1, h2, h3⟩ := hiff.mp h
      rw [if_pos h, if_pos h1, if_pos h2, if_pos h3]; rfl
    · rw [if_neg h]
      by_cases h1 : Part.capM m Λ = Part.comp m β
      · by_cases h2 : Part.rightPart m Λ = Part.empty
        · have h3 : Part.botPart m Λ ≠ Part.empty := fun h3 => h (hiff.mpr ⟨h1, h2, h3⟩)
          rw [if_pos h1, if_pos h2, if_neg h3]; rfl
        · rw [if_pos h1, if_neg h2]; simp [sumBox]
      · rw [if_neg h1]; simp [sumBox]
  | succ k ih =>
    intro Λ hle hrow hcol α
    classical
    have hK_int : ∀ (Ls : List Part) (f : Part → Nat),
        (Part.sumList f Ls : Int) = sumListInt (fun x => (f x : Int)) Ls := by
      intro Ls f; induction Ls with | nil => rfl | cons x xs ihx => simp only [Part.sumList, sumListInt, Int.natCast_add, ihx]
    -- Peel the last coordinate `α k`:
    -- LHS = ∑_{ν ⊆ Λ, Λ/ν horiz of size α k} skewSchur k ν (comp m β) α
    -- Every valid `ν` (with `comp m β ⊆ ν ⊆ Λ`) decomposes uniquely into `(νH, νΓ, νS)` with
    -- `Λ/ν horiz` ↔ `capM m Λ / νH horiz ∧ rightPart m Λ / νΓ horiz ∧ botPart m Λ / νS horiz`!
    unfold skewSchur
    rw [vecToRevList, Part.K_skew_cons, hK_int]
    -- Rewrite RHS by expanding `polyMul (k + 1)` on coordinate `k`:
    have hRHS_exp : polyMul (k + 1) (skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β))
        (polyMul (k + 1) (skewSchur (k + 1) (Part.rightPart m Λ) Part.empty)
                         (skewSchur (k + 1) (Part.botPart m Λ) Part.empty)) α =
      sumListInt (fun νH => sumListInt (fun νΓ => sumListInt (fun νS =>
        if Part.IsHorizStrip (Part.capM m Λ) νH ∧ Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧
           Part.IsHorizStrip (Part.botPart m Λ) νS ∧
           (Part.capM m Λ).size + (Part.rightPart m Λ).size + (Part.botPart m Λ).size =
             νH.size + νΓ.size + νS.size + α k then
          polyMul k (skewSchur k νH (Part.comp m β))
            (polyMul k (skewSchur k νΓ Part.empty) (skewSchur k νS Part.empty)) α
        else 0) (Part.subParts (Part.botPart m Λ))) (Part.subParts (Part.rightPart m Λ))) (Part.subParts (Part.capM m Λ)) := by
      -- Unfold outer `polyMul (k + 1)` and inner `polyMul (k + 1)` on coordinate `k`:
      unfold polyMul
      rw [sumBox_succ]
      have hstep1 : ∀ b < α k + 1,
          sumBox k α (fun u =>
            skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β) (upd u k b) *
            sumBox (k + 1) (fun i => if i < k + 1 then α i - upd u k b i else 0) (fun v =>
              skewSchur (k + 1) (Part.rightPart m Λ) Part.empty v *
              skewSchur (k + 1) (Part.botPart m Λ) Part.empty
                (fun i => if i < k + 1 then (if i < k + 1 then α i - upd u k b i else 0) - v i else 0))) =
          sumInt (fun c =>
            polyMul k (fun u => skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β) (upd u k b))
              (polyMul k (fun v => skewSchur (k + 1) (Part.rightPart m Λ) Part.empty (upd v k c))
                         (fun w => skewSchur (k + 1) (Part.botPart m Λ) Part.empty (upd w k (α k - b - c)))) α)
            (α k - b + 1) := by
        intro b hb
        have hswap_box : ∀ (n : Nat) (H : Nat → (Nat → Nat) → Int),
            sumBox k α (fun u => sumInt (fun c => H c u) n) =
            sumInt (fun c => sumBox k α (fun u => H c u)) n := by
          intro n H; induction n with
          | zero => simp [sumInt, sumBox_zero]
          | succ s ihs => rw [sumInt_succ, ← ihs, ← sumBox_add]; rfl
        have hin : sumBox k α (fun u =>
            skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β) (upd u k b) *
            sumBox (k + 1) (fun i => if i < k + 1 then α i - upd u k b i else 0) (fun v =>
              skewSchur (k + 1) (Part.rightPart m Λ) Part.empty v *
              skewSchur (k + 1) (Part.botPart m Λ) Part.empty
                (fun i => if i < k + 1 then (if i < k + 1 then α i - upd u k b i else 0) - v i else 0))) =
          sumBox k α (fun u => sumInt (fun c =>
            skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β) (upd u k b) *
            sumBox k (fun i => if i < k then α i - u i else 0) (fun v =>
              skewSchur (k + 1) (Part.rightPart m Λ) Part.empty (upd v k c) *
              skewSchur (k + 1) (Part.botPart m Λ) Part.empty
                (upd (fun i => if i < k then (if i < k then α i - u i else 0) - v i else 0) k (α k - b - c)))) (α k - b + 1)) := by
          apply sumBox_congr; intro u _ _
          rw [sumBox_succ]
          have huk : (if k < k + 1 then α k - upd u k b k else 0) = α k - b := by
            rw [if_pos (Nat.lt_succ_self k)]; unfold upd; simp
          rw [huk, ← sumInt_mul_left]
          apply sumInt_congr; intro c hc
          congr 1
          rw [sumBox_eq_of_eq_lt (v := fun i => if i < k then α i - u i else 0) (fun i hi => by
            dsimp only; rw [if_pos (Nat.lt_succ_of_lt hi), if_pos hi]; unfold upd; rw [if_neg (Nat.ne_of_lt hi)])]
          apply sumBox_congr; intro v _ _
          congr 2
          funext i; unfold upd
          by_cases hik : i = k
          · subst hik; rw [if_pos (Nat.lt_succ_self i), if_pos (Nat.lt_succ_self i), if_pos rfl, if_pos rfl, if_pos rfl]
          · rw [if_neg hik, if_neg hik, if_neg hik]
            dsimp only
            by_cases hlt : i < k
            · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt, if_pos hlt]
            · rw [if_neg (by omega), if_neg hlt]
        rw [hin, hswap_box]
        rfl
      rw [sumInt_congr hstep1]
      -- Expand each of the 3 `skewSchur (k + 1)` using `K_skew_cons`:
      have hterm : ∀ b < α k + 1,
          sumInt (fun c =>
            polyMul k (fun u => skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β) (upd u k b))
              (polyMul k (fun v => skewSchur (k + 1) (Part.rightPart m Λ) Part.empty (upd v k c))
                         (fun w => skewSchur (k + 1) (Part.botPart m Λ) Part.empty (upd w k (α k - b - c)))) α)
            (α k - b + 1) =
          sumInt (fun c =>
            sumListInt (fun νH => sumListInt (fun νΓ => sumListInt (fun νS =>
              if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b ∧
                 Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c ∧
                 Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c) then
                polyMul k (skewSchur k νH (Part.comp m β))
                  (polyMul k (skewSchur k νΓ Part.empty) (skewSchur k νS Part.empty)) α
              else 0) (Part.subParts (Part.botPart m Λ))) (Part.subParts (Part.rightPart m Λ))) (Part.subParts (Part.capM m Λ)))
            (α k - b + 1) := by
        intro b _
        apply sumInt_congr; intro c _
        have hsk1 : (fun u => skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β) (upd u k b)) =
            fun u => sumListInt (fun νH => if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b
              then skewSchur k νH (Part.comp m β) u else 0) (Part.subParts (Part.capM m Λ)) := by
          funext u; unfold skewSchur; rw [vecToRevList_upd_last, Part.K_skew_cons, hK_int]
          apply sumListInt_congr; intro νH _
          by_cases h : Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]; rfl
        have hsk2 : (fun v => skewSchur (k + 1) (Part.rightPart m Λ) Part.empty (upd v k c)) =
            fun v => sumListInt (fun νΓ => if Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c
              then skewSchur k νΓ Part.empty v else 0) (Part.subParts (Part.rightPart m Λ)) := by
          funext v; unfold skewSchur; rw [vecToRevList_upd_last, Part.K_skew_cons, hK_int]
          apply sumListInt_congr; intro νΓ _
          by_cases h : Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]; rfl
        have hsk3 : (fun w => skewSchur (k + 1) (Part.botPart m Λ) Part.empty (upd w k (α k - b - c))) =
            fun w => sumListInt (fun νS => if Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c)
              then skewSchur k νS Part.empty w else 0) (Part.subParts (Part.botPart m Λ)) := by
          funext w; unfold skewSchur; rw [vecToRevList_upd_last, Part.K_skew_cons, hK_int]
          apply sumListInt_congr; intro νS _
          by_cases h : Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c)
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]; rfl
        have hpm_sr : ∀ (f : Poly) (Ls : List Part) (F : Part → Poly),
            polyMul k f (fun u => sumListInt (fun x => F x u) Ls) =
            fun u => sumListInt (fun x => polyMul k f (F x) u) Ls :=
          fun f Ls F => funext fun u => polyMul_sumListInt_right k f Ls F u
        have hpm_sl : ∀ (Ls : List Part) (F : Part → Poly) (g : Poly),
            polyMul k (fun u => sumListInt (fun x => F x u) Ls) g =
            fun u => sumListInt (fun x => polyMul k (F x) g u) Ls :=
          fun Ls F g => funext fun u => by
            rw [polyMul_comm, polyMul_sumListInt_right]
            exact sumListInt_congr fun x _ => polyMul_comm k g (F x) u
        have hpm_zr : ∀ (f : Poly), polyMul k f polyZero = polyZero :=
          fun f => funext fun u => polyMul_zero_right k f u
        have hpm_zl : ∀ (g : Poly), polyMul k polyZero g = polyZero :=
          fun g => funext fun u => by rw [polyMul_comm, polyMul_zero_right]; rfl
        rw [hsk1, hpm_sl]
        apply sumListInt_congr; intro νH _
        by_cases h1 : Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b
        · have hf1 : (fun u => if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b
              then skewSchur k νH (Part.comp m β) u else 0) = skewSchur k νH (Part.comp m β) := funext fun _ => if_pos h1
          rw [hf1, hsk2, hpm_sl, hpm_sr]
          apply sumListInt_congr; intro νΓ _
          by_cases h2 : Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c
          · have hf2 : (fun v => if Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c
                then skewSchur k νΓ Part.empty v else 0) = skewSchur k νΓ Part.empty := funext fun _ => if_pos h2
            rw [hf2, hsk3, hpm_sr, hpm_sr]
            apply sumListInt_congr; intro νS _
            by_cases h3 : Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c)
            · have hf3 : (fun w => if Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c)
                  then skewSchur k νS Part.empty w else 0) = skewSchur k νS Part.empty := funext fun _ => if_pos h3
              rw [hf3, if_pos ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩]
            · have hf3 : (fun w => if Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c)
                  then skewSchur k νS Part.empty w else 0) = polyZero := funext fun _ => if_neg h3
              rw [hf3, hpm_zr, hpm_zr, if_neg (fun hc => h3 ⟨hc.2.2.2.2.1, hc.2.2.2.2.2⟩)]; rfl
          · have hf2 : (fun v => if Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c
                then skewSchur k νΓ Part.empty v else 0) = polyZero := funext fun _ => if_neg h2
            rw [hf2, hpm_zl, hpm_zr]
            have hz : sumListInt (fun νS => if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b ∧
                Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c ∧
                Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c)
                then polyMul k (skewSchur k νH (Part.comp m β)) (polyMul k (skewSchur k νΓ Part.empty) (skewSchur k νS Part.empty)) α else 0)
                (Part.subParts (Part.botPart m Λ)) = sumListInt (fun _ => 0) (Part.subParts (Part.botPart m Λ)) :=
              sumListInt_congr (fun _ _ => if_neg (fun hc => h2 ⟨hc.2.2.1, hc.2.2.2.1⟩))
            rw [hz, sumListInt_zero]; rfl
        · have hf1 : (fun u => if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b
              then skewSchur k νH (Part.comp m β) u else 0) = polyZero := funext fun _ => if_neg h1
          rw [hf1, hpm_zl]
          have hz : sumListInt (fun νΓ => sumListInt (fun νS =>
              if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b ∧
                 Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c ∧
                 Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c)
              then polyMul k (skewSchur k νH (Part.comp m β)) (polyMul k (skewSchur k νΓ Part.empty) (skewSchur k νS Part.empty)) α else 0)
              (Part.subParts (Part.botPart m Λ))) (Part.subParts (Part.rightPart m Λ)) =
            sumListInt (fun _ => 0) (Part.subParts (Part.rightPart m Λ)) := by
            apply sumListInt_congr; intro νΓ _
            rw [sumListInt_congr (fun _ _ => if_neg (fun hc => h1 ⟨hc.1, hc.2.1⟩)), sumListInt_zero]
          rw [hz, sumListInt_zero]; rfl
      rw [sumInt_congr hterm]
      -- Swap `sumInt b` and `sumInt c` inside the 3 `sumListInt`s, and collapse `(b, c)` to the unique pair
      -- `b = (capM m Λ).size - νH.size`, `c = (rightPart m Λ).size - νΓ.size`!
      have hswap_int : ∀ (n : Nat) (F : Nat → Part → Int) (Ls : List Part),
          sumInt (fun i => sumListInt (fun x => F i x) Ls) n = sumListInt (fun x => sumInt (fun i => F i x) n) Ls := by
        intro n F Ls; induction n with
        | zero => simp [sumInt, sumListInt_zero]
        | succ s ihs => rw [sumInt_succ, ihs, ← sumListInt_add]; rfl
      have hswap_inner : ∀ b,
          sumInt (fun c => sumListInt (fun νH => sumListInt (fun νΓ => sumListInt (fun νS =>
            if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b ∧
               Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c ∧
               Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c) then
              polyMul k (skewSchur k νH (Part.comp m β)) (polyMul k (skewSchur k νΓ Part.empty) (skewSchur k νS Part.empty)) α
            else 0) (Part.subParts (Part.botPart m Λ))) (Part.subParts (Part.rightPart m Λ))) (Part.subParts (Part.capM m Λ))) (α k - b + 1) =
          sumListInt (fun νH => sumListInt (fun νΓ => sumListInt (fun νS =>
            sumInt (fun c =>
              if Part.IsHorizStrip (Part.capM m Λ) νH ∧ (Part.capM m Λ).size = νH.size + b ∧
                 Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧ (Part.rightPart m Λ).size = νΓ.size + c ∧
                 Part.IsHorizStrip (Part.botPart m Λ) νS ∧ (Part.botPart m Λ).size = νS.size + (α k - b - c) then
                polyMul k (skewSchur k νH (Part.comp m β)) (polyMul k (skewSchur k νΓ Part.empty) (skewSchur k νS Part.empty)) α
              else 0) (α k - b + 1)) (Part.subParts (Part.botPart m Λ))) (Part.subParts (Part.rightPart m Λ))) (Part.subParts (Part.capM m Λ)) := by
        intro b
        rw [hswap_int]; apply sumListInt_congr; intro νH _
        rw [hswap_int]; apply sumListInt_congr; intro νΓ _
        rw [hswap_int]
      rw [sumInt_congr (fun b _ => hswap_inner b)]
      rw [hswap_int]; apply sumListInt_congr; intro νH _
      rw [hswap_int]; apply sumListInt_congr; intro νΓ _
      rw [hswap_int]; apply sumListInt_congr; intro νS _
      by_cases hv : Part.IsHorizStrip (Part.capM m Λ) νH ∧ Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧
          Part.IsHorizStrip (Part.botPart m Λ) νS ∧
          (Part.capM m Λ).size + (Part.rightPart m Λ).size + (Part.botPart m Λ).size = νH.size + νΓ.size + νS.size + α k
      · rw [if_pos hv]
        have h1le := Part.size_le_of_le (fun r => (hv.1 r).1)
        have h2le := Part.size_le_of_le (fun r => (hv.2.1 r).1)
        have h3le := Part.size_le_of_le (fun r => (hv.2.2.1 r).1)
        let b0 := (Part.capM m Λ).size - νH.size
        let c0 := (Part.rightPart m Λ).size - νΓ.size
        rw [sumInt_single _ (α k + 1) b0 (by unfold b0; omega)]
        · rw [sumInt_single _ (α k - b0 + 1) c0 (by unfold b0 c0; omega)]
          · rw [if_pos ⟨hv.1, by unfold b0; omega, hv.2.1, by unfold c0; omega, hv.2.2.1, by unfold b0 c0; omega⟩]; rfl
          · intro c _ hne; rw [if_neg (fun hc => hne (by unfold c0; omega))]
        · intro b _ hne
          rw [sumInt_congr (fun c _ => if_neg (fun hc => hne (by unfold b0; omega))), sumInt_zero_fn]
      · rw [if_neg hv]
        rw [sumInt_congr (fun b hb => by
          rw [sumInt_congr (fun c hc => if_neg (fun hc' => hv ⟨hc'.1, hc'.2.2.1, hc'.2.2.2.2.1, by omega⟩)), sumInt_zero_fn]),
          sumInt_zero_fn]
    change _ = polyMul (k + 1) (skewSchur (k + 1) (Part.capM m Λ) (Part.comp m β))
      (polyMul (k + 1) (skewSchur (k + 1) (Part.rightPart m Λ) Part.empty)
                       (skewSchur (k + 1) (Part.botPart m Λ) Part.empty)) α
    rw [hRHS_exp]
    -- Now match the single sum over `ν ∈ subParts Λ` with the triple sum over `(νH, νΓ, νS)`!
    -- Every nonzero `ν` has `comp m β ⊆ ν ⊆ Λ`, so `ν` is uniquely determined by `(capM m ν, rightPart m ν, botPart m ν)`!
    let triples := (Part.subParts (Part.capM m Λ)).flatMap fun νH =>
      (Part.subParts (Part.rightPart m Λ)).flatMap fun νΓ =>
        (Part.subParts (Part.botPart m Λ)).map fun νS => (νH, νΓ, νS)
    have hflat_sum : ∀ {α1 β1 : Type} (L1 : List α1) (g : α1 → List β1) (F : β1 → Int),
        sumListInt F (L1.flatMap g) = sumListInt (fun a => sumListInt F (g a)) L1 := by
      intro α1 β1 L1 g F
      have happ : ∀ (A B : List β1), sumListInt F (A ++ B) = sumListInt F A + sumListInt F B := by
        intro A B; induction A with | nil => simp [sumListInt] | cons x xs ihx => rw [List.cons_append, sumListInt, sumListInt, ihx, Int.add_assoc]
      induction L1 with
      | nil => rfl
      | cons a as iha => simp only [List.flatMap_cons, sumListInt, happ, iha]
    have hmap_sum : ∀ {α1 β1 : Type} (L1 : List α1) (g : α1 → β1) (F : β1 → Int),
        sumListInt F (L1.map g) = sumListInt (fun a => F (g a)) L1 := by
      intro α1 β1 L1 g F; induction L1 with | nil => rfl | cons a as iha => simp only [List.map_cons, sumListInt, iha]
    let Ftrip : Part × Part × Part → Int := fun ⟨νH, νΓ, νS⟩ =>
      if Part.IsHorizStrip (Part.capM m Λ) νH ∧ Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧
         Part.IsHorizStrip (Part.botPart m Λ) νS ∧
         (Part.capM m Λ).size + (Part.rightPart m Λ).size + (Part.botPart m Λ).size =
           νH.size + νΓ.size + νS.size + α k then
        polyMul k (skewSchur k νH (Part.comp m β))
          (polyMul k (skewSchur k νΓ Part.empty) (skewSchur k νS Part.empty)) α
      else 0
    have hRHS_trip : sumListInt (fun νH => sumListInt (fun νΓ => sumListInt (fun νS => Ftrip (νH, νΓ, νS))
        (Part.subParts (Part.botPart m Λ))) (Part.subParts (Part.rightPart m Λ))) (Part.subParts (Part.capM m Λ)) =
      sumListInt Ftrip triples := by
      unfold triples; rw [hflat_sum]; apply sumListInt_congr; intro νH _
      rw [hflat_sum]; apply sumListInt_congr; intro νΓ _
      rw [hmap_sum]
    change _ = sumListInt (fun νH => sumListInt (fun νΓ => sumListInt (fun νS => Ftrip (νH, νΓ, νS))
      (Part.subParts (Part.botPart m Λ))) (Part.subParts (Part.rightPart m Λ))) (Part.subParts (Part.capM m Λ))
    rw [hRHS_trip]
    -- Map `subParts Λ` to `triples` via `decomp ν := (capM m ν, rightPart m ν, botPart m ν)`!
    let decomp : Part → Part × Part × Part := fun ν => (Part.capM m ν, Part.rightPart m ν, Part.botPart m ν)
    have hdecomp_inj : ∀ ν1 ν2, decomp ν1 = decomp ν2 → ν1 = ν2 := by
      intro ν1 ν2 heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun p => p.2.1) heq
      have h3 := congrArg (fun p => p.2.2) heq
      dsimp only [decomp] at h1 h2 h3
      apply Part.ext; intro r
      by_cases hr : r < m
      · have a := congrArg (fun p : Part => p.val r) h1
        have b := congrArg (fun p : Part => p.val r) h2
        unfold Part.capM at a; unfold Part.rightPart at b; dsimp only at a b
        simp only [if_pos hr] at a b; omega
      · have c := congrArg (fun p : Part => p.val (r - m)) h3
        unfold Part.botPart at c; dsimp only at c
        have hadd : m + (r - m) = r := by omega
        rw [hadd] at c; exact c
    -- Show `triples.Nodup`:
    have hnd_trip : triples.Nodup := by
      have hnd_flat : ∀ {α1 β1 : Type} (L1 : List α1) (g : α1 → List β1), L1.Nodup →
          (∀ a ∈ L1, (g a).Nodup) →
          (∀ a ∈ L1, ∀ b ∈ L1, a ≠ b → ∀ x ∈ g a, x ∉ g b) → (L1.flatMap g).Nodup := by
        intro α1 β1 L1 g hnd1 hndg hdisj
        induction L1 with
        | nil => simp
        | cons a as iha =>
          rw [List.nodup_cons] at hnd1
          rw [List.flatMap_cons]
          apply Part.nodup_append_of_disj (hndg a (List.mem_cons_self _ _))
            (iha hnd1.2 (fun x hx => hndg x (List.mem_cons_of_mem _ hx))
              (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne))
          intro x hx y hy hxy
          subst hxy
          rw [List.mem_flatMap] at hy
          obtain ⟨b, hb, hxb⟩ := hy
          exact hdisj a (List.mem_cons_self _ _) b (List.mem_cons_of_mem _ hb) (fun h => hnd1.1 (h ▸ hb)) x hx hxb
      unfold triples
      apply hnd_flat _ _ (Part.nodup_subParts _)
      · intro νH _
        apply hnd_flat _ _ (Part.nodup_subParts _)
        · intro νΓ _
          exact Part.nodup_map_of_inj (Part.nodup_subParts _) (fun _ _ _ _ h => by injection h with _ h2; injection h2)
        · intro νΓ1 _ νΓ2 _ hne x hx1 hx2
          rw [List.mem_map] at hx1 hx2
          obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
          injection h with _ h2; injection h2 with h3 _; exact hne h3.symm
      · intro νH1 _ νH2 _ hne x hx1 hx2
        rw [List.mem_flatMap] at hx1 hx2
        obtain ⟨_, _, h1⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        rw [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
        injection h with h3 _; exact hne h3.symm
    have hnd_map : ((Part.subParts Λ).map decomp).Nodup :=
      Part.nodup_map_of_inj (Part.nodup_subParts Λ) (fun _ _ _ _ h => hdecomp_inj _ _ h)
    -- Rewrite LHS as `sumListInt Ftrip ((Part.subParts Λ).map decomp)`!
    have hLHS_eq : sumListInt (fun ν => ((if Part.IsHorizStrip Λ ν ∧ Λ.size = ν.size + α k
          then Part.K_skew ν (Part.comp m β) (vecToRevList k α) else 0 : Nat) : Int)) (Part.subParts Λ) =
        sumListInt Ftrip ((Part.subParts Λ).map decomp) := by
      rw [hmap_sum]
      apply sumListInt_congr; intro ν hν
      have hνΛ := (Part.mem_subParts_iff Λ ν).mp hν
      by_cases hβν : Part.le (Part.comp m β) ν
      · have hν_row : ν.val (β.val 0) ≤ m := Nat.le_trans (hνΛ (β.val 0)) hrow
        have hν_col : ν.val m ≤ (Part.conj β).val 0 := Nat.le_trans (hνΛ m) hcol
        have hih := ih ν hβν hν_row hν_col α
        have hhs_iff : Part.IsHorizStrip Λ ν ↔
            Part.IsHorizStrip (Part.capM m Λ) (Part.capM m ν) ∧
            Part.IsHorizStrip (Part.rightPart m Λ) (Part.rightPart m ν) ∧
            Part.IsHorizStrip (Part.botPart m Λ) (Part.botPart m ν) := by
          constructor
          · intro hhs
            refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
            · unfold Part.capM; dsimp only
              have ⟨h1a, h1b⟩ := hhs r
              by_cases h1 : r + 1 < m
              · simp only [if_pos h1, if_pos (show r < m by omega)]; constructor <;> omega
              · by_cases h2 : r < m
                · simp only [if_neg h1, if_pos h2]; constructor <;> omega
                · simp only [if_neg h1, if_neg h2]; constructor <;> omega
            · unfold Part.rightPart; dsimp only
              have ⟨h1a, h1b⟩ := hhs r
              by_cases h1 : r + 1 < m
              · simp only [if_pos h1, if_pos (show r < m by omega)]; constructor <;> omega
              · by_cases h2 : r < m
                · simp only [if_neg h1, if_pos h2]; constructor <;> omega
                · simp only [if_neg h1, if_neg h2]; constructor <;> omega
            · unfold Part.botPart; dsimp only; exact hhs (m + r)
          · rintro ⟨h1, h2, h3⟩ r
            by_cases hrm1 : r + 1 < m
            · have ⟨a1, a2⟩ := h1 r; have ⟨b1, b2⟩ := h2 r
              unfold Part.capM at a1 a2; unfold Part.rightPart at b1 b2; dsimp only at a1 a2 b1 b2
              simp only [if_pos hrm1, if_pos (show r < m by omega)] at a1 a2 b1 b2
              constructor
              · omega
              · -- Need `Λ.val (r + 1) ≤ ν.val r`:
                by_cases hlt : r + 1 < β.val 0
                · have hν_ge : m ≤ ν.val r := by have := hβν r; have := hcomp_top r (by omega); omega
                  omega
                · have hΛ_le : Λ.val (r + 1) ≤ m := Nat.le_trans (Λ.anti_le (by omega)) hrow
                  omega
            · by_cases hrm : r < m
              · have ⟨a1, a2⟩ := h1 r; have ⟨b1, b2⟩ := h2 r
                unfold Part.capM at a1 a2; unfold Part.rightPart at b1 b2; dsimp only at a1 a2 b1 b2
                simp only [if_neg hrm1, if_pos hrm] at a1 a2 b1 b2
                constructor
                · omega
                · have hrm_eq : r = m - 1 := by omega
                  have hr1_eq : r + 1 = m := by omega
                  rw [hr1_eq, hrm_eq]
                  rcases hcomp_bot with hm0 | hge
                  · omega
                  · have := hβν (m - 1); omega
              · have c := h3 (r - m)
                unfold Part.botPart at c; dsimp only at c
                have hadd : m + (r - m) = r := by omega
                have hadd1 : m + (r - m + 1) = r + 1 := by omega
                rw [hadd, hadd1] at c; exact c
        have hsz_iff : Λ.size = ν.size + α k ↔
            (Part.capM m Λ).size + (Part.rightPart m Λ).size + (Part.botPart m Λ).size =
            (Part.capM m ν).size + (Part.rightPart m ν).size + (Part.botPart m ν).size + α k := by
          rw [← Part.size_decomp3 m Λ, ← Part.size_decomp3 m ν]
        unfold Ftrip decomp; dsimp only
        by_cases hc : Part.IsHorizStrip Λ ν ∧ Λ.size = ν.size + α k
        · obtain ⟨h1, h2, h3⟩ := hhs_iff.mp hc.1
          rw [if_pos hc, if_pos ⟨h1, h2, h3, hsz_iff.mp hc.2⟩]
          exact hih
        · rw [if_neg hc, if_neg (fun hc' => hc ⟨hhs_iff.mpr ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩, hsz_iff.mpr hc'.2.2.2⟩)]; rfl
      · -- `¬ comp m β ⊆ ν`: BOTH sides are 0!
        have hL0 : Part.K_skew ν (Part.comp m β) (vecToRevList k α) = 0 := by
          by_cases hpos : 0 < Part.K_skew ν (Part.comp m β) (vecToRevList k α)
          · exact absurd (Part.K_skew_size_eq hpos).1 hβν
          · omega
        have hnot_cap : ¬ Part.le (Part.comp m β) (Part.capM m ν) := by
          intro hle_c; apply hβν; intro r
          have h1 := hle_c r; unfold Part.capM at h1; dsimp only at h1
          by_cases hr : r < m
          · rw [if_pos hr] at h1; omega
          · rw [if_neg hr] at h1; omega
        have hR0 : skewSchur k (Part.capM m ν) (Part.comp m β) = polyZero := by
          funext u; unfold skewSchur polyZero
          by_cases hpos : 0 < Part.K_skew (Part.capM m ν) (Part.comp m β) (vecToRevList k u)
          · exact absurd (Part.K_skew_size_eq hpos).1 hnot_cap
          · have : Part.K_skew (Part.capM m ν) (Part.comp m β) (vecToRevList k u) = 0 := by omega
            rw [this]; rfl
        unfold Ftrip decomp; dsimp only
        rw [hL0, hR0, polyMul_comm, polyMul_zero_right]
        split <;> split <;> rfl
    rw [hLHS_eq]
    apply sumListInt_eq_of_support _ _ _ hnd_map hnd_trip
    rintro ⟨νH, νΓ, νS⟩ hne
    have hvalid : Part.IsHorizStrip (Part.capM m Λ) νH ∧ Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧
        Part.IsHorizStrip (Part.botPart m Λ) νS ∧
        (Part.capM m Λ).size + (Part.rightPart m Λ).size + (Part.botPart m Λ).size = νH.size + νΓ.size + νS.size + α k := by
      unfold Ftrip at hne; dsimp only at hne
      by_cases h : Part.IsHorizStrip (Part.capM m Λ) νH ∧ Part.IsHorizStrip (Part.rightPart m Λ) νΓ ∧
          Part.IsHorizStrip (Part.botPart m Λ) νS ∧
          (Part.capM m Λ).size + (Part.rightPart m Λ).size + (Part.botPart m Λ).size = νH.size + νΓ.size + νS.size + α k
      · exact h
      · exfalso; rw [if_neg h] at hne; exact hne rfl
    -- Also `comp m β ⊆ νH` (else `skewSchur k νH (comp m β) = 0`, contradicting `hne`)!
    have hβH : Part.le (Part.comp m β) νH := by
      exact Classical.byContradiction fun hnot => hne <| by
        unfold Ftrip; dsimp only; rw [if_pos hvalid]
        have hz : skewSchur k νH (Part.comp m β) = polyZero := by
          funext u; unfold skewSchur polyZero
          by_cases hpos : 0 < Part.K_skew νH (Part.comp m β) (vecToRevList k u)
          · exact absurd (Part.K_skew_size_eq hpos).1 hnot
          · have : Part.K_skew νH (Part.comp m β) (vecToRevList k u) = 0 := by omega
            rw [this]; rfl
        rw [hz, polyMul_comm, polyMul_zero_right]
    constructor
    · intro _
      unfold triples; rw [List.mem_flatMap]
      refine ⟨νH, (Part.mem_subParts_iff _ _).mpr (fun r => (hvalid.1 r).1), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨νΓ, (Part.mem_subParts_iff _ _).mpr (fun r => (hvalid.2.1 r).1), ?_⟩
      rw [List.mem_map]
      exact ⟨νS, (Part.mem_subParts_iff _ _).mpr (fun r => (hvalid.2.2.1 r).1), rfl⟩
    · intro _
      rw [List.mem_map]
      -- Construct `ν = glue3 m νH νΓ νS`!
      have hH_eq : ∀ r < m, νΓ.val r > 0 → νH.val r = m := fun r hr hpos => by
        have hΓ_le : νΓ.val r ≤ (Part.rightPart m Λ).val r := (hvalid.2.1 r).1
        unfold Part.rightPart at hΓ_le; dsimp only at hΓ_le; rw [if_pos hr] at hΓ_le
        have hr_lt : r < β.val 0 := by
          by_cases h : r < β.val 0
          · exact h
          · exfalso; have := Λ.anti_le (show β.val 0 ≤ r by omega); omega
        have h1 : m ≤ νH.val r := by have := hβH r; have := hcomp_top r hr_lt; omega
        have h2 : νH.val r ≤ m := by have := (hvalid.1 r).1; unfold Part.capM at this; dsimp only at this; rw [if_pos hr] at this; omega
        omega
      have hbot_le : m = 0 ∨ νS.val 0 ≤ νH.val (m - 1) := by
        rcases hcomp_bot with hm0 | hge
        · exact Or.inl hm0
        · right
          have h1 : νS.val 0 ≤ (Part.botPart m Λ).val 0 := (hvalid.2.2.1 0).1
          unfold Part.botPart at h1; dsimp only at h1; rw [Nat.add_zero] at h1
          have h2 : (Part.comp m β).val (m - 1) ≤ νH.val (m - 1) := hβH (m - 1)
          omega
      let ν := Part.glue3 m νH νΓ νS hH_eq hbot_le
      have hνΛ : Part.le ν Λ := by
        intro r; unfold ν Part.glue3; dsimp only
        by_cases hr : r < m
        · rw [if_pos hr]
          have a := (hvalid.1 r).1; have b := (hvalid.2.1 r).1
          unfold Part.capM at a; unfold Part.rightPart at b; dsimp only at a b
          rw [if_pos hr] at a b; omega
        · rw [if_neg hr]
          have c := (hvalid.2.2.1 (r - m)).1; unfold Part.botPart at c; dsimp only at c
          have hadd : m + (r - m) = r := by omega
          rw [hadd] at c; exact c
      refine ⟨ν, (Part.mem_subParts_iff Λ ν).mpr hνΛ, ?_⟩
      unfold decomp; congr 1
      · apply Part.ext; intro r; unfold Part.capM ν Part.glue3; dsimp only
        by_cases hr : r < m
        · rw [if_pos hr, if_pos hr]
          have hle : νH.val r ≤ m := by have := (hvalid.1 r).1; unfold Part.capM at this; dsimp only at this; rw [if_pos hr] at this; omega
          by_cases hpos : νΓ.val r > 0
          · have := hH_eq r hr hpos; omega
          · omega
        · rw [if_neg hr]
          have := (hvalid.1 r).1; unfold Part.capM at this; dsimp only at this; rw [if_neg hr] at this; omega
      · congr 1
        · apply Part.ext; intro r; unfold Part.rightPart ν Part.glue3; dsimp only
          by_cases hr : r < m
          · rw [if_pos hr, if_pos hr]
            have hle : νH.val r ≤ m := by have := (hvalid.1 r).1; unfold Part.capM at this; dsimp only at this; rw [if_pos hr] at this; omega
            by_cases hpos : νΓ.val r > 0
            · have := hH_eq r hr hpos; omega
            · omega
          · rw [if_neg hr]
            have := (hvalid.2.1 r).1; unfold Part.rightPart at this; dsimp only at this; rw [if_neg hr] at this; omega
        · apply Part.ext; intro r; unfold Part.botPart ν Part.glue3; dsimp only
          rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- **THEOREM (Disjoint-Union Factorization of `lrCoeff N Λ β' β^c`):**
    Under `β_0 + (conj β)_0 ≤ m`, `comp m β ⊆ Λ`, `Λ.val (β_0) ≤ m`, `Λ.val m ≤ (conj β)_0`, and `N ≥ m * m + β.size`:
    `lrCoeff N Λ (conj β) (comp m β) = ∑_{ρ ∈ subParts (rectPart N β.size)}
       lrCoeff N β (comp m (capM m Λ)) ρ *
       polyMul N (schurPoly N ρ) (polyMul N (schurPoly N (rightPart m Λ)) (alt N (botPart m Λ + δ_N))) (conj β + δ_N)`! -/
theorem lrCoeff_disj3 {N m : Nat} {β Λ : Part}
    (hm : β.val 0 + (Part.conj β).val 0 ≤ m)
    (hN : m * m + β.size ≤ N)
    (hle : Part.le (Part.comp m β) Λ)
    (hrow : Λ.val (β.val 0) ≤ m) (hcol : Λ.val m ≤ (Part.conj β).val 0)
    (hΛsz : Λ.size = (Part.conj β).size + (Part.comp m β).size) :
    lrCoeff N Λ (Part.conj β) (Part.comp m β) =
    sumListInt (fun ρ =>
      lrCoeff N β (Part.comp m (Part.capM m Λ)) ρ *
      polyMul N (schurPoly N ρ)
        (polyMul N (schurPoly N (Part.rightPart m Λ)) (alt N (Part.lamPlusDelta N (Part.botPart m Λ))))
        (Part.lamPlusDelta N (Part.conj β)))
      (Part.subParts (Part.rectPart N β.size)) := by
  have hβS : Part.InSquare m β := ⟨by omega, fun r hr => by
    by_cases hpos : 0 < β.val r
    · exfalso; have := (Part.conj_lt_iff β r 0).mpr hpos; omega
    · omega⟩
  have hβsz_le : β.size ≤ m * m := by have := Part.size_comp hβS; omega
  have hΛN : ∀ r, N ≤ r → Λ.val r = 0 := Part.val_eq_zero_of_size_le Λ N (by
    have := Part.size_comp hβS; rw [Part.size_conj] at hΛsz; omega)
  have hβ'N : ∀ r, N ≤ r → (Part.conj β).val r = 0 := Part.val_eq_zero_of_size_le _ N (by rw [Part.size_conj]; omega)
  have hcβN : ∀ r, N ≤ r → (Part.comp m β).val r = 0 := Part.val_eq_zero_of_size_le _ N (by have := Part.size_comp hβS; omega)
  have hcapN : ∀ r, N ≤ r → (Part.capM m Λ).val r = 0 := Part.val_eq_zero_of_size_le _ N (by
    have := Part.size_decomp3 m Λ; have := Part.size_comp hβS; rw [Part.size_conj] at hΛsz; omega)
  have hΓN : ∀ r, N ≤ r → (Part.rightPart m Λ).val r = 0 := Part.val_eq_zero_of_size_le _ N (by
    have := Part.size_decomp3 m Λ; have := Part.size_comp hβS; rw [Part.size_conj] at hΛsz; omega)
  have hSN : ∀ r, N ≤ r → (Part.botPart m Λ).val r = 0 := Part.val_eq_zero_of_size_le _ N (by
    have := Part.size_decomp3 m Λ; have := Part.size_comp hβS; rw [Part.size_conj] at hΛsz; omega)
  rw [lrCoeff_comm hβ'N hcβN, ← lrCoeff_eq_polyMul_skewSchur hΛN hcβN hβ'N]
  have hd3 : skewSchur N Λ (Part.comp m β) =
      polyMul N (skewSchur N (Part.capM m Λ) (Part.comp m β))
        (polyMul N (skewSchur N (Part.rightPart m Λ) Part.empty)
                   (skewSchur N (Part.botPart m Λ) Part.empty)) :=
    funext (skewSchur_disj3 m β hm N Λ hle hrow hcol)
  have hassoc : polyMul N (polyMul N (skewSchur N (Part.rightPart m Λ) Part.empty)
      (skewSchur N (Part.botPart m Λ) Part.empty)) (alt N (Part.lamPlusDelta N Part.empty)) =
    polyMul N (skewSchur N (Part.rightPart m Λ) Part.empty)
      (polyMul N (skewSchur N (Part.botPart m Λ) Part.empty) (alt N (Part.lamPlusDelta N Part.empty))) :=
    funext (polyMul_assoc N _ _ _)
  rw [hd3, polyMul_assoc, hassoc]
  -- Collapse `skewSchur N (botPart m Λ) empty * alt N δ = alt N (botPart m Λ + δ)`:
  have hS_eq : polyMul N (skewSchur N (Part.botPart m Λ) Part.empty) (alt N (Part.lamPlusDelta N Part.empty)) =
      alt N (Part.lamPlusDelta N (Part.botPart m Λ)) :=
    funext (skewSchur_empty_mul_alt_empty N _ hSN)
  -- And `skewSchur N (rightPart m Λ) empty * alt N (Σ + δ) = schurPoly N (rightPart m Λ) * alt N (Σ + δ)`:
  have hΓ_eq : polyMul N (skewSchur N (Part.rightPart m Λ) Part.empty) (alt N (Part.lamPlusDelta N (Part.botPart m Λ))) =
      polyMul N (schurPoly N (Part.rightPart m Λ)) (alt N (Part.lamPlusDelta N (Part.botPart m Λ))) := by
    funext u
    have h1 : alt N (Part.lamPlusDelta N (Part.botPart m Λ)) =
        polyMul N (schurPoly N (Part.botPart m Λ)) (alt N (Part.lamPlusDelta N Part.empty)) :=
      (funext (schurPoly_mul_alt_empty hSN)).symm
    rw [h1, ← polyMul_assoc, ← polyMul_assoc]
    have hc1 : polyMul N (skewSchur N (Part.rightPart m Λ) Part.empty) (schurPoly N (Part.botPart m Λ)) =
        polyMul N (schurPoly N (Part.botPart m Λ)) (skewSchur N (Part.rightPart m Λ) Part.empty) :=
      funext (polyMul_comm N _ _)
    have hc2 : polyMul N (schurPoly N (Part.rightPart m Λ)) (schurPoly N (Part.botPart m Λ)) =
        polyMul N (schurPoly N (Part.botPart m Λ)) (schurPoly N (Part.rightPart m Λ)) :=
      funext (polyMul_comm N _ _)
    rw [hc1, hc2, polyMul_assoc, polyMul_assoc]
    have heq : polyMul N (skewSchur N (Part.rightPart m Λ) Part.empty) (alt N (Part.lamPlusDelta N Part.empty)) =
        polyMul N (schurPoly N (Part.rightPart m Λ)) (alt N (Part.lamPlusDelta N Part.empty)) := by
      funext w; rw [skewSchur_empty_mul_alt_empty N _ hΓN, schurPoly_mul_alt_empty hΓN]
    rw [heq]
  rw [hS_eq, hΓ_eq]
  -- Expand `skewSchur N (capM m Λ) (comp m β)` in `skewSchur N ρ empty`!
  have hcap_exp : skewSchur N (Part.capM m Λ) (Part.comp m β) =
      fun u => sumListInt (fun ρ => lrCoeff N (Part.capM m Λ) (Part.comp m β) ρ * skewSchur N ρ Part.empty u)
        (Part.subParts (Part.rectPart N β.size)) := by
    funext u; unfold skewSchur
    rw [K_skew_eq_sum_lr hcapN hcβN (vecToRevList N u)]
    apply sumListInt_eq_of_support _ _ _ (Part.nodup_subParts _) (Part.nodup_subParts _)
    intro ρ hne
    have hpos : 0 < Part.K_skew ρ Part.empty (vecToRevList N u) := by
      by_cases h0 : Part.K_skew ρ Part.empty (vecToRevList N u) = 0
      · exfalso; rw [h0] at hne; simp at hne
      · omega
    have hρsz : ρ.size = Part.listSum (vecToRevList N u) := by
      have := (Part.K_skew_size_eq hpos).2; rw [Part.size_empty, Nat.zero_add] at this; exact this
    have hρN : ∀ r, N ≤ r → ρ.val r = 0 := by
      have hlen := Part.K_skew_empty_len_le hpos
      have hvlen : ∀ n (w : Nat → Nat), (vecToRevList n w).length = n := by
        intro n w; induction n with | zero => rfl | succ j ihj => simp [vecToRevList, ihj]
      rw [hvlen] at hlen; exact hlen
    have hlr_ne : lrCoeff N (Part.capM m Λ) (Part.comp m β) ρ ≠ 0 := fun h => hne (by rw [h, Int.zero_mul])
    have hsz_cap := lrCoeff_size_eq hcapN hcβN hρN hlr_ne
    have hcap_le_mm : (Part.capM m Λ).size ≤ m * m := by have := Part.size_comp (Part.inSquare_capM m Λ); omega
    have hcβ_sz := Part.size_comp hβS
    rw [Part.mem_subParts_iff, Part.mem_subParts_iff]
    exact ⟨fun _ => Part.le_rectPart hρN (by omega), fun _ => Part.le_rectPart hρN (by omega)⟩
  rw [hcap_exp, polyMul_comm, polyMul_sumListInt_right]
  apply sumListInt_congr; intro ρ hρ
  have hρN := Part.val_eq_zero_of_mem_subParts_rectPart hρ
  have hsm := polyMul_smul_left N (lrCoeff N (Part.capM m Λ) (Part.comp m β) ρ) (skewSchur N ρ Part.empty)
    (polyMul N (schurPoly N (Part.rightPart m Λ)) (alt N (Part.lamPlusDelta N (Part.botPart m Λ))))
    (Part.lamPlusDelta N (Part.conj β))
  unfold polySmul at hsm
  rw [polyMul_comm, hsm]
  congr 1
  · -- By 180° rotation invariance `lrCoeff_comp`, `lrCoeff N (capM m Λ) (comp m β) ρ = lrCoeff N β (comp m (capM m Λ)) ρ`!
    have h1 := lrCoeff_comp (N := N) (m := m) (lam := β) (μ := Part.comp m (Part.capM m Λ)) (ν := ρ)
      (by omega) hβS Part.inSquare_comp hρN
    rw [Part.comp_comp (Part.inSquare_capM m Λ)] at h1
    exact h1
  · -- Replace `skewSchur N ρ empty` with `schurPoly N ρ` inside `polyMul`:
    have h1 : alt N (Part.lamPlusDelta N (Part.botPart m Λ)) =
        polyMul N (schurPoly N (Part.botPart m Λ)) (alt N (Part.lamPlusDelta N Part.empty)) :=
      (funext (schurPoly_mul_alt_empty hSN)).symm
    have hassoc1 : polyMul N (schurPoly N (Part.rightPart m Λ))
        (polyMul N (schurPoly N (Part.botPart m Λ)) (alt N (Part.lamPlusDelta N Part.empty))) =
      polyMul N (polyMul N (schurPoly N (Part.rightPart m Λ)) (schurPoly N (Part.botPart m Λ)))
        (alt N (Part.lamPlusDelta N Part.empty)) :=
      (funext (polyMul_assoc N _ _ _)).symm
    rw [h1, hassoc1, ← polyMul_assoc, ← polyMul_assoc]
    have hc1 : polyMul N (skewSchur N ρ Part.empty) (polyMul N (schurPoly N (Part.rightPart m Λ)) (schurPoly N (Part.botPart m Λ))) =
        polyMul N (polyMul N (schurPoly N (Part.rightPart m Λ)) (schurPoly N (Part.botPart m Λ))) (skewSchur N ρ Part.empty) :=
      funext (polyMul_comm N _ _)
    have hc2 : polyMul N (schurPoly N ρ) (polyMul N (schurPoly N (Part.rightPart m Λ)) (schurPoly N (Part.botPart m Λ))) =
        polyMul N (polyMul N (schurPoly N (Part.rightPart m Λ)) (schurPoly N (Part.botPart m Λ))) (schurPoly N ρ) :=
      funext (polyMul_comm N _ _)
    rw [hc1, hc2, polyMul_assoc, polyMul_assoc]
    have heq : polyMul N (skewSchur N ρ Part.empty) (alt N (Part.lamPlusDelta N Part.empty)) =
        polyMul N (schurPoly N ρ) (alt N (Part.lamPlusDelta N Part.empty)) := by
      funext w; rw [skewSchur_empty_mul_alt_empty N ρ hρN, schurPoly_mul_alt_empty hρN]
    rw [heq, polyMul_assoc, polyMul_assoc]

/-! ## Section 9: Main Theorems — Ballantine–Orellana (2013) Lex-Minimality Conjecture & Type-1 Non-Covering -/

/-- Construct the partition `(η^c + γ, ∅)` inside `m` rows (valid whenever `η ⊆ (m^m)` and `∀ r ≥ m, γ_r = 0`). -/
def Part.squareJoinEmpty (m : Nat) (η γ : Part) : Part where
  val r := if r < m then (Part.comp m η).val r + γ.val r else 0
  anti r := by
    dsimp only
    by_cases h1 : r + 1 < m
    · rw [if_pos h1, if_pos (by omega)]; have := (Part.comp m η).anti r; have := γ.anti r; omega
    · rw [if_neg h1]; exact Nat.zero_le _
  bound := ⟨m, fun r hr => by dsimp only; rw [if_neg (by omega)]⟩

theorem Part.lexLt_of_le_of_lexLt {A B C : Part} (hAB : Part.le A B) (hBC : Part.lexLt B C) :
    Part.lexLt A C := by
  obtain ⟨k, hpre, hlt⟩ := hBC
  -- Either `A` already differs from `B` at some `j < k` (where `A_j < B_j = C_j`), or `A` agrees with `B` on `< k` and `A_k ≤ B_k < C_k`!
  have haux : ∀ m ≤ k, (∀ j < m, A.val j = B.val j) ∨ ∃ j < m, (∀ i < j, A.val i = B.val i) ∧ A.val j < B.val j := by
    intro m hm; induction m with
    | zero => exact Or.inl (fun _ h => by omega)
    | succ r ihr =>
      rcases ihr (by omega) with hall | ⟨j, hj, hp, hltj⟩
      · by_cases hEq : A.val r = B.val r
        · refine Or.inl (fun j hj => ?_)
          by_cases h1 : j < r
          · exact hall j h1
          · rw [show j = r by omega]; exact hEq
        · exact Or.inr ⟨r, Nat.lt_succ_self r, hall, by have := hAB r; omega⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hp, hltj⟩
  rcases haux k (Nat.le_refl k) with hall | ⟨j, hj, hp, hltj⟩
  · exact ⟨k, fun i hi => by rw [hall i hi, hpre i hi], Nat.lt_of_le_of_lt (hAB k) hlt⟩
  · exact ⟨j, fun i hi => by rw [hp i hi, hpre i (Nat.lt_trans hi hj)], by rw [← hpre j hj]; exact hltj⟩

/-- **MAIN THEOREM 1 (Ballantine–Orellana 2013, `arXiv:1310.2930`, Section 3.3 — Lex-Minimality Conjecture):**
    For EVERY partition `β`, let `κ = β ∩ β'` and `η_0 = rowSort β κ` (the nonzero row lengths of
    `β / (β ∩ β')` sorted in decreasing order). For EVERY `m ≥ β_1 + ℓ(β)` and `N ≥ m^2 + |β|`:
    1. Every partition `η <_{lex} η_0` (with `η ⊆ (m^m)`) has `c^{(η^c + γ, σ)}_{β', β^c} = 0`
       for ALL `γ, σ` and ANY valid partition `Λ` representing `(η^c + γ, σ)`.
    2. For `Λ_0 = (η_0^c + η_0', ∅)`, `c^{Λ_0}_{β', β^c} = 1`! -/
theorem ballantine_orellana_lex_minimality (β : Part) (m N : Nat)
    (hm : β.val 0 + (Part.conj β).val 0 ≤ m) (hN : m * m + β.size ≤ N) :
    let κ := Part.inter β (Part.conj β)
    let η0 := Part.rowSort β κ
    (∀ (η γ σ Λ : Part), Part.InSquare m η → Part.lexLt η η0 →
      (∀ r < m, Λ.val r = (Part.comp m η).val r + γ.val r) →
      (∀ r, Λ.val (m + r) = σ.val r) →
      lrCoeff N Λ (Part.conj β) (Part.comp m β) = 0) ∧
    lrCoeff N (Part.squareJoinEmpty m η0 (Part.conj η0)) (Part.conj β) (Part.comp m β) = 1 := by
  intro κ η0
  have hβS : Part.InSquare m β := ⟨by omega, fun r hr => by
    by_cases hpos : 0 < β.val r
    · exfalso; have := (Part.conj_lt_iff β r 0).mpr hpos; omega
    · omega⟩
  have hβsz_le : β.size ≤ m * m := by have := Part.size_comp hβS; omega
  have hκβ : Part.le κ β := Part.inter_le_left β (Part.conj β)
  have hκβ' : Part.le κ (Part.conj β) := Part.inter_le_right β (Part.conj β)
  have hβN : ∀ r, N ≤ r → β.val r = 0 := Part.val_eq_zero_of_size_le β N (by omega)
  have hβ'N : ∀ r, N ≤ r → (Part.conj β).val r = 0 := Part.val_eq_zero_of_size_le _ N (by rw [Part.size_conj]; omega)
  have hcβN : ∀ r, N ≤ r → (Part.comp m β).val r = 0 := Part.val_eq_zero_of_size_le _ N (by have := Part.size_comp hβS; omega)
  have hκN : ∀ r, N ≤ r → κ.val r = 0 := Part.val_eq_zero_of_size_le κ N (Nat.le_trans (Part.size_le_of_le hκβ) (by omega))
  have hη0sz : η0.size + κ.size = β.size := Part.size_rowSort β κ hκβ
  have hη0N : ∀ r, N ≤ r → η0.val r = 0 := Part.val_eq_zero_of_size_le η0 N (by omega)
  have hη0'N : ∀ r, N ≤ r → (Part.conj η0).val r = 0 := Part.val_eq_zero_of_size_le _ N (by rw [Part.size_conj]; omega)
  constructor
  · -- Part 1: Vanishing for ALL `η <_{lex} η0`!
    intro η γ σ Λ hηS hlex hΛ_top hΛ_bot
    exact Classical.byContradiction fun hne => by
      -- First check `Λ.size = |β'| + |β^c|`, `β^c ⊆ Λ`, `Λ_{β_0} ≤ m`, `Λ_m ≤ (conj β)_0`:
      have hΛN : ∀ r, N ≤ r → Λ.val r = 0 := fun r hr => by
        -- Wait: what if `Λ` isn't supported on `< N`? Wait: `lrCoeff N Λ β' β^c ≠ 0` only uses `Λ` on `< N`,
        -- wait: if `Λ.val r > 0` for `r ≥ N`, can `lrCoeff N Λ β' β^c` be nonzero?
        -- Actually, `Λ` has `Λ.val r = σ.val (r - m)`, and if `N ≥ Λ.size`... wait: `Λ` might have huge `γ, σ`!
        -- Let's check `sumRange` of `Λ + δ_N`: `lrCoeff N Λ β' β^c ≠ 0` implies `sumRange Λ.val N = |β'| + |β^c|`,
        -- AND since `Λ` is a partition (decreasing!), if `Λ.val N ≥ 1`, then `sumRange Λ.val N ≥ N ≥ m^2 + |β| > |β'| + |β^c|`!
        -- SO `Λ.val N = 0` IS AUTOMATICALLY FORCED BY `N > |β'| + |β^c|`!!
        by_cases hpos : 0 < Λ.val r
        · exfalso
          have hsum_eq : sumRange (Part.lamPlusDelta N Λ) N = (Part.conj β).size + (Part.comp m β).size + sumRange (fun i => N - 1 - i) N := by
            exact Classical.byContradiction fun hdeg => hne <| by
              unfold lrCoeff
              exact polyMul_deg (d1 := (Part.conj β).size) (d2 := (Part.comp m β).size + sumRange (fun i => N - 1 - i) N)
                (schurPoly_deg hβ'N) (alt_lamPlusDelta_deg N (Part.comp m β) hcβN) (Part.lamPlusDelta N Λ) (by omega)
          have hsum_Λ : sumRange (Part.lamPlusDelta N Λ) N = sumRange Λ.val N + sumRange (fun i => N - 1 - i) N := by
            rw [← sumRange_add]; apply sumRange_congr; intro i hi; unfold Part.lamPlusDelta; rw [if_pos hi]
          have hge_N : N ≤ sumRange Λ.val N := by
            have hall : ∀ i < N, 1 ≤ Λ.val i := fun i hi => by have := Λ.anti_le (show i ≤ r by omega); omega
            have haux : ∀ n ≤ N, n ≤ sumRange Λ.val n := by
              intro n hn; induction n with
              | zero => simp [sumRange]
              | succ k ihk => rw [sumRange_succ]; have := ihk (by omega); have := hall k (by omega); omega
            exact haux N (Nat.le_refl N)
          have hcβ_sz := Part.size_comp hβS
          rw [Part.size_conj] at hsum_eq
          -- Wait: `|β'| + |β^c| = |β| + (m^2 - |β|) = m^2`!!
          -- So `m^2 < N` (when `β.size > 0`, or if `β = empty` then `η0 = empty`, impossible since `lexLt η empty` is false!!)!
          have hβpos : 0 < β.size := by
            by_cases h0 : β.size = 0
            · exfalso
              have hη0_0 : η0.size = 0 := by omega
              obtain ⟨k, _, hlt⟩ := hlex
              have h1 := η0.val_le_size k; omega
            · omega
          omega
        · omega
      have hΛsz : Λ.size = (Part.conj β).size + (Part.comp m β).size := lrCoeff_size_eq hΛN hβ'N hcβN hne
      have hle_cβ : Part.le (Part.comp m β) Λ := lrCoeff_le_right hΛN hβ'N hcβN hne
      have hβ'_len : ∀ r, β.val 0 ≤ r → (Part.conj β).val r = 0 := fun r hr => by
        by_cases hpos : 0 < (Part.conj β).val r
        · exfalso; have := (Part.conj_lt_iff β 0 r).mp hpos; omega
        · omega
      have hΛ_row : Λ.val (β.val 0) ≤ m := by
        have hne' : lrCoeff N Λ (Part.comp m β) (Part.conj β) ≠ 0 := by rw [lrCoeff_comm hcβN hβ'N]; exact hne
        exact lrCoeff_row_bound hΛN hcβN hβ'N Part.inSquare_comp.1 hβ'_len hne'
      have hΛ'N : ∀ r, N ≤ r → (Part.conj Λ).val r = 0 := Part.val_eq_zero_of_size_le _ N (by
        rw [Part.size_conj, hΛsz, Part.size_conj]; have := Part.size_comp hβS; omega)
      have hcβ'N : ∀ r, N ≤ r → (Part.conj (Part.comp m β)).val r = 0 := Part.val_eq_zero_of_size_le _ N (by
        rw [Part.size_conj]; have := Part.size_comp hβS; omega)
      have hβ''N : ∀ r, N ≤ r → (Part.conj (Part.conj β)).val r = 0 := by rw [Part.conj_conj]; exact hβN
      have hΛ_col : Λ.val m ≤ (Part.conj β).val 0 := by
        have hne' : lrCoeff N Λ (Part.comp m β) (Part.conj β) ≠ 0 := by rw [lrCoeff_comm hcβN hβ'N]; exact hne
        exact lrCoeff_col_bound (by rw [hΛsz, Part.size_conj]; have := Part.size_comp hβS; omega)
          hΛN hcβN hβ'N hΛ'N hcβ'N hβ''N Part.inSquare_comp.2 (Nat.le_refl _) hne'
      -- Now apply `lrCoeff_disj3`!
      rw [lrCoeff_disj3 hm hN hle_cβ hΛ_row hΛ_col hΛsz] at hne
      -- Show EVERY term in the `sumListInt` is 0!
      have hall0 : sumListInt (fun ρ =>
          lrCoeff N β (Part.comp m (Part.capM m Λ)) ρ *
          polyMul N (schurPoly N ρ)
            (polyMul N (schurPoly N (Part.rightPart m Λ)) (alt N (Part.lamPlusDelta N (Part.botPart m Λ))))
            (Part.lamPlusDelta N (Part.conj β)))
          (Part.subParts (Part.rectPart N β.size)) =
        sumListInt (fun _ => 0) (Part.subParts (Part.rectPart N β.size)) := by
        apply sumListInt_congr; intro ρ hρ
        by_cases h1 : lrCoeff N β (Part.comp m (Part.capM m Λ)) ρ = 0
        · rw [h1, Int.zero_mul]
        · by_cases h2 : polyMul N (schurPoly N ρ)
              (polyMul N (schurPoly N (Part.rightPart m Λ)) (alt N (Part.lamPlusDelta N (Part.botPart m Λ))))
              (Part.lamPlusDelta N (Part.conj β)) = 0
          · rw [h2, Int.mul_zero]
          · exfalso
            have hρN := Part.val_eq_zero_of_mem_subParts_rectPart hρ
            have hΓN : ∀ r, N ≤ r → (Part.rightPart m Λ).val r = 0 := Part.val_eq_zero_of_size_le _ N (by
              have := Part.size_decomp3 m Λ; have := Part.size_comp hβS; rw [Part.size_conj] at hΛsz; omega)
            have hSN : ∀ r, N ≤ r → (Part.botPart m Λ).val r = 0 := Part.val_eq_zero_of_size_le _ N (by
              have := Part.size_decomp3 m Λ; have := Part.size_comp hβS; rw [Part.size_conj] at hΛsz; omega)
            -- From `h2 ≠ 0`, deduce `Part.le ρ (Part.conj β)`!
            have hρβ' : Part.le ρ (Part.conj β) := by
              rw [funext (schurPoly_mul_alt hΓN hSN), polyMul_sumListInt_right] at h2
              -- Since the sum is nonzero, some `τ` term is nonzero:
              have hex : ∃ τ ∈ Part.subParts (Part.rectPart N ((Part.rightPart m Λ).size + (Part.botPart m Λ).size)),
                  polyMul N (schurPoly N ρ) (fun u => lrCoeff N τ (Part.rightPart m Λ) (Part.botPart m Λ) * alt N (Part.lamPlusDelta N τ) u)
                    (Part.lamPlusDelta N (Part.conj β)) ≠ 0 := by
                exact Classical.byContradiction fun hno => h2 <| by
                  rw [sumListInt_congr (fun τ hτ => Classical.byContradiction fun hc => hno ⟨τ, hτ, hc⟩), sumListInt_zero]
              obtain ⟨τ, hτ, hτne⟩ := hex
              have hτN := Part.val_eq_zero_of_mem_subParts_rectPart hτ
              have hsm := polyMul_smul_left N (lrCoeff N τ (Part.rightPart m Λ) (Part.botPart m Λ))
                (alt N (Part.lamPlusDelta N τ)) (schurPoly N ρ) (Part.lamPlusDelta N (Part.conj β))
              unfold polySmul at hsm
              rw [polyMul_comm, hsm, polyMul_comm] at hτne
              have hlr_ne : lrCoeff N (Part.conj β) ρ τ ≠ 0 := fun h => hτne (by unfold lrCoeff at h; rw [h, Int.mul_zero])
              exact lrCoeff_le_left hβ'N hρN hτN hlr_ne
            -- From `h1 ≠ 0`, deduce `Part.le ρ β` and `Part.dom (Part.rowSort β ρ) (Part.comp m (Part.capM m Λ))`!
            let ηtilde := Part.comp m (Part.capM m Λ)
            have hηtildeN : ∀ r, N ≤ r → ηtilde.val r = 0 := Part.val_eq_zero_of_size_le _ N (by
              unfold ηtilde; have := Part.size_comp (Part.inSquare_capM m Λ); omega)
            have hρβ : Part.le ρ β := lrCoeff_le_right hβN hηtildeN hρN h1
            have hρκ : Part.le ρ κ := fun r => by unfold κ Part.inter; dsimp only; have := hρβ r; have := hρβ' r; omega
            have hdom : Part.dom (Part.rowSort β ρ) ηtilde := lrCoeff_dom_rowSort (by omega) hρβ hηtildeN h1
            -- Also `ηtilde ⊆ η`!
            have hηtilde_le : Part.le ηtilde η := by
              intro r; unfold ηtilde Part.comp Part.capM; dsimp only
              by_cases hr : r < m
              · rw [if_pos hr, if_pos (by omega), hΛ_top (m - 1 - r) (by omega)]
                unfold Part.comp; dsimp only; rw [if_pos (by omega)]
                have hidx : m - 1 - (m - 1 - r) = r := by omega
                rw [hidx]; have := Part.inSquare_val_le hηS r; omega
              · rw [if_neg hr]; exact Nat.zero_le _
            -- `ηtilde ⊆ η <_{lex} η0` ⇒ `ηtilde <_{lex} η0`!
            have hlex_t : Part.lexLt ηtilde η0 := Part.lexLt_of_le_of_lexLt hηtilde_le hlex
            -- `ρ ⊆ κ ⊆ β` ⇒ `η0 ⊆ rowSort β ρ`!
            have hη0_le : Part.le η0 (Part.rowSort β ρ) := Part.rowSort_le_of_inner_le hρκ
            -- `ηtilde <_{lex} η0` and `η0 ⊆ rowSort β ρ` ⇒ `ηtilde <_{lex} rowSort β ρ`!
            -- Wait: if `ηtilde <_{lex} η0` and `η0 ⊆ rowSort β ρ`, then at the first index `k` where `ηtilde_k < η0_k`,
            -- either `η0_j < (rowSort β ρ)_j` for some `j < k` (giving `ηtilde_j = η0_j < (rowSort β ρ)_j`),
            -- or `ηtilde_k < η0_k ≤ (rowSort β ρ)_k`! So `Part.lexLt ηtilde (Part.rowSort β ρ)`!
            have hlex_ρ : Part.lexLt ηtilde (Part.rowSort β ρ) := by
              obtain ⟨k, hpre, hlt⟩ := hlex_t
              have haux : ∀ n ≤ k, (∀ j < n, η0.val j = (Part.rowSort β ρ).val j) ∨
                  ∃ j < n, (∀ i < j, η0.val i = (Part.rowSort β ρ).val i) ∧ η0.val j < (Part.rowSort β ρ).val j := by
                intro n hn; induction n with
                | zero => exact Or.inl (fun _ h => by omega)
                | succ s ihs =>
                  rcases ihs (by omega) with hall | ⟨j, hj, hp, hltj⟩
                  · by_cases hEq : η0.val s = (Part.rowSort β ρ).val s
                    · refine Or.inl (fun j hj => ?_)
                      by_cases h1 : j < s
                      · exact hall j h1
                      · rw [show j = s by omega]; exact hEq
                    · exact Or.inr ⟨s, Nat.lt_succ_self s, hall, by have := hη0_le s; omega⟩
                  · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hp, hltj⟩
              rcases haux k (Nat.le_refl k) with hall | ⟨j, hj, hp, hltj⟩
              · exact ⟨k, fun i hi => by rw [hpre i hi, hall i hi], Nat.lt_of_lt_of_le hlt (hη0_le k)⟩
              · exact ⟨j, fun i hi => by rw [hpre i (Nat.lt_trans hi hj), hp i hi], by rw [hpre j hj]; exact hltj⟩
            -- Contradicts `Part.not_lexLt_of_dom hdom`!
            exact Part.not_lexLt_of_dom hdom hlex_ρ
      rw [hall0, sumListInt_zero] at hne
      exact hne rfl
  · -- Part 2: Multiplicity-1 at `Λ0 = (η0^c + η0', ∅)`!
    let Λ0 := Part.squareJoinEmpty m η0 (Part.conj η0)
    -- Show `η0.val 0 ≤ β.val 0` and `(conj η0).val 0 ≤ (conj β).val 0`:
    have hη0_w : η0.val 0 ≤ β.val 0 := by
      -- Every row of `β / κ` has length `≤ β.val 0`, so `(conj η0).val (β.val 0) = 0`!
      by_cases hle : η0.val 0 ≤ β.val 0
      · exact hle
      · exfalso
        have hlt : β.val 0 < η0.val 0 := by omega
        have hpos : 0 < (Part.conj η0).val (β.val 0) := (Part.conj_lt_iff η0 0 (β.val 0)).mpr hlt
        unfold η0 at hpos; rw [Part.conj_rowSort] at hpos
        unfold Part.rowSortConj countRange at hpos; dsimp only at hpos
        have hz : ∀ n, sumRange (fun i => if decide (β.val 0 < β.val i - κ.val i) then 1 else 0) n = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ s ihs =>
            rw [sumRange_succ, ihs]
            have hle_s : β.val s ≤ β.val 0 := β.anti_le (Nat.zero_le s)
            rw [decide_eq_false (by omega)]; rfl
        rw [hz β.lenBound] at hpos; omega
    have hη0_len : (Part.conj η0).val 0 ≤ (Part.conj β).val 0 := by
      unfold η0; rw [Part.conj_rowSort]; unfold Part.rowSortConj countRange; dsimp only
      -- Every `i` with `0 < β.val i - κ.val i` has `0 < β.val i`!
      have hle_c : sumRange (fun i => if decide (0 < β.val i - κ.val i) then 1 else 0) β.lenBound ≤
          sumRange (fun i => if decide (0 < β.val i) then 1 else 0) β.lenBound := by
        apply sumRange_le; intro i _
        by_cases h1 : 0 < β.val i - κ.val i
        · rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true (by omega))]; exact Nat.le_refl 1
        · rw [if_neg (by rw [decide_eq_false h1]; decide)]; exact Nat.zero_le _
      exact hle_c
    have hη0_le_len : ∀ r, (Part.conj β).val 0 ≤ r → η0.val r = 0 := fun r hr => by
      by_cases hpos : 0 < η0.val r
      · exfalso; have := (Part.conj_lt_iff η0 r 0).mpr hpos; omega
      · omega
    have hη0'_le_w : ∀ r, β.val 0 ≤ r → (Part.conj η0).val r = 0 := fun r hr => by
      by_cases hpos : 0 < (Part.conj η0).val r
      · exfalso; have := (Part.conj_lt_iff η0 0 r).mp hpos; omega
      · omega
    have hη0S : Part.InSquare m η0 := ⟨by omega, fun r hr => hη0_le_len r (by omega)⟩
    -- Notice: for `r < β.val 0`, `(comp m η0).val r = m` (since `m - 1 - r ≥ m - β.val 0 ≥ (conj β).val 0`)!
    have hcη0_top : ∀ r < β.val 0, (Part.comp m η0).val r = m := fun r hr => by
      unfold Part.comp; dsimp only; rw [if_pos (by omega)]
      rw [hη0_le_len (m - 1 - r) (by omega)]; omega
    -- Compute `capM m Λ0 = comp m η0`, `rightPart m Λ0 = conj η0`, `botPart m Λ0 = empty`!
    have hcap0 : Part.capM m Λ0 = Part.comp m η0 := by
      apply Part.ext; intro r; unfold Part.capM Λ0 Part.squareJoinEmpty; dsimp only
      by_cases hr : r < m
      · rw [if_pos hr, if_pos hr]
        by_cases hrw : r < β.val 0
        · rw [hcη0_top r hrw]; omega
        · rw [hη0'_le_w r (by omega), Nat.add_zero]
          have := Part.inSquare_val_le (@Part.inSquare_comp m η0) r; omega
      · rw [if_neg hr]; unfold Part.comp; dsimp only; rw [if_neg hr]
    have hright0 : Part.rightPart m Λ0 = Part.conj η0 := by
      apply Part.ext; intro r; unfold Part.rightPart Λ0 Part.squareJoinEmpty; dsimp only
      by_cases hr : r < m
      · rw [if_pos hr, if_pos hr]
        by_cases hrw : r < β.val 0
        · rw [hcη0_top r hrw]; omega
        · rw [hη0'_le_w r (by omega), Nat.add_zero]
          have := Part.inSquare_val_le (@Part.inSquare_comp m η0) r; omega
      · rw [if_neg hr, hη0'_le_w r (by omega)]
    have hbot0 : Part.botPart m Λ0 = Part.empty := by
      apply Part.ext; intro r; unfold Part.botPart Λ0 Part.squareJoinEmpty Part.empty; dsimp only
      rw [if_neg (by omega)]
    -- Check hypotheses of `lrCoeff_disj3`:
    have hΛ0_le : Part.le (Part.comp m β) Λ0 := by
      intro r; unfold Λ0 Part.squareJoinEmpty; dsimp only
      by_cases hr : r < m
      · rw [if_pos hr]
        have hη0_le_β : Part.le η0 β := by
          -- Every row `r` of `η0` satisfies `η0_r ≤ β_r`! Wait: is `η0 ⊆ β` always true?
          -- YES! Because `η0 = rowSort β κ` has `β_r - κ_r` sorted decreasingly, and `β` is ALREADY decreasing with `β_r - κ_r ≤ β_r`!
          -- Proof: for any `c`, `(conj η0)_c = #{i : c < β_i - κ_i} ≤ #{i : c < β_i} = (conj β)_c`!
          rw [Part.conj_le_iff]
          intro c; unfold η0; rw [Part.conj_rowSort]; unfold Part.rowSortConj Part.conj countRange; dsimp only
          apply sumRange_le; intro i _
          by_cases h1 : c < β.val i - κ.val i
          · rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true (by omega))]; exact Nat.le_refl 1
          · rw [if_neg (by rw [decide_eq_false h1]; decide)]; exact Nat.zero_le _
        have h1 := (Part.comp_le_comp_iff hβS hη0S).mpr hη0_le_β r
        omega
      · rw [if_neg hr]; unfold Part.comp; dsimp only; rw [if_neg hr]; exact Nat.le_refl 0
    have hΛ0_row : Λ0.val (β.val 0) ≤ m := by
      unfold Λ0 Part.squareJoinEmpty; dsimp only
      by_cases hr : β.val 0 < m
      · rw [if_pos hr, hη0'_le_w (β.val 0) (Nat.le_refl _), Nat.add_zero]
        exact Part.inSquare_val_le (@Part.inSquare_comp m η0) (β.val 0)
      · rw [if_neg hr]; exact Nat.zero_le _
    have hΛ0_col : Λ0.val m ≤ (Part.conj β).val 0 := by
      unfold Λ0 Part.squareJoinEmpty; dsimp only; rw [if_neg (Nat.lt_irrefl m)]; exact Nat.zero_le _
    have hΛ0_sz : Λ0.size = (Part.conj β).size + (Part.comp m β).size := by
      rw [Part.size_decomp3 m Λ0, hcap0, hright0, hbot0, Part.size_empty, Nat.add_zero, Part.size_conj]
      have h1 := Part.size_comp hη0S
      have h2 := Part.size_comp hβS
      rw [Part.size_conj]; omega
    rw [lrCoeff_disj3 hm hN hΛ0_le hΛ0_row hΛ0_col hΛ0_sz, hcap0, hright0, hbot0, Part.comp_comp hη0S]
    -- Collapse the sum over `ρ` to the UNIQUE term `ρ = κ`!
    have hmem_κ : κ ∈ Part.subParts (Part.rectPart N β.size) :=
      (Part.mem_subParts_iff _ _).mpr (Part.le_rectPart hκN (Part.size_le_of_le hκβ))
    rw [sumListInt_eq_single (Part.nodup_subParts _) κ hmem_κ]
    · rw [funext (schurPoly_mul_alt_empty hη0'N)]
      change lrCoeff N β η0 κ * lrCoeff N (Part.conj β) κ (Part.conj η0) = 1
      have h1 : lrCoeff N β η0 κ = 1 := lrCoeff_rowSort_eq_one (by omega) hκβ
      have h2 : lrCoeff N (Part.conj β) κ (Part.conj η0) = 1 := by
        have hκ_conj : Part.conj κ = κ := Part.conj_inter_self β
        rw [lrCoeff_comm hκN hη0'N, ← hκ_conj]
        rw [lrCoeff_conj (by omega) hβN hη0N hκN hβ'N hη0'N (by rw [hκ_conj]; exact hκN)]
        exact h1
      rw [h1, h2]; rfl
    · intro ρ hρ hne
      have hρN := Part.val_eq_zero_of_mem_subParts_rectPart hρ
      rw [funext (schurPoly_mul_alt_empty hη0'N)]
      change lrCoeff N β η0 ρ * lrCoeff N (Part.conj β) ρ (Part.conj η0) = 0
      by_cases h1 : lrCoeff N β η0 ρ = 0
      · rw [h1, Int.zero_mul]
      · by_cases h2 : lrCoeff N (Part.conj β) ρ (Part.conj η0) = 0
        · rw [h2, Int.mul_zero]
        · exfalso
          have hρβ : Part.le ρ β := lrCoeff_le_right hβN hη0N hρN h1
          have hρβ' : Part.le ρ (Part.conj β) := lrCoeff_le_left hβ'N hρN hη0'N h2
          have hρκ : Part.le ρ κ := fun r => by unfold κ Part.inter; dsimp only; have := hρβ r; have := hρβ' r; omega
          have hρsz : ρ.size = κ.size := by have := lrCoeff_size_eq hβN hη0N hρN h1; omega
          exact hne (Part.eq_of_le_of_size_eq hρκ hρsz)

/-- Add a single box at the end of column 1 of `β` (i.e. at row `(conj β).val 0`, column 0). -/
noncomputable def Part.addCol1 (β : Part) : Part where
  val r := if r = (Part.conj β).val 0 then 1 else β.val r
  anti r := by
    dsimp only
    by_cases h1 : r + 1 = (Part.conj β).val 0
    · rw [if_pos h1, if_neg (by omega)]
      have hlt : r < (Part.conj β).val 0 := by omega
      have hpos : 0 < β.val r := (Part.conj_lt_iff β r 0).mp hlt
      omega
    · by_cases h2 : r = (Part.conj β).val 0
      · rw [if_neg h1, if_pos h2]
        have h0 : β.val (r + 1) = 0 := by
          by_cases hpos : 0 < β.val (r + 1)
          · exfalso; have := (Part.conj_lt_iff β (r + 1) 0).mpr hpos; omega
          · omega
        omega
      · rw [if_neg h1, if_neg h2]; exact β.anti r
  bound := ⟨max β.lenBound ((Part.conj β).val 0 + 1), fun r hr => by
    dsimp only; rw [if_neg (by omega)]; exact β.val_eq_zero_of_lenBound (by omega)⟩

/-- **MAIN THEOREM 2 (Ballantine–Orellana 2013, `arXiv:1310.2930`, Section 3.3 — Type-1 Non-Covering Corollary):**
    For EVERY type-1 partition `β` (i.e. `β_1 ≤ ℓ(β)`), adding a box to the end of column 1 yields
    `μ = (β, 1)` such that at `Λ_0 = (η_0(β)^c + η_0(β)', ∅)` (for any `m ≥ μ_1 + ℓ(μ)` and `N ≥ m^2 + |μ|`):
    `c^{Λ_0}_{μ', μ^c} = 0 < 1 = c^{Λ_0}_{β', β^c}`!
    In particular, `s_{μ'} s_{μ^c} - s_{β'} s_{β^c}` is NEVER Schur-positive. -/
theorem type1_not_covered_by_add_col1 (β : Part) (hβ_ne : 0 < β.val 0) (htype1 : β.val 0 ≤ (Part.conj β).val 0)
    (m N : Nat) (hm : (Part.addCol1 β).val 0 + (Part.conj (Part.addCol1 β)).val 0 ≤ m)
    (hN : m * m + (Part.addCol1 β).size ≤ N) :
    let μ := Part.addCol1 β
    let η0 := Part.rowSort β (Part.inter β (Part.conj β))
    let Λ0 := Part.squareJoinEmpty m η0 (Part.conj η0)
    lrCoeff N Λ0 (Part.conj β) (Part.comp m β) = 1 ∧
    lrCoeff N Λ0 (Part.conj μ) (Part.comp m μ) = 0 := by
  intro μ η0 Λ0
  let L := (Part.conj β).val 0
  have hβ_zero : ∀ r, L ≤ r → β.val r = 0 := fun r hr => by
    by_cases hpos : 0 < β.val r
    · exfalso; have := (Part.conj_lt_iff β r 0).mpr hpos; omega
    · omega
  have hμ_ge : Part.le β μ := fun r => by
    unfold μ Part.addCol1; dsimp only
    by_cases h : r = L
    · rw [if_pos h, hβ_zero r (by omega)]; exact Nat.zero_le 1
    · rw [if_neg h]; exact Nat.le_refl _
  have hμ_conj0 : (Part.conj μ).val 0 = L + 1 := by
    have hlt : L < (Part.conj μ).val 0 := (Part.conj_lt_iff μ L 0).mpr (by unfold μ Part.addCol1; dsimp only; rw [if_pos rfl]; omega)
    have hle : (Part.conj μ).val 0 ≤ L + 1 := by
      by_cases h : (Part.conj μ).val 0 ≤ L + 1
      · exact h
      · exfalso; have h1 : 0 < μ.val (L + 1) := (Part.conj_lt_iff μ (L + 1) 0).mp (by omega)
        unfold μ Part.addCol1 at h1; dsimp only at h1; rw [if_neg (by omega), hβ_zero (L + 1) (by omega)] at h1; omega
    omega
  have hm_β : β.val 0 + (Part.conj β).val 0 ≤ m := by
    have h1 : β.val 0 ≤ μ.val 0 := hμ_ge 0
    unfold μ at h1 hμ_conj0; unfold L at hμ_conj0; omega
  have hN_β : m * m + β.size ≤ N := by
    have h1 := Part.size_le_of_le hμ_ge; unfold μ at h1; omega
  have h1 := (ballantine_orellana_lex_minimality β m N hm_β hN_β).2
  refine ⟨h1, ?_⟩
  have hinter_eq : Part.inter μ (Part.conj μ) = Part.inter β (Part.conj β) := by
    apply Part.ext; intro r
    unfold Part.inter; dsimp only
    by_cases hr : r = L
    · subst hr
      have hβL : β.val L = 0 := hβ_zero L (Nat.le_refl L)
      have hμ'L : (Part.conj μ).val L = 0 := by
        by_cases hpos : 0 < (Part.conj μ).val L
        · exfalso
          have h0 : L < μ.val 0 := (Part.conj_lt_iff μ 0 L).mp hpos
          unfold μ Part.addCol1 at h0; dsimp only at h0
          by_cases hL0 : 0 = L
          · unfold L at hL0; omega
          · have hL0' : 0 ≠ (Part.conj β).val 0 := hL0
            rw [if_neg hL0'] at h0; unfold L at h0; omega
        · omega
      rw [hβL, hμ'L]; simp
    · have hμr : μ.val r = β.val r := by unfold μ Part.addCol1; dsimp only; rw [if_neg hr]
      have hμ'r : (Part.conj μ).val r = (Part.conj β).val r + (if r = 0 then 1 else 0) := by
        by_cases hr0 : r = 0
        · subst hr0; rw [if_pos rfl, hμ_conj0]
        · rw [if_neg hr0, Nat.add_zero]
          have hlt_iff : ∀ k, k < (Part.conj μ).val r ↔ k < (Part.conj β).val r := fun k => by
            rw [Part.conj_lt_iff, Part.conj_lt_iff]
            unfold μ Part.addCol1; dsimp only
            by_cases hk : k = L
            · rw [if_pos hk, hβ_zero k (by omega)]; constructor <;> omega
            · rw [if_neg hk]
          by_cases hle1 : (Part.conj μ).val r ≤ (Part.conj β).val r
          · by_cases hle2 : (Part.conj β).val r ≤ (Part.conj μ).val r
            · omega
            · exfalso; have := (hlt_iff ((Part.conj μ).val r)).mpr (by omega); omega
          · exfalso; have := (hlt_iff ((Part.conj β).val r)).mp (by omega); omega
      rw [hμr, hμ'r]
      by_cases hr0 : r = 0
      · subst hr0; rw [if_pos rfl]; omega
      · rw [if_neg hr0, Nat.add_zero]
  -- Show `η0 <_{lex} rowSort μ (μ ∩ μ')`!
  -- Since `μ / κ` has the exact same row differences as `β / κ` EXCEPT at row `L`, where `β_L - κ_L = 0` and `μ_L - κ_L = 1`:
  -- `(conj (rowSort μ κ))_0 = (conj η0)_0 + 1`, and `(conj (rowSort μ κ))_c = (conj η0)_c` for `c ≥ 1`!
  let κ := Part.inter β (Part.conj β)
  let η1 := Part.rowSort μ (Part.inter μ (Part.conj μ))
  have hconj_η1 : ∀ c, (Part.conj η1).val c = (Part.conj η0).val c + (if c = 0 then 1 else 0) := by
    intro c
    unfold η1 η0; rw [hinter_eq, Part.conj_rowSort, Part.conj_rowSort]
    unfold Part.rowSortConj countRange; dsimp only
    let B := max μ.lenBound (max β.lenBound (L + 1))
    have hsum_eq : ∀ (p : Part) (n : Nat), p.lenBound ≤ n →
        sumRange (fun i => if decide (c < p.val i - κ.val i) then 1 else 0) n =
        sumRange (fun i => if decide (c < p.val i - κ.val i) then 1 else 0) p.lenBound := by
      intro p n hn; induction n with
      | zero => rw [show p.lenBound = 0 by omega]
      | succ s ihs =>
        by_cases h1 : p.lenBound ≤ s
        · rw [sumRange_succ, ihs h1, p.val_eq_zero_of_lenBound h1]
          have h0 : 0 - κ.val s = 0 := Nat.zero_sub _
          rw [h0, decide_eq_false (by omega)]; rfl
        · rw [show p.lenBound = s + 1 by omega]
    rw [← hsum_eq μ B (by omega), ← hsum_eq β B (by omega)]
    have hκL : κ.val L = 0 := by
      have h1 : κ.val L ≤ β.val L := Part.inter_le_left β (Part.conj β) L
      rw [hβ_zero L (Nat.le_refl L)] at h1; omega
    have hdiff : ∀ n, (L < n → sumRange (fun i => if decide (c < μ.val i - κ.val i) then 1 else 0) n =
          sumRange (fun i => if decide (c < β.val i - κ.val i) then 1 else 0) n + (if c = 0 then 1 else 0)) ∧
        (n ≤ L → sumRange (fun i => if decide (c < μ.val i - κ.val i) then 1 else 0) n =
          sumRange (fun i => if decide (c < β.val i - κ.val i) then 1 else 0) n) := by
      intro n; induction n with
      | zero => simp [sumRange]
      | succ s ihs =>
        rw [sumRange_succ, sumRange_succ]
        constructor
        · intro hs
          by_cases h1 : L < s
          · have hμs : μ.val s = β.val s := by unfold μ Part.addCol1; dsimp only; rw [if_neg (by omega)]
            rw [hμs, (ihs).1 h1]; omega
          · have hsL : s = L := by omega
            subst hsL
            rw [(ihs).2 (Nat.le_refl L), hκL, hβ_zero L (Nat.le_refl L)]
            have hμs : μ.val L = 1 := by unfold μ Part.addCol1; dsimp only; rw [if_pos rfl]
            rw [hμs]
            by_cases hc0 : c = 0
            · subst hc0; simp
            · rw [if_neg hc0, decide_eq_false (by omega), decide_eq_false (by omega)]; simp
        · intro hs
          have hμs : μ.val s = β.val s := by unfold μ Part.addCol1; dsimp only; rw [if_neg (by omega)]
          rw [hμs, (ihs).2 (by omega)]
    exact (hdiff B).1 (by omega)
  -- Therefore `η1` agrees with `η0` on rows `< (conj η0)_0` and has `η1.val ((conj η0)_0) = 1 > 0 = η0.val ((conj η0)_0)`!
  have hlex : Part.lexLt η0 η1 := by
    let k := (Part.conj η0).val 0
    refine ⟨k, fun i hi => ?_, ?_⟩
    · have hlt_iff : ∀ c, c < η0.val i ↔ c < η1.val i := fun c => by
        rw [← Part.conj_lt_iff η0 i c, ← Part.conj_lt_iff η1 i c, hconj_η1 c]
        by_cases hc0 : c = 0
        · subst hc0; rw [if_pos rfl]; constructor <;> omega
        · rw [if_neg hc0, Nat.add_zero]
      by_cases h1 : η0.val i ≤ η1.val i
      · by_cases h2 : η1.val i ≤ η0.val i
        · omega
        · exfalso; have := (hlt_iff (η0.val i)).mpr (by omega); omega
      · exfalso; have := (hlt_iff (η1.val i)).mp (by omega); omega
    · have hη0k : η0.val k = 0 := by
        by_cases hpos : 0 < η0.val k
        · exfalso; have := (Part.conj_lt_iff η0 k 0).mpr hpos; omega
        · omega
      have hη1k : 0 < η1.val k := (Part.conj_lt_iff η1 k 0).mp (by rw [hconj_η1 0, if_pos rfl]; omega)
      omega
  -- Check `Part.InSquare m η0` and apply Part 1 of `ballantine_orellana_lex_minimality μ m N`!
  have hη0S : Part.InSquare m η0 := by
    have hη0_w : η0.val 0 ≤ β.val 0 := by
      by_cases hle : η0.val 0 ≤ β.val 0
      · exact hle
      · exfalso
        have hpos : 0 < (Part.conj η0).val (β.val 0) := (Part.conj_lt_iff η0 0 (β.val 0)).mpr (by omega)
        unfold η0 at hpos; rw [Part.conj_rowSort] at hpos; unfold Part.rowSortConj countRange at hpos; dsimp only at hpos
        have hz : ∀ n, sumRange (fun i => if decide (β.val 0 < β.val i - κ.val i) then 1 else 0) n = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ s ihs => rw [sumRange_succ, ihs]; have := β.anti_le (Nat.zero_le s); rw [decide_eq_false (by omega)]; rfl
        rw [hz β.lenBound] at hpos; omega
    have hη0_len : (Part.conj η0).val 0 ≤ (Part.conj β).val 0 := by
      unfold η0; rw [Part.conj_rowSort]; unfold Part.rowSortConj countRange; dsimp only
      apply sumRange_le; intro i _
      by_cases h1 : 0 < β.val i - κ.val i
      · rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true (by omega))]; exact Nat.le_refl 1
      · rw [if_neg (by rw [decide_eq_false h1]; decide)]; exact Nat.zero_le _
    refine ⟨by omega, fun r hr => ?_⟩
    by_cases hpos : 0 < η0.val r
    · exfalso; have := (Part.conj_lt_iff η0 r 0).mpr hpos; omega
    · omega
  exact (ballantine_orellana_lex_minimality μ m N hm hN).1 η0 (Part.conj η0) Part.empty Λ0 hη0S hlex
    (fun r hr => by unfold Λ0 Part.squareJoinEmpty; dsimp only; rw [if_pos hr])
    (fun r => by unfold Λ0 Part.squareJoinEmpty Part.empty; dsimp only; rw [if_neg (by omega)])

end Proof1310_2930

#print axioms Proof1310_2930.ballantine_orellana_lex_minimality
#print axioms Proof1310_2930.type1_not_covered_by_add_col1
