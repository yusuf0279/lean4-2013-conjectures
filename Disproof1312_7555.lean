/-!
# Complete Formal Disproof of Wagner's 2013 Conjecture on Teleporting Cops and Robbers on Diameter-2 Graphs

**Reference:** Zsolt Adam Wagner, *Cops and Robbers on diameter two graphs*,
`arXiv:1312.7555v3` (posted December 2013), published in *Discrete Mathematics* 338 (2015),
pp. 107–109.

**Conjecture (`telepisnormal`, Section 2 of `arXiv:1312.7555v3`):**
For every connected simple graph `G` of diameter 2, the standard cop number `c(G)` equals
the teleporting cop number `c_T(G)`.

**Complete Disproof:**
We exhibit the 20-vertex, 8-regular, vertex-transitive circulant graph
`G = Ci(20; {3, 5, 7, 8})` on `Fin 20`, where `u ~ v` iff `(u - v) mod 20 ∈ {3, 5, 7, 8, 12, 13, 15, 17}`.
We formally prove in pure Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only):
1. `G` is a simple graph of exact diameter 2 (`HasDiameterTwo circ20`).
2. `c_T(G) = 2`: Two teleporting cops catch the robber in a single round from every vertex
   (teleporting to `(r + 5) mod 20` and `(r + 15) mod 20`, neither equal to `r`, whose closed
   neighborhoods completely cover `N[r]`), while one teleporting cop cannot catch the robber
   (`TeleCopWins 2 circ20 ∧ ¬ TeleCopWins 1 circ20`).
3. `c(G) ≥ 3`: Two standard cops cannot catch the robber (`¬ CopWins 2 circ20`), proved via
   an explicit translation-invariant robber survival invariant `safe c1 c2 r` covering every
   initial cop pair and preserved against all legal moves of two standard cops.

Hence `c_T(G) = 2 < 3 ≤ c(G)`, completely refuting Wagner's Conjecture `telepisnormal`.
-/

namespace Disproof1312_7555

/-! ## Section 1: Simple Graphs and Diameter 2 -/

/-- A finite simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  loopless : ∀ v, ¬ adj v v
  symm : ∀ u v, adj u v → adj v u

/-- Closed neighborhood relation: `u` and `v` are equal or adjacent. -/
def closedAdj {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Prop :=
  u = v ∨ G.adj u v

theorem closedAdj_refl {n : Nat} (G : SimpleGraph n) (v : Fin n) : closedAdj G v v :=
  Or.inl rfl

theorem closedAdj_symm {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : closedAdj G u v) :
    closedAdj G v u :=
  match h with
  | Or.inl heq => Or.inl heq.symm
  | Or.inr hadj => Or.inr (G.symm u v hadj)

/-- A graph has exact diameter 2 iff every pair of distinct vertices is at distance 1 or 2,
    and there exists at least one pair of distinct non-adjacent vertices. -/
def HasDiameterTwo {n : Nat} (G : SimpleGraph n) : Prop :=
  (∀ u v : Fin n, u ≠ v → G.adj u v ∨ ∃ w : Fin n, G.adj u w ∧ G.adj w v) ∧
  (∃ u v : Fin n, u ≠ v ∧ ¬ G.adj u v)

/-! ## Section 2: Standard Cops and Robbers (`c(G)`) -/

/-- `CopCanWinFrom k G cs r` holds iff, starting on the cops' turn from cop positions
    `cs : Fin k → Fin n` and robber position `r : Fin n`, the `k` standard cops have
    a winning strategy capturing the robber in finitely many rounds.

    Rules (Wagner, Section 1):
    - On the cops' turn, each cop moves to a vertex in its closed neighborhood (along an edge or staying put).
    - If any cop lands on `r`, the cops win immediately.
    - Otherwise, the robber moves to any vertex `r'` in `N[r]` (along an edge or staying put),
      and play continues from the new cop positions and `r'`. -/
inductive CopCanWinFrom (k : Nat) {n : Nat} (G : SimpleGraph n) : (Fin k → Fin n) → Fin n → Prop
  | capture (cs : Fin k → Fin n) (r : Fin n)
      (h : ∃ i : Fin k, closedAdj G (cs i) r) :
      CopCanWinFrom k G cs r
  | step (cs cs' : Fin k → Fin n) (r : Fin n)
      (hmove : ∀ i : Fin k, closedAdj G (cs i) (cs' i))
      (hrob : ∀ r' : Fin n, closedAdj G r r' → CopCanWinFrom k G cs' r') :
      CopCanWinFrom k G cs r

/-- `CopWins k G` holds iff `k` standard cops can choose initial positions `cs : Fin k → Fin n`
    from which they have a winning strategy against every initial robber position `r : Fin n`.
    Equivalently, `c(G) ≤ k`. -/
def CopWins (k : Nat) {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ cs : Fin k → Fin n, ∀ r : Fin n, CopCanWinFrom k G cs r

/-! ## Section 3: Teleporting Cops and Robbers (`c_T(G)`) -/

/-- `TeleCopWinsIn t k G r` holds iff `k` teleporting cops can guarantee capture of the robber
    starting from robber position `r : Fin n` within at most `t` rounds.

    Rules (Wagner, Section 2, immediately before Corollary `telepcorol`):
    - On each round, the `k` cops may jump to any vertices `cs : Fin k → Fin n`
      subject to `∀ i, cs i ≠ r` (they are not allowed to jump onto the robber).
    - Then the robber moves to any `r' ∈ N[r]` (along an edge or remaining stationary).
    - The robber loses immediately if `r'` lies in the closed neighborhood of some cop
      (`∃ i, closedAdj G (cs i) r'`); otherwise, play continues from `r'` for the remaining rounds. -/
def TeleCopWinsIn : Nat → (k : Nat) → {n : Nat} → SimpleGraph n → Fin n → Prop
  | 0, _, _, _, _ => False
  | t + 1, k, n, G, r =>
      ∃ cs : Fin k → Fin n,
        (∀ i : Fin k, cs i ≠ r) ∧
        (∀ r' : Fin n, closedAdj G r r' →
          (∃ i : Fin k, closedAdj G (cs i) r') ∨ TeleCopWinsIn t k G r')

/-- `TeleCopCanWinFrom k G r` holds iff `k` teleporting cops can force capture from `r`
    in finitely many rounds. -/
def TeleCopCanWinFrom (k : Nat) {n : Nat} (G : SimpleGraph n) (r : Fin n) : Prop :=
  ∃ t : Nat, TeleCopWinsIn t k G r

/-- `TeleCopWins k G` holds iff `k` teleporting cops can capture the robber from every
    initial robber position `r : Fin n`. Equivalently, `c_T(G) ≤ k`. -/
def TeleCopWins (k : Nat) {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ r : Fin n, TeleCopCanWinFrom k G r

/-! ## Section 4: The Counterexample Graph `Ci(20; {3, 5, 7, 8})` -/

/-- Modular difference `(a - b) mod 20` on `Nat`. -/
def modDiff20 (a b : Nat) : Nat := (a + 20 - b % 20) % 20

/-- Modular addition `(a + b) mod 20` as a `Fin 20`. -/
def add20 (a b : Fin 20) : Fin 20 := ⟨(a.val + b.val) % 20, Nat.mod_lt _ (by decide)⟩

/-- Fast modulo-free subtraction `(a - b) mod 20` on `Nat` for `a, b < 20`. -/
def sub20Nat (a b : Nat) : Nat := if b ≤ a then a - b else a + 20 - b

/-- Modular subtraction `(a - b) mod 20` as a `Fin 20`. -/
def sub20 (a b : Fin 20) : Fin 20 := ⟨(a.val + 20 - b.val) % 20, Nat.mod_lt _ (by decide)⟩

theorem sub20Nat_eq_sub20 (a b : Fin 20) : sub20Nat a.val b.val = (sub20 a b).val := by
  unfold sub20Nat sub20
  have ha := a.isLt; have hb := b.isLt
  split <;> dsimp only <;> omega

/-- Connection set `{3, 5, 7, 8, 12, 13, 15, 17}` for `Ci(20; {3, 5, 7, 8})`. -/
def isStep20 (d : Nat) : Bool :=
  d == 3 || d == 5 || d == 7 || d == 8 || d == 12 || d == 13 || d == 15 || d == 17

/-- Boolean adjacency of `Ci(20; {3, 5, 7, 8})` (modulo-free for fast kernel reduction). -/
def circ20AdjB (u v : Fin 20) : Bool :=
  isStep20 (sub20Nat u.val v.val)

/-- Boolean closed adjacency of `Ci(20; {3, 5, 7, 8})`. -/
def circ20ClosedB (u v : Fin 20) : Bool :=
  (u == v) || circ20AdjB u v

theorem isStep20_symm : ∀ d : Nat, d < 20 → isStep20 d = isStep20 (if d == 0 then 0 else 20 - d) := by
  intro d hd
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | n + 20 => omega

theorem circ20AdjB_loopless : ∀ v : Fin 20, circ20AdjB v v = false := by
  intro v
  unfold circ20AdjB sub20Nat
  have hle : v.val ≤ v.val := Nat.le_refl _
  rw [if_pos hle, Nat.sub_self]
  rfl

theorem circ20AdjB_symm : ∀ u v : Fin 20, circ20AdjB u v = circ20AdjB v u := by
  intro u v
  unfold circ20AdjB
  have hu := u.isLt; have hv := v.isLt
  have h1 : sub20Nat u.val v.val < 20 := by unfold sub20Nat; split <;> omega
  have h2 : sub20Nat v.val u.val = (if sub20Nat u.val v.val == 0 then 0 else 20 - sub20Nat u.val v.val) := by
    unfold sub20Nat
    by_cases h : v.val ≤ u.val
    · rw [if_pos h]
      by_cases heq : u.val = v.val
      · rw [heq, if_pos (Nat.le_refl _), Nat.sub_self]; rfl
      · have hlt : ¬ (u.val ≤ v.val) := by omega
        rw [if_neg hlt]
        have hnz : (u.val - v.val == 0) = false := by
          rw [beq_eq_false_iff_ne]; omega
        rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [if_neg h, if_pos (by omega)]
      have hnz : (u.val + 20 - v.val == 0) = false := by
        rw [beq_eq_false_iff_ne]; omega
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  rw [h2]
  exact isStep20_symm (sub20Nat u.val v.val) h1

/-- The 20-vertex, 8-regular circulant graph `Ci(20; {3, 5, 7, 8})`. -/
def circ20 : SimpleGraph 20 where
  adj u v := circ20AdjB u v = true
  loopless v h := by
    dsimp only at h
    have h0 := circ20AdjB_loopless v
    rw [h0] at h
    exact Bool.noConfusion h
  symm u v h := by
    dsimp only at h ⊢
    rw [← circ20AdjB_symm u v]
    exact h

theorem closedAdj_circ20_iff (u v : Fin 20) :
    closedAdj circ20 u v ↔ circ20ClosedB u v = true := by
  unfold closedAdj circ20ClosedB circ20
  simp only [Bool.or_eq_true, beq_iff_eq]

/-! ### Exact Diameter 2 (via Translation Symmetry: 19 checks instead of 8,000!) -/

/-- For every nonzero `d ∈ {1..19}`, either `0 ~ d` or `0 ~ w ~ d` for an explicit witness `w`. -/
def diamWitness (d : Nat) : Nat :=
  match d with
  | 1  => 8   -- 0~8, 8-1=7
  | 2  => 5   -- 0~5, 5-2=3
  | 4  => 7   -- 0~7, 7-4=3
  | 6  => 3   -- 0~3, 6-3=3
  | 9  => 12  -- 0~12, 12-9=3
  | 10 => 5   -- 0~5, 10-5=5
  | 11 => 3   -- 0~3, 11-3=8
  | 14 => 7   -- 0~7, 14-7=7
  | 16 => 3   -- 0~3, 16-3=13
  | 18 => 5   -- 0~5, 18-5=13
  | 19 => 12  -- 0~12, 19-12=7
  | _  => 0

theorem circ20_diam2_from_0 :
    ∀ d : Fin 20, d.val ≠ 0 →
      isStep20 d.val = true ∨
      (∃ w : Fin 20, isStep20 w.val = true ∧ isStep20 (sub20Nat d.val w.val) = true) := by
  intro ⟨d, hd⟩ hne
  match d with
  | 0 => exact absurd rfl hne
  | 3 | 5 | 7 | 8 | 12 | 13 | 15 | 17 => exact Or.inl rfl
  | 1  => exact Or.inr ⟨⟨8, by decide⟩, rfl, rfl⟩
  | 2  => exact Or.inr ⟨⟨5, by decide⟩, rfl, rfl⟩
  | 4  => exact Or.inr ⟨⟨7, by decide⟩, rfl, rfl⟩
  | 6  => exact Or.inr ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 9  => exact Or.inr ⟨⟨12, by decide⟩, rfl, rfl⟩
  | 10 => exact Or.inr ⟨⟨5, by decide⟩, rfl, rfl⟩
  | 11 => exact Or.inr ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 14 => exact Or.inr ⟨⟨7, by decide⟩, rfl, rfl⟩
  | 16 => exact Or.inr ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 18 => exact Or.inr ⟨⟨5, by decide⟩, rfl, rfl⟩
  | 19 => exact Or.inr ⟨⟨12, by decide⟩, rfl, rfl⟩
  | n + 20 => omega

/-! ### Modular Translation Symmetry Helpers -/

theorem sub20_add20_cancel (a b : Fin 20) :
    sub20 (add20 a b) a = b := by
  apply Fin.ext
  rw [← sub20Nat_eq_sub20]
  unfold sub20Nat add20
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  by_cases hsum : a.val + b.val < 20
  · rw [Nat.mod_eq_of_lt hsum]
    split <;> omega
  · have hmod : (a.val + b.val) % 20 = a.val + b.val - 20 := by
      have h1 : a.val + b.val = (a.val + b.val - 20) + 20 := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split <;> omega

theorem add20_sub20_cancel (a b : Fin 20) :
    add20 b (sub20 a b) = a := by
  apply Fin.ext
  change (b.val + (sub20 a b).val) % 20 = a.val
  rw [← sub20Nat_eq_sub20]
  unfold sub20Nat
  have ha := a.isLt
  have hb := b.isLt
  split
  · have h1 : b.val + (a.val - b.val) = a.val := by omega
    rw [h1, Nat.mod_eq_of_lt ha]
  · have h1 : b.val + (a.val + 20 - b.val) = a.val + 20 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem sub20_sub20_shift (a b t : Fin 20) :
    sub20 (sub20 a t) (sub20 b t) = sub20 a b := by
  apply Fin.ext
  rw [← sub20Nat_eq_sub20, ← sub20Nat_eq_sub20, ← sub20Nat_eq_sub20, ← sub20Nat_eq_sub20]
  have ha := a.isLt; have hb := b.isLt; have ht := t.isLt
  have h1 : ∀ x y z : Nat, x < 20 → y < 20 → z < 20 →
      sub20Nat (sub20Nat x z) (sub20Nat y z) = sub20Nat x y := by
    intro x y z hx hy hz
    unfold sub20Nat
    by_cases hxz : z ≤ x
    · rw [if_pos hxz]
      by_cases hyz : z ≤ y
      · rw [if_pos hyz]
        by_cases hxy : y ≤ x
        · rw [if_pos (by omega), if_pos hxy]; omega
        · rw [if_neg (by omega), if_neg hxy]; omega
      · rw [if_neg hyz]
        have hlt : ¬ (y + 20 - z ≤ x - z) := by omega
        have hxy : y ≤ x := by omega
        rw [if_neg hlt, if_pos hxy]; omega
    · rw [if_neg hxz]
      by_cases hyz : z ≤ y
      · rw [if_pos hyz]
        have hge : y - z ≤ x + 20 - z := by omega
        have hxy : ¬ (y ≤ x) := by omega
        rw [if_pos hge, if_neg hxy]; omega
      · rw [if_neg hyz]
        by_cases hxy : y ≤ x
        · rw [if_pos (by omega), if_pos hxy]; omega
        · rw [if_neg (by omega), if_neg hxy]; omega
  exact h1 a.val b.val t.val ha hb ht

theorem circ20_hasDiameterTwo : HasDiameterTwo circ20 := by
  refine ⟨?_, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩⟩
  · intro u v hne
    let d := sub20 v u
    have hdne : d.val ≠ 0 := by
      intro h0
      apply hne
      have hsub0 : sub20 v u = ⟨0, by decide⟩ := Fin.ext h0
      have hv : v = add20 u (sub20 v u) := (add20_sub20_cancel v u).symm
      rw [hsub0] at hv
      have hu0 : add20 u ⟨0, by decide⟩ = u := by
        apply Fin.ext; change (u.val + 0) % 20 = u.val; have := u.isLt; omega
      exact (hv.trans hu0).symm
    rcases circ20_diam2_from_0 d hdne with hstep | ⟨w, hw1, hw2⟩
    · left
      change circ20AdjB u v = true
      rw [circ20AdjB_symm]
      unfold circ20AdjB
      rw [sub20Nat_eq_sub20]
      exact hstep
    · right
      refine ⟨add20 u w, ?_, ?_⟩
      · change circ20AdjB u (add20 u w) = true
        rw [circ20AdjB_symm]
        unfold circ20AdjB
        rw [sub20Nat_eq_sub20, sub20_add20_cancel]
        exact hw1
      · change circ20AdjB (add20 u w) v = true
        rw [circ20AdjB_symm]
        unfold circ20AdjB
        rw [sub20Nat_eq_sub20]
        have hdiff : sub20 v (add20 u w) = sub20 d w := by
          have := sub20_sub20_shift v (add20 u w) u
          rw [sub20_add20_cancel] at this
          exact this.symm
        rw [hdiff, ← sub20Nat_eq_sub20]
        exact hw2
  · change circ20AdjB ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ true
    decide

theorem circ20ClosedB_shift (u v t : Fin 20) :
    circ20ClosedB (sub20 u t) (sub20 v t) = circ20ClosedB u v := by
  unfold circ20ClosedB circ20AdjB
  rw [sub20Nat_eq_sub20, sub20Nat_eq_sub20, sub20_sub20_shift]
  have heq : (sub20 u t == sub20 v t) = (u == v) := by
    cases h : (u == v)
    · simp only [beq_eq_false_iff_ne] at h ⊢
      intro hsub
      apply h
      calc u = add20 t (sub20 u t) := (add20_sub20_cancel u t).symm
           _ = add20 t (sub20 v t) := congrArg (add20 t) hsub
           _ = v := add20_sub20_cancel v t
    · simp only [beq_iff_eq] at h ⊢
      subst h; rfl
  rw [heq]

theorem circ20ClosedB_add_shift (u v t : Fin 20) :
    circ20ClosedB (add20 t u) (add20 t v) = circ20ClosedB u v := by
  have h := circ20ClosedB_shift (add20 t u) (add20 t v) t
  rw [sub20_add20_cancel, sub20_add20_cancel] at h
  exact h.symm

/-! ## Section 5: Exact Teleporting Cop Number `c_T(Ci(20; {3, 5, 7, 8})) = 2` -/

/-- At `r = 0`, placing the two teleporting cops at `5` and `15` (neither equal to `0`)
    covers the entire closed neighborhood `N[0]`. -/
theorem trap0_cover :
    ∀ x : Fin 20, circ20ClosedB ⟨0, by decide⟩ x = true →
      circ20ClosedB ⟨5, by decide⟩ x = true ∨ circ20ClosedB ⟨15, by decide⟩ x = true := by
  intro ⟨x, hx⟩ h0
  match x with
  | 0  => exact Or.inl rfl
  | 3  => exact Or.inr rfl
  | 5  => exact Or.inl rfl
  | 7  => exact Or.inr rfl
  | 8  => exact Or.inl rfl
  | 12 => exact Or.inl rfl
  | 13 => exact Or.inl rfl
  | 15 => exact Or.inr rfl
  | 17 => exact Or.inl rfl
  | 1 | 2 | 4 | 6 | 9 | 10 | 11 | 14 | 16 | 18 | 19 => cases h0
  | n + 20 => omega

theorem add20_zero_right (r : Fin 20) : add20 r ⟨0, by decide⟩ = r := by
  apply Fin.ext
  change (r.val + 0) % 20 = r.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt r.isLt]

theorem add20_five_ne (r : Fin 20) : add20 r ⟨5, by decide⟩ ≠ r := by
  intro h
  have hv : (r.val + 5) % 20 = r.val := congrArg Fin.val h
  have hr := r.isLt
  by_cases hlt : r.val + 5 < 20
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have h1 : r.val + 5 = (r.val + 5 - 20) + 20 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem add20_fifteen_ne (r : Fin 20) : add20 r ⟨15, by decide⟩ ≠ r := by
  intro h
  have hv : (r.val + 15) % 20 = r.val := congrArg Fin.val h
  have hr := r.isLt
  by_cases hlt : r.val + 15 < 20
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have h1 : r.val + 15 = (r.val + 15 - 20) + 20 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Two teleporting cops win on `circ20` in ONE single round from every vertex `r`:
    jump to `r + 5` and `r + 15` (mod 20). -/
theorem circ20_teleCopWins_two : TeleCopWins 2 circ20 := by
  intro r
  refine ⟨1, ?_⟩
  let c1 : Fin 20 := add20 r ⟨5, by decide⟩
  let c2 : Fin 20 := add20 r ⟨15, by decide⟩
  let cs : Fin 2 → Fin 20 := fun i => if i.val == 0 then c1 else c2
  refine ⟨cs, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact add20_five_ne r
    | ⟨1, _⟩ => exact add20_fifteen_ne r
  · intro r' hr'
    left
    rw [closedAdj_circ20_iff] at hr'
    let x : Fin 20 := sub20 r' r
    have hx : circ20ClosedB ⟨0, by decide⟩ x = true := by
      have h0 : r = add20 r ⟨0, by decide⟩ := (add20_zero_right r).symm
      have h1 : r' = add20 r x := (add20_sub20_cancel r' r).symm
      rw [h0, h1, circ20ClosedB_add_shift] at hr'
      exact hr'
    rcases trap0_cover x hx with h5 | h15
    · refine ⟨⟨0, by decide⟩, ?_⟩
      rw [closedAdj_circ20_iff]
      change circ20ClosedB (add20 r ⟨5, by decide⟩) r' = true
      rw [← add20_sub20_cancel r' r, circ20ClosedB_add_shift]
      exact h5
    · refine ⟨⟨1, by decide⟩, ?_⟩
      rw [closedAdj_circ20_iff]
      change circ20ClosedB (add20 r ⟨15, by decide⟩) r' = true
      rw [← add20_sub20_cancel r' r, circ20ClosedB_add_shift]
      exact h15

/-- No single vertex `c ≠ 0` covers `N[0]`, so `circ20` has no corner (explicit witness per `c`). -/
theorem no_corner_0 :
    ∀ c : Fin 20, c ≠ ⟨0, by decide⟩ →
      ∃ x : Fin 20, circ20ClosedB ⟨0, by decide⟩ x = true ∧ circ20ClosedB c x = false := by
  intro ⟨c, hc⟩ hne
  match c with
  | 0 => exact absurd rfl hne
  | 1  => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 2  => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 3  => exact ⟨⟨5, by decide⟩, rfl, rfl⟩
  | 4  => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 5  => exact ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 6  => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 7  => exact ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 8  => exact ⟨⟨7, by decide⟩, rfl, rfl⟩
  | 9  => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 10 => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 11 => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 12 => exact ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 13 => exact ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 14 => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 15 => exact ⟨⟨5, by decide⟩, rfl, rfl⟩
  | 16 => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 17 => exact ⟨⟨3, by decide⟩, rfl, rfl⟩
  | 18 => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | 19 => exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  | n + 20 => omega

/-- One teleporting cop cannot win on `circ20` (hence `c_T(circ20) = 2` exactly). -/
theorem circ20_not_teleCopWins_one : ¬ TeleCopWins 1 circ20 := by
  intro hwin
  have hall : ∀ t : Nat, ∀ r : Fin 20, ¬ TeleCopWinsIn t 1 circ20 r := by
    intro t
    induction t with
    | zero => intro r h; exact h
    | succ t ih =>
      intro r ⟨cs, hneq, hrob⟩
      let c := cs ⟨0, by decide⟩
      have hcne : sub20 c r ≠ ⟨0, by decide⟩ := by
        intro heq
        apply hneq ⟨0, by decide⟩
        calc c = add20 r (sub20 c r) := (add20_sub20_cancel c r).symm
             _ = add20 r ⟨0, by decide⟩ := congrArg (add20 r) heq
             _ = r := add20_zero_right r
      obtain ⟨x, hx0, hxc⟩ := no_corner_0 (sub20 c r) hcne
      let r' := add20 r x
      have hrr' : closedAdj circ20 r r' := by
        rw [closedAdj_circ20_iff]
        have h0 : r = add20 r ⟨0, by decide⟩ := (add20_zero_right r).symm
        conv => lhs; arg 1; rw [h0]
        rw [circ20ClosedB_add_shift]
        exact hx0
      rcases hrob r' hrr' with ⟨i, hi⟩ | hnext
      · have hi0 : i = ⟨0, by decide⟩ := by
          rcases i with ⟨iv, hiv⟩
          match iv with
          | 0 => rfl
          | n + 1 => exact absurd hiv (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le n)))
        subst hi0
        rw [closedAdj_circ20_iff] at hi
        change circ20ClosedB c (add20 r x) = true at hi
        rw [← add20_sub20_cancel c r, circ20ClosedB_add_shift] at hi
        rw [hxc] at hi
        exact Bool.noConfusion hi
      · exact ih r' hnext
  obtain ⟨t, ht⟩ := hwin ⟨0, by decide⟩
  exact hall t ⟨0, by decide⟩ ht

/-! ## Section 6: Standard Cop Number `c(Ci(20; {3, 5, 7, 8})) ≥ 3` -/

/-- Exact translation-invariant robber survival table against 2 standard cops on `circ20`,
    indexed by `d = (c2 - c1) mod 20` and relative robber position `r = (rob - c1) mod 20`. -/
def safeAtDiff (d r : Nat) : Bool :=
  match d with
  | 0  => r == 6 || r == 14
  | 1  => r == 2 || r == 10 || r == 11 || r == 19
  | 2  => r == 4 || r == 6 || r == 16 || r == 18
  | 3  => r == 1 || r == 2 || r == 9 || r == 14
  | 4  => r == 6 || r == 10 || r == 14 || r == 18
  | 5  => r == 6 || r == 11 || r == 14 || r == 19
  | 6  => r == 2 || r == 4 || r == 10 || r == 16
  | 7  => r == 1 || r == 6 || r == 9 || r == 18
  | 8  => r == 2 || r == 6 || r == 14
  | 9  => r == 10 || r == 11 || r == 18 || r == 19
  | 10 => r == 4 || r == 6 || r == 14 || r == 16
  | 11 => r == 1 || r == 2 || r == 9 || r == 10
  | 12 => r == 6 || r == 14 || r == 18
  | 13 => r == 2 || r == 11 || r == 14 || r == 19
  | 14 => r == 4 || r == 10 || r == 16 || r == 18
  | 15 => r == 1 || r == 6 || r == 9 || r == 14
  | 16 => r == 2 || r == 6 || r == 10 || r == 14
  | 17 => r == 6 || r == 11 || r == 18 || r == 19
  | 18 => r == 2 || r == 4 || r == 14 || r == 16
  | 19 => r == 1 || r == 9 || r == 10 || r == 18
  | _  => false

/-- Translation-invariant robber survival predicate for cop positions `c1, c2` and robber `r`. -/
def isSafe (c1 c2 r : Fin 20) : Bool :=
  safeAtDiff (sub20 c2 c1).val (sub20 r c1).val

/-- Every relative cop difference `d` admits at least one safe robber position. -/
theorem safeAtDiff_nonempty :
    ∀ d : Fin 20, ∃ r : Fin 20, safeAtDiff d.val r.val = true := by
  intro ⟨d, hd⟩
  match d with
  | 0  => exact ⟨⟨6, by decide⟩, rfl⟩
  | 1  => exact ⟨⟨2, by decide⟩, rfl⟩
  | 2  => exact ⟨⟨4, by decide⟩, rfl⟩
  | 3  => exact ⟨⟨1, by decide⟩, rfl⟩
  | 4  => exact ⟨⟨6, by decide⟩, rfl⟩
  | 5  => exact ⟨⟨6, by decide⟩, rfl⟩
  | 6  => exact ⟨⟨2, by decide⟩, rfl⟩
  | 7  => exact ⟨⟨1, by decide⟩, rfl⟩
  | 8  => exact ⟨⟨2, by decide⟩, rfl⟩
  | 9  => exact ⟨⟨10, by decide⟩, rfl⟩
  | 10 => exact ⟨⟨4, by decide⟩, rfl⟩
  | 11 => exact ⟨⟨1, by decide⟩, rfl⟩
  | 12 => exact ⟨⟨6, by decide⟩, rfl⟩
  | 13 => exact ⟨⟨2, by decide⟩, rfl⟩
  | 14 => exact ⟨⟨4, by decide⟩, rfl⟩
  | 15 => exact ⟨⟨1, by decide⟩, rfl⟩
  | 16 => exact ⟨⟨2, by decide⟩, rfl⟩
  | 17 => exact ⟨⟨6, by decide⟩, rfl⟩
  | 18 => exact ⟨⟨2, by decide⟩, rfl⟩
  | 19 => exact ⟨⟨1, by decide⟩, rfl⟩
  | n + 20 => omega

def all20Nat : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem mem_all20Nat (v : Fin 20) : v.val ∈ all20Nat := by
  rcases v with ⟨v, hv⟩
  dsimp only
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => decide
  | n + 20 => omega

def circ20ClosedNat (u v : Nat) : Bool :=
  (u == v) || isStep20 (sub20Nat u v)

theorem circ20ClosedB_eq_nat (u v : Fin 20) :
    circ20ClosedB u v = circ20ClosedNat u.val v.val := by
  unfold circ20ClosedB circ20AdjB circ20ClosedNat
  have heq : (u == v) = (u.val == v.val) := by
    cases h : (u.val == v.val)
    · rw [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (congrArg Fin.val he)
    · rw [beq_iff_eq] at h ⊢; exact Fin.ext h
  rw [heq]

/-- No safe robber position at `c1 = 0, c2 = d` can be captured in one move by either cop. -/
theorem checkUncapturedB :
    all20Nat.all (fun d => all20Nat.all (fun r =>
      !safeAtDiff d r || (!circ20ClosedNat 0 r && !circ20ClosedNat d r))) = true :=
  rfl

theorem safeAtDiff_uncaptured :
    ∀ d r : Fin 20, safeAtDiff d.val r.val = true →
      circ20ClosedB ⟨0, by decide⟩ r = false ∧ circ20ClosedB d r = false := by
  intro d r hs
  have h := checkUncapturedB
  rw [List.all_eq_true] at h
  have h1 := h d.val (mem_all20Nat d)
  rw [List.all_eq_true] at h1
  have h2 := h1 r.val (mem_all20Nat r)
  rw [hs] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h2
  rw [circ20ClosedB_eq_nat, circ20ClosedB_eq_nat]
  exact h2

/-- Pure `Nat` lookup table of the 9 closed neighbors of each `v ∈ {0..19}` in `circ20` (zero `mod`, zero `dite`). -/
def nbrs20Nat (v : Nat) : List Nat :=
  match v with
  | 0  => [0, 3, 5, 7, 8, 12, 13, 15, 17]
  | 1  => [1, 4, 6, 8, 9, 13, 14, 16, 18]
  | 2  => [2, 5, 7, 9, 10, 14, 15, 17, 19]
  | 3  => [3, 6, 8, 10, 11, 15, 16, 18, 0]
  | 4  => [4, 7, 9, 11, 12, 16, 17, 19, 1]
  | 5  => [5, 8, 10, 12, 13, 17, 18, 0, 2]
  | 6  => [6, 9, 11, 13, 14, 18, 19, 1, 3]
  | 7  => [7, 10, 12, 14, 15, 19, 0, 2, 4]
  | 8  => [8, 11, 13, 15, 16, 0, 1, 3, 5]
  | 9  => [9, 12, 14, 16, 17, 1, 2, 4, 6]
  | 10 => [10, 13, 15, 17, 18, 2, 3, 5, 7]
  | 11 => [11, 14, 16, 18, 19, 3, 4, 6, 8]
  | 12 => [12, 15, 17, 19, 0, 4, 5, 7, 9]
  | 13 => [13, 16, 18, 0, 1, 5, 6, 8, 10]
  | 14 => [14, 17, 19, 1, 2, 6, 7, 9, 11]
  | 15 => [15, 18, 0, 2, 3, 7, 8, 10, 12]
  | 16 => [16, 19, 1, 3, 4, 8, 9, 11, 13]
  | 17 => [17, 0, 2, 4, 5, 9, 10, 12, 14]
  | 18 => [18, 1, 3, 5, 6, 10, 11, 13, 15]
  | 19 => [19, 2, 4, 6, 7, 11, 12, 14, 16]
  | _  => []

/-- Pure `Nat` lookup table of safe vertices for each `d ∈ {0..19}`. -/
def safeListNat (d : Nat) : List Nat :=
  match d with
  | 0  => [6, 14]
  | 1  => [2, 10, 11, 19]
  | 2  => [4, 6, 16, 18]
  | 3  => [1, 2, 9, 14]
  | 4  => [6, 10, 14, 18]
  | 5  => [6, 11, 14, 19]
  | 6  => [2, 4, 10, 16]
  | 7  => [1, 6, 9, 18]
  | 8  => [2, 6, 14]
  | 9  => [10, 11, 18, 19]
  | 10 => [4, 6, 14, 16]
  | 11 => [1, 2, 9, 10]
  | 12 => [6, 14, 18]
  | 13 => [2, 11, 14, 19]
  | 14 => [4, 10, 16, 18]
  | 15 => [1, 6, 9, 14]
  | 16 => [2, 6, 10, 14]
  | 17 => [6, 11, 18, 19]
  | 18 => [2, 4, 14, 16]
  | 19 => [1, 9, 10, 18]
  | _  => []

theorem checkSafeListB :
    all20Nat.all (fun d => all20Nat.all (fun r =>
      !safeAtDiff d r || (safeListNat d).any (fun x => r == x))) = true :=
  rfl

theorem mem_safeListNat_of_safeAtDiff :
    ∀ d r : Fin 20, safeAtDiff d.val r.val = true → r.val ∈ safeListNat d.val := by
  intro d r hs
  have h := checkSafeListB
  rw [List.all_eq_true] at h
  have h1 := h d.val (mem_all20Nat d)
  rw [List.all_eq_true] at h1
  have h2 := h1 r.val (mem_all20Nat r)
  rw [hs] at h2
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at h2
  obtain ⟨x, hx, rfl⟩ := h2
  exact hx

theorem checkNbrs20B :
    all20Nat.all (fun v => all20Nat.all (fun w =>
      (nbrs20Nat v).any (fun x => w == x) == circ20ClosedNat v w)) = true :=
  rfl

theorem mem_nbrs20Nat_iff :
    ∀ v w : Fin 20, w.val ∈ nbrs20Nat v.val ↔ circ20ClosedB v w = true := by
  intro v w
  rw [circ20ClosedB_eq_nat]
  have h := checkNbrs20B
  rw [List.all_eq_true] at h
  have h1 := h v.val (mem_all20Nat v)
  rw [List.all_eq_true] at h1
  have h2 := beq_iff_eq.mp (h1 w.val (mem_all20Nat w))
  rw [← h2, List.any_eq_true]
  constructor
  · intro hw; exact ⟨w.val, hw, beq_self_eq_true _⟩
  · rintro ⟨x, hx, hwx⟩; rw [beq_iff_eq] at hwx; exact hwx ▸ hx

theorem checkNbrsLtB :
    all20Nat.all (fun v => (nbrs20Nat v).all (fun x => decide (x < 20))) = true :=
  rfl

theorem mem_nbrs20Nat_lt :
    ∀ v : Fin 20, (nbrs20Nat v.val).all (fun x => x < 20) = true := by
  intro v
  have h := checkNbrsLtB
  rw [List.all_eq_true] at h
  exact h v.val (mem_all20Nat v)

/-- Compact exact predicate characterizing when relative robber position `r_rel` can reach
    a safe vertex at relative cop separation `d'` in one step (either moving along an edge or staying put). -/
def isMult4 (r : Nat) : Bool := r == 0 || r == 4 || r == 8 || r == 12 || r == 16
def isMult5 (r : Nat) : Bool := r == 0 || r == 5 || r == 10 || r == 15

def canReachSafeTbl (d' r : Nat) : Bool :=
  match d' with
  | 0  => !isMult4 r && !isMult5 r
  | 4 | 8 | 12 | 16 => !isMult4 r
  | 5 | 10 | 15     => !isMult5 r
  | _  => r != 0 && r != d'

theorem checkCanReachSafeB :
    all20Nat.all (fun d' => all20Nat.all (fun r =>
      !canReachSafeTbl d' r ||
      (safeListNat d').any (fun s => circ20ClosedNat r s))) = true :=
  rfl

theorem checkSafeListValidB :
    all20Nat.all (fun d' => (safeListNat d').all (fun s => decide (s < 20) && safeAtDiff d' s)) = true :=
  rfl

theorem canReachSafe_spec (d' r : Fin 20) (h : canReachSafeTbl d'.val r.val = true) :
    ∃ s : Fin 20, circ20ClosedB r s = true ∧ safeAtDiff d'.val s.val = true := by
  have h1 := checkCanReachSafeB
  rw [List.all_eq_true] at h1
  have h2 := h1 d'.val (mem_all20Nat d')
  rw [List.all_eq_true] at h2
  have h3 := h2 r.val (mem_all20Nat r)
  rw [h] at h3
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at h3
  obtain ⟨sNat, hsMem, hsAdj⟩ := h3
  have hv := checkSafeListValidB
  rw [List.all_eq_true] at hv
  have hv1 := hv d'.val (mem_all20Nat d')
  rw [List.all_eq_true] at hv1
  have hv2 := hv1 sNat hsMem
  rw [Bool.and_eq_true] at hv2
  have hslt : sNat < 20 := of_decide_eq_true hv2.1
  refine ⟨⟨sNat, hslt⟩, ?_, hv2.2⟩
  rw [circ20ClosedB_eq_nat]
  exact hsAdj

def checkDiffStepNat (d : Nat) : Bool :=
  (safeListNat d).all fun r =>
    (nbrs20Nat 0).all fun u1 =>
      let r_rel := sub20Nat r u1
      (nbrs20Nat d).all fun u2 =>
        canReachSafeTbl (sub20Nat u2 u1) r_rel

theorem checkDiffStep_0  : checkDiffStepNat 0  = true := rfl
theorem checkDiffStep_1  : checkDiffStepNat 1  = true := rfl
theorem checkDiffStep_2  : checkDiffStepNat 2  = true := rfl
theorem checkDiffStep_3  : checkDiffStepNat 3  = true := rfl
theorem checkDiffStep_4  : checkDiffStepNat 4  = true := rfl
theorem checkDiffStep_5  : checkDiffStepNat 5  = true := rfl
theorem checkDiffStep_6  : checkDiffStepNat 6  = true := rfl
theorem checkDiffStep_7  : checkDiffStepNat 7  = true := rfl
theorem checkDiffStep_8  : checkDiffStepNat 8  = true := rfl
theorem checkDiffStep_9  : checkDiffStepNat 9  = true := rfl
theorem checkDiffStep_10 : checkDiffStepNat 10 = true := rfl
theorem checkDiffStep_11 : checkDiffStepNat 11 = true := rfl
theorem checkDiffStep_12 : checkDiffStepNat 12 = true := rfl
theorem checkDiffStep_13 : checkDiffStepNat 13 = true := rfl
theorem checkDiffStep_14 : checkDiffStepNat 14 = true := rfl
theorem checkDiffStep_15 : checkDiffStepNat 15 = true := rfl
theorem checkDiffStep_16 : checkDiffStepNat 16 = true := rfl
theorem checkDiffStep_17 : checkDiffStepNat 17 = true := rfl
theorem checkDiffStep_18 : checkDiffStepNat 18 = true := rfl
theorem checkDiffStep_19 : checkDiffStepNat 19 = true := rfl

theorem checkDiffStep_all : ∀ d : Fin 20, checkDiffStepNat d.val = true := by
  intro ⟨v, hv⟩
  match v with
  | 0  => exact checkDiffStep_0  | 1  => exact checkDiffStep_1
  | 2  => exact checkDiffStep_2  | 3  => exact checkDiffStep_3
  | 4  => exact checkDiffStep_4  | 5  => exact checkDiffStep_5
  | 6  => exact checkDiffStep_6  | 7  => exact checkDiffStep_7
  | 8  => exact checkDiffStep_8  | 9  => exact checkDiffStep_9
  | 10 => exact checkDiffStep_10 | 11 => exact checkDiffStep_11
  | 12 => exact checkDiffStep_12 | 13 => exact checkDiffStep_13
  | 14 => exact checkDiffStep_14 | 15 => exact checkDiffStep_15
  | 16 => exact checkDiffStep_16 | 17 => exact checkDiffStep_17
  | 18 => exact checkDiffStep_18 | 19 => exact checkDiffStep_19
  | n + 20 => omega

theorem safeAtDiff_step (d r u1 u2 : Fin 20)
    (hsafe : safeAtDiff d.val r.val = true)
    (hu1 : circ20ClosedB ⟨0, by decide⟩ u1 = true)
    (hu2 : circ20ClosedB d u2 = true) :
    ∃ r' : Fin 20, circ20ClosedB r r' = true ∧
      safeAtDiff (sub20 u2 u1).val (sub20 r' u1).val = true := by
  have hchk := checkDiffStep_all d
  unfold checkDiffStepNat at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk r.val (mem_safeListNat_of_safeAtDiff d r hsafe)
  rw [List.all_eq_true] at h1
  have h2 := h1 u1.val ((mem_nbrs20Nat_iff ⟨0, by decide⟩ u1).mpr hu1)
  rw [List.all_eq_true] at h2
  have h3 := h2 u2.val ((mem_nbrs20Nat_iff d u2).mpr hu2)
  rw [sub20Nat_eq_sub20 u2 u1, sub20Nat_eq_sub20 r u1] at h3
  obtain ⟨s, hsAdj, hsSafe⟩ := canReachSafe_spec (sub20 u2 u1) (sub20 r u1) h3
  let r' : Fin 20 := add20 u1 s
  refine ⟨r', ?_, ?_⟩
  · rw [← circ20ClosedB_shift r r' u1, sub20_add20_cancel]
    exact hsAdj
  · rw [sub20_add20_cancel]
    exact hsSafe

theorem sub20_self (c : Fin 20) : sub20 c c = ⟨0, by decide⟩ := by
  apply Fin.ext
  rw [← sub20Nat_eq_sub20]
  unfold sub20Nat
  rw [if_pos (Nat.le_refl _), Nat.sub_self]

/-- Full invariance of `isSafe` for arbitrary cop positions `(c1, c2)` and robber `r`. -/
theorem isSafe_uncaptured (c1 c2 r : Fin 20) (hs : isSafe c1 c2 r = true) :
    ¬ closedAdj circ20 c1 r ∧ ¬ closedAdj circ20 c2 r := by
  unfold isSafe at hs
  obtain ⟨h0, hd⟩ := safeAtDiff_uncaptured (sub20 c2 c1) (sub20 r c1) hs
  constructor
  · rw [closedAdj_circ20_iff]
    have hshift := circ20ClosedB_shift c1 r c1
    rw [sub20_self c1] at hshift
    rw [← hshift, h0]
    exact Bool.noConfusion
  · rw [closedAdj_circ20_iff]
    have hshift := circ20ClosedB_shift c2 r c1
    rw [← hshift, hd]
    exact Bool.noConfusion

theorem isSafe_step (c1 c2 r c1' c2' : Fin 20)
    (hs : isSafe c1 c2 r = true)
    (h1 : closedAdj circ20 c1 c1')
    (h2 : closedAdj circ20 c2 c2') :
    ∃ r' : Fin 20, closedAdj circ20 r r' ∧ isSafe c1' c2' r' = true := by
  unfold isSafe at hs ⊢
  rw [closedAdj_circ20_iff] at h1 h2
  have hu1 : circ20ClosedB ⟨0, by decide⟩ (sub20 c1' c1) = true := by
    rw [← sub20_self c1, circ20ClosedB_shift]; exact h1
  have hu2 : circ20ClosedB (sub20 c2 c1) (sub20 c2' c1) = true := by
    rw [circ20ClosedB_shift]; exact h2
  obtain ⟨x', hx'adj, hx'safe⟩ := safeAtDiff_step (sub20 c2 c1) (sub20 r c1) (sub20 c1' c1) (sub20 c2' c1) hs hu1 hu2
  let r' : Fin 20 := add20 c1 x'
  refine ⟨r', ?_, ?_⟩
  · rw [closedAdj_circ20_iff]
    rw [← circ20ClosedB_shift r r' c1]
    have hr' : sub20 r' c1 = x' := sub20_add20_cancel c1 x'
    rw [hr']; exact hx'adj
  · have hr' : sub20 r' c1 = x' := sub20_add20_cancel c1 x'
    rw [← sub20_sub20_shift c2' c1' c1, ← sub20_sub20_shift r' c1' c1, hr']
    exact hx'safe

/-- No safe configuration `(cs, r)` can ever be cop-winning for 2 standard cops. -/
theorem not_copCanWinFrom_of_isSafe (cs : Fin 2 → Fin 20) (r : Fin 20)
    (hwin : CopCanWinFrom 2 circ20 cs r) :
    isSafe (cs ⟨0, by decide⟩) (cs ⟨1, by decide⟩) r = false := by
  induction hwin with
  | capture cs r hcap =>
    cases hs : isSafe (cs ⟨0, by decide⟩) (cs ⟨1, by decide⟩) r
    · rfl
    · exfalso
      obtain ⟨h0, h1⟩ := isSafe_uncaptured (cs ⟨0, by decide⟩) (cs ⟨1, by decide⟩) r hs
      obtain ⟨i, hi⟩ := hcap
      match i with
      | ⟨0, _⟩ => exact h0 hi
      | ⟨1, _⟩ => exact h1 hi
  | step cs cs' r hmove hrob ih =>
    cases hs : isSafe (cs ⟨0, by decide⟩) (cs ⟨1, by decide⟩) r
    · rfl
    · exfalso
      obtain ⟨r', hr'adj, hr'safe⟩ := isSafe_step
        (cs ⟨0, by decide⟩) (cs ⟨1, by decide⟩) r
        (cs' ⟨0, by decide⟩) (cs' ⟨1, by decide⟩) hs
        (hmove ⟨0, by decide⟩) (hmove ⟨1, by decide⟩)
      have hfalse := ih r' hr'adj
      rw [hr'safe] at hfalse
      exact Bool.noConfusion hfalse

/-- Two standard cops CANNOT catch the robber on `circ20` (hence `c(circ20) ≥ 3`). -/
theorem circ20_not_copWins_two : ¬ CopWins 2 circ20 := by
  rintro ⟨cs, hcs⟩
  obtain ⟨x, hx⟩ := safeAtDiff_nonempty (sub20 (cs ⟨1, by decide⟩) (cs ⟨0, by decide⟩))
  let r : Fin 20 := add20 (cs ⟨0, by decide⟩) x
  have hsafe : isSafe (cs ⟨0, by decide⟩) (cs ⟨1, by decide⟩) r = true := by
    unfold isSafe
    rw [sub20_add20_cancel]
    exact hx
  have hfalse := not_copCanWinFrom_of_isSafe cs r (hcs r)
  rw [hsafe] at hfalse
  exact Bool.noConfusion hfalse

/-! ## Section 7: Final Disproof Theorem -/

/-- **MAIN THEOREM (Complete Disproof of Wagner's 2013 Conjecture `telepisnormal`, `arXiv:1312.7555v3`):**
    There exists a finite connected simple graph `G` of exact diameter 2 whose teleporting
    cop number is strictly smaller than its standard cop number (`c_T(G) = 2 < 3 ≤ c(G)`). -/
theorem disproof_wagner_2013_conjecture :
    ∃ (n : Nat) (G : SimpleGraph n),
      HasDiameterTwo G ∧
      TeleCopWins 2 G ∧
      ¬ TeleCopWins 1 G ∧
      ¬ CopWins 2 G :=
  ⟨20, circ20, circ20_hasDiameterTwo, circ20_teleCopWins_two,
   circ20_not_teleCopWins_one, circ20_not_copWins_two⟩

/-- Negation of the universal statement of Wagner's Conjecture `telepisnormal`. -/
theorem not_wagner_telepisnormal :
    ¬ (∀ (n : Nat) (G : SimpleGraph n), HasDiameterTwo G → ∀ k : Nat, TeleCopWins k G ↔ CopWins k G) := by
  intro hall
  have h2 := (hall 20 circ20 circ20_hasDiameterTwo 2).mp circ20_teleCopWins_two
  exact circ20_not_copWins_two h2

/-! ## Axiom Audit -/
#print axioms circ20_hasDiameterTwo
#print axioms circ20_teleCopWins_two
#print axioms circ20_not_teleCopWins_one
#print axioms circ20_not_copWins_two
#print axioms disproof_wagner_2013_conjecture
#print axioms not_wagner_telepisnormal

end Disproof1312_7555
