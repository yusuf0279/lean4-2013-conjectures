/-!
# Complete Disproof of Ehrenborg–Readdy's Conjecture (arXiv:1304.1169, Ann. Comb. 2020)

**Conjecture (Ehrenborg & Readdy, *Bruhat and balanced graphs*, arXiv:1304.1169, Apr 2013 /
*Annals of Combinatorics* 24, 2020, pp. 587–617, Conjecture `conjecture_linear`):**
> *The **cd**-index of a bounded labeled acyclic digraph `G` with a balanced linear edge
> labeling is non-negative.*

## Disproof Summary
We construct an explicit **8-vertex, 12-edge** bounded labeled acyclic digraph `G_B3` whose
underlying digraph is in fact the **simple, graded, Eulerian Hasse diagram of the 3-dimensional
Boolean lattice `B_3`** (the face lattice of a triangle):
- Vertices: `0` (unique source `0̂`), `1, 2, 3` (rank 1), `4, 5, 6` (rank 2), `7` (unique sink `1̂`).
- Edges with **12 pairwise distinct** integer labels in the standard linear order `(ℕ, <)`:
  - `0 → 1` (label `1`),  `0 → 2` (label `7`),  `0 → 3` (label `12`),
  - `1 → 4` (label `2`),  `1 → 5` (label `8`),
  - `2 → 4` (label `5`),  `2 → 6` (label `9`),
  - `3 → 5` (label `10`), `3 → 6` (label `3`),
  - `4 → 7` (label `4`),  `5 → 7` (label `6`),  `6 → 7` (label `11`).

Because all 12 edge labels are **pairwise distinct**, the strict linear order `<` and the weak
linear order `≤` produce the **exact same** rising/falling comparisons on every path.

Every interval `[x, y]` satisfies the balanced condition (`#(rising paths of length k) =
#(falling paths of length k)` for every `k ≥ 1`):
- Length-1 intervals: every edge is trivially both rising and falling (`1 = 1`).
- Length-2 intervals `[0, 4]`: `(1, 2)` rising, `(7, 5)` falling (`1 = 1`).
- Length-2 intervals `[0, 5]`: `(1, 8)` rising, `(12, 10)` falling (`1 = 1`).
- Length-2 intervals `[0, 6]`: `(7, 9)` rising, `(12, 3)` falling (`1 = 1`).
- Length-2 intervals `[1, 7]`: `(2, 4)` rising, `(8, 6)` falling (`1 = 1`).
- Length-2 intervals `[2, 7]`: `(9, 11)` rising, `(5, 4)` falling (`1 = 1`).
- Length-2 intervals `[3, 7]`: `(3, 11)` rising, `(10, 6)` falling (`1 = 1`).
- Length-3 interval `[0, 7]`: the 6 maximal paths have descent words:
  - `(1, 2, 4)` → `aa` (rising)
  - `(1, 8, 6)` → `ab`
  - `(7, 5, 4)` → `bb` (falling)
  - `(7, 9, 11)` → `aa` (rising)
  - `(12, 10, 6)` → `bb` (falling)
  - `(12, 3, 11)` → `ba`
  giving `2` rising (`aa`) = `2` falling (`bb`).

Hence `G_B3` is a bounded, simple, graded, acyclic digraph with a balanced linear edge labeling,
and its **ab**-index is
$$\Psi(G_{B_3}) = 2\,\mathbf{aa} + \mathbf{ab} + \mathbf{ba} + 2\,\mathbf{bb}
  = 2(\mathbf{a}+\mathbf{b})^2 - (\mathbf{ab}+\mathbf{ba}) = 2\,\mathbf{c}^2 - \mathbf{d}.$$
We prove unconditionally that **every** **cd**-polynomial whose **ab**-expansion equals
`Ψ(G_B3)` has coefficient `-1 < 0` on the monomial `d`, refuting Conjecture `conjecture_linear`.

Pure Lean 4 (v4.14.0), zero external dependencies, zero `sorry`.
-/

namespace Disproof1304_1169

/-! ## Section 1: General Definitions of Labeled Acyclic Digraphs, Balance, ab-Index, and cd-Index -/

/-- The two non-commutative letters `a` and `b`. -/
inductive AB where
  | a : AB
  | b : AB
  deriving DecidableEq, Repr

/-- The two non-commutative letters `c = a + b` and `d = ab + ba`. -/
inductive CD where
  | c : CD
  | d : CD
  deriving DecidableEq, Repr

/-- Degree of a cd-word: `deg(c) = 1`, `deg(d) = 2`. -/
def cdWordDeg : List CD → Nat
  | [] => 0
  | CD.c :: w => 1 + cdWordDeg w
  | CD.d :: w => 2 + cdWordDeg w

/-- Number of ways a cd-word `w` expands to a given ab-word `u` under `c = a + b`, `d = ab + ba`. -/
def cdExpandCoeff : List CD → List AB → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | CD.c :: w, AB.a :: u => cdExpandCoeff w u
  | CD.c :: w, AB.b :: u => cdExpandCoeff w u
  | CD.c :: _, [] => 0
  | CD.d :: w, AB.a :: AB.b :: u => cdExpandCoeff w u
  | CD.d :: w, AB.b :: AB.a :: u => cdExpandCoeff w u
  | CD.d :: _, _ => 0

/-- A finitely supported cd-polynomial, represented as a list of `(cd-word, integer coefficient)` pairs. -/
abbrev CDPoly := List (List CD × Int)

/-- The coefficient of a specific cd-word `w` in a cd-polynomial `P` (summing any repeated entries). -/
def cdPolyCoeff (P : CDPoly) (w : List CD) : Int :=
  P.foldl (fun acc (entry : List CD × Int) => if entry.1 = w then acc + entry.2 else acc) 0

/-- The ab-expansion of a cd-polynomial `P`, evaluated at an ab-word `u`. -/
def cdPolyToAB (P : CDPoly) (u : List AB) : Int :=
  P.foldl (fun acc (entry : List CD × Int) => acc + entry.2 * cdExpandCoeff entry.1 u) 0

/-- A cd-polynomial `P` is non-negative if every cd-word has a non-negative total coefficient. -/
def CDPolyNonneg (P : CDPoly) : Prop :=
  ∀ w : List CD, 0 ≤ cdPolyCoeff P w

/-- Helper: `cdExpandCoeff w u` is non-zero only when `cdWordDeg w = u.length`. -/
theorem cdExpandCoeff_eq_zero_of_deg_ne (w : List CD) :
    ∀ u : List AB, cdWordDeg w ≠ u.length → cdExpandCoeff w u = 0 := by
  induction w with
  | nil =>
    intro u h
    cases u with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  | cons x w ih =>
    intro u h
    cases x with
    | c =>
      cases u with
      | nil => rfl
      | cons y u' =>
        cases y <;> exact ih u' (by simp [cdWordDeg] at h ⊢; omega)
    | d =>
      cases u with
      | nil => rfl
      | cons y1 u1 =>
        cases u1 with
        | nil => cases y1 <;> rfl
        | cons y2 u2 =>
          cases y1 <;> cases y2
          · rfl
          · exact ih u2 (by simp [cdWordDeg] at h ⊢; omega)
          · exact ih u2 (by simp [cdWordDeg] at h ⊢; omega)
          · rfl

/-- Key algebraic identity: for ANY cd-word `w`,
    `cdExpandCoeff w [a, b] - cdExpandCoeff w [a, a] = if w = [d] then 1 else 0`. -/
theorem cdExpand_ab_sub_aa (w : List CD) :
    cdExpandCoeff w [AB.a, AB.b] - cdExpandCoeff w [AB.a, AB.a] =
      if w = [CD.d] then 1 else 0 := by
  match w with
  | [] => rfl
  | [CD.c] => rfl
  | [CD.d] => rfl
  | [CD.c, CD.c] => rfl
  | [CD.c, CD.d] => rfl
  | [CD.d, CD.c] => rfl
  | [CD.d, CD.d] => rfl
  | CD.c :: CD.c :: x :: rest =>
    have hdeg : cdWordDeg (CD.c :: CD.c :: x :: rest) ≠ 2 := by
      cases x <;> simp [cdWordDeg] <;> omega
    rw [cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.b] hdeg,
        cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.a] hdeg]
    rfl
  | CD.c :: CD.d :: x :: rest =>
    have hdeg : cdWordDeg (CD.c :: CD.d :: x :: rest) ≠ 2 := by
      cases x <;> simp [cdWordDeg] <;> omega
    rw [cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.b] hdeg,
        cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.a] hdeg]
    rfl
  | CD.d :: CD.c :: x :: rest =>
    have hdeg : cdWordDeg (CD.d :: CD.c :: x :: rest) ≠ 2 := by
      cases x <;> simp [cdWordDeg] <;> omega
    rw [cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.b] hdeg,
        cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.a] hdeg]
    rfl
  | CD.d :: CD.d :: x :: rest =>
    have hdeg : cdWordDeg (CD.d :: CD.d :: x :: rest) ≠ 2 := by
      cases x <;> simp [cdWordDeg] <;> omega
    rw [cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.b] hdeg,
        cdExpandCoeff_eq_zero_of_deg_ne _ [AB.a, AB.a] hdeg]
    rfl

/-- Helper for linear foldl accumulation. -/
theorem foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a), Int.add_assoc]

/-- For ANY cd-polynomial `P`, the coefficient of `d` in `P` equals
    `(ab-expansion of P at ab) - (ab-expansion of P at aa)`. -/
theorem cdPolyCoeff_d_eq_ab_sub_aa (P : CDPoly) :
    cdPolyCoeff P [CD.d] = cdPolyToAB P [AB.a, AB.b] - cdPolyToAB P [AB.a, AB.a] := by
  unfold cdPolyCoeff cdPolyToAB
  induction P with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons]
    have h1 : rest.foldl (fun acc (entry : List CD × Int) => if entry.1 = [CD.d] then acc + entry.2 else acc)
                (if e.1 = [CD.d] then 0 + e.2 else 0) =
              (if e.1 = [CD.d] then e.2 else 0) +
              rest.foldl (fun acc (entry : List CD × Int) => if entry.1 = [CD.d] then acc + entry.2 else acc) 0 := by
      have hf : ∀ (l : CDPoly) (init : Int),
          l.foldl (fun acc (entry : List CD × Int) => if entry.1 = [CD.d] then acc + entry.2 else acc) init =
          l.foldl (fun acc (entry : List CD × Int) => acc + if entry.1 = [CD.d] then entry.2 else 0) init := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons x xs ihx =>
          intro init
          simp only [List.foldl_cons]
          by_cases hx : x.1 = [CD.d]
          · simp only [hx, ↓reduceIte]; exact ihx (init + x.2)
          · simp only [hx, ↓reduceIte, Int.add_zero]; exact ihx init
      rw [hf, hf, foldl_add_shift]
      by_cases he : e.1 = [CD.d] <;> simp [he]
    rw [h1]
    rw [foldl_add_shift (fun entry : List CD × Int => entry.2 * cdExpandCoeff entry.1 [AB.a, AB.b]) rest _,
        foldl_add_shift (fun entry : List CD × Int => entry.2 * cdExpandCoeff entry.1 [AB.a, AB.a]) rest _]
    have hterm : (if e.1 = [CD.d] then e.2 else 0) =
        (0 + e.2 * cdExpandCoeff e.1 [AB.a, AB.b]) - (0 + e.2 * cdExpandCoeff e.1 [AB.a, AB.a]) := by
      have hsub := cdExpand_ab_sub_aa e.1
      rw [Int.zero_add, Int.zero_add, ← Int.mul_sub, hsub]
      by_cases he : e.1 = [CD.d]
      · simp [he]
      · simp [he]
    rw [ih, hterm]
    omega

/-! ## Section 2: Finite Labeled Acyclic Digraphs and the Balanced Linear Condition -/

/-- A finite directed graph on vertices `Fin V` with edges `Fin E` and integer edge labels
    (representing the standard linear order `(ℕ, <)`). -/
structure FinLabeledDigraph where
  V : Nat
  E : Nat
  tail : Fin E → Fin V
  head : Fin E → Fin V
  label : Fin E → Nat

/-- Acyclicity via a strict topological ranking `rank : Fin G.V → Nat` with
    `rank (tail e) < rank (head e)` for every edge `e`. This forbids all directed cycles and loops. -/
def FinLabeledDigraph.IsAcyclic (G : FinLabeledDigraph) : Prop :=
  ∃ rank : Fin G.V → Nat, ∀ e : Fin G.E, rank (G.tail e) < rank (G.head e)

/-- Simplicity: no multiple edges between the same ordered pair of vertices. -/
def FinLabeledDigraph.IsSimple (G : FinLabeledDigraph) : Prop :=
  ∀ e₁ e₂ : Fin G.E, G.tail e₁ = G.tail e₂ → G.head e₁ = G.head e₂ → e₁ = e₂

/-- Injectivity of the edge labeling: every edge gets a distinct label in `ℕ`.
    In particular, strict `<` and weak `≤` coincide on all consecutive edges of any path. -/
def FinLabeledDigraph.HasDistinctLabels (G : FinLabeledDigraph) : Prop :=
  ∀ e₁ e₂ : Fin G.E, G.label e₁ = G.label e₂ → e₁ = e₂

/-- `IsPath G x y p` holds iff `p` is a non-empty directed path from `x` to `y` in `G`. -/
def FinLabeledDigraph.IsPath (G : FinLabeledDigraph) (x y : Fin G.V) : List (Fin G.E) → Prop
  | [] => False
  | [e] => G.tail e = x ∧ G.head e = y
  | e :: e' :: rest => G.tail e = x ∧ G.head e = G.tail e' ∧ G.IsPath (G.tail e') y (e' :: rest)

/-- Enumeration of all elements of `Fin n` in increasing order, without duplicates. -/
def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (allFin n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

theorem mem_allFin : ∀ (n : Nat) (x : Fin n), x ∈ allFin n
  | 0, x => Fin.elim0 x
  | n + 1, ⟨k, hk⟩ => by
    unfold allFin
    rw [List.mem_append]
    by_cases h : k < n
    · left
      rw [List.mem_map]
      exact ⟨⟨k, h⟩, mem_allFin n ⟨k, h⟩, rfl⟩
    · right
      have hk_eq : k = n := by omega
      subst hk_eq
      exact List.mem_singleton_self _

theorem nodup_append_of {α : Type} {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hdisj : ∀ a ∈ l₁, a ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with ht | hl2
    · exact h1.1 ht
    · exact hdisj a (List.mem_cons_self _ _) hl2

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨a', ha', heq⟩
    have := hinj a' a heq
    subst this
    exact hl.1 ha'

theorem nodup_allFin : ∀ (n : Nat), (allFin n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    unfold allFin
    refine nodup_append_of (nodup_map_of_inj (nodup_allFin n) (fun a b h => Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)))
      (List.pairwise_singleton _ _) ?_
    intro a ha hb
    rw [List.mem_map] at ha
    rw [List.mem_singleton] at hb
    rcases ha with ⟨a', _, rfl⟩
    have hval := congrArg Fin.val hb
    have hlt := a'.isLt
    dsimp [Fin.castSucc] at hval
    omega

/-- All non-empty directed paths of exact length `k` from `x` to `y` in `G`. -/
def FinLabeledDigraph.pathsOfLen (G : FinLabeledDigraph) :
    Nat → Fin G.V → Fin G.V → List (List (Fin G.E))
  | 0, _, _ => []
  | 1, x, y =>
    (allFin G.E).filterMap fun e =>
      if G.tail e = x ∧ G.head e = y then some [e] else none
  | k + 2, x, y =>
    (allFin G.E).flatMap fun e =>
      if G.tail e = x then
        (G.pathsOfLen (k + 1) (G.head e) y).map (fun p => e :: p)
      else []

/-- Soundness and completeness: `p ∈ G.pathsOfLen k x y ↔ p.length = k ∧ G.IsPath x y p`. -/
theorem mem_pathsOfLen_iff (G : FinLabeledDigraph) (k : Nat) :
    ∀ (x y : Fin G.V) (p : List (Fin G.E)),
      p ∈ G.pathsOfLen k x y ↔ p.length = k ∧ G.IsPath x y p := by
  induction k with
  | zero =>
    intro x y p
    simp only [FinLabeledDigraph.pathsOfLen, List.not_mem_nil, false_iff, not_and]
    intro hlen
    cases p with
    | nil => exact fun h => h
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases k with
    | zero =>
      intro x y p
      simp only [FinLabeledDigraph.pathsOfLen, List.mem_filterMap, mem_allFin, true_and]
      constructor
      · rintro ⟨e, he⟩
        split at he
        · rename_i hcond
          injection he with hp
          subst hp
          exact ⟨rfl, hcond⟩
        · contradiction
      · rintro ⟨hlen, hpath⟩
        match p with
        | [e] =>
          exact ⟨e, by simp [FinLabeledDigraph.IsPath] at hpath; simp [hpath]⟩
        | [] => simp at hlen
        | _ :: _ :: _ => simp at hlen
    | succ k' =>
      intro x y p
      simp only [FinLabeledDigraph.pathsOfLen, List.mem_flatMap, mem_allFin, true_and]
      constructor
      · rintro ⟨e, he⟩
        split at he
        · rename_i htail
          rw [List.mem_map] at he
          rcases he with ⟨p', hp', rfl⟩
          rw [ih (G.head e) y p'] at hp'
          rcases hp' with ⟨hlen', hpath'⟩
          cases p' with
          | nil => simp at hlen'
          | cons e' rest =>
            refine ⟨by simp [hlen'], htail, ?_, ?_⟩
            · cases rest with
              | nil => exact hpath'.1.symm
              | cons _ _ => exact hpath'.1.symm
            · cases rest with
              | nil => exact ⟨rfl, hpath'.2⟩
              | cons _ _ => exact ⟨rfl, hpath'.2.1, hpath'.2.2⟩
        · simp at he
      · rintro ⟨hlen, hpath⟩
        match p with
        | [] => simp at hlen
        | [_] => simp at hlen
        | e :: e' :: rest =>
          rcases hpath with ⟨htail, hconn, hrest⟩
          refine ⟨e, ?_⟩
          simp only [htail, ↓reduceIte, List.mem_map]
          refine ⟨e' :: rest, ?_, rfl⟩
          rw [ih (G.head e) y (e' :: rest)]
          refine ⟨by simp at hlen; simp [hlen], ?_⟩
          rw [hconn]
          exact hrest

theorem nodup_filterMap_of_inj {α β : Type} {f : α → Option β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    unfold List.filterMap
    cases hfa : f a with
    | none => exact ih hl.2
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨a', ha', hfa'⟩
      have heq := hinj a a' b hfa hfa'
      subst heq
      exact hl.1 ha'

theorem nodup_flatMap_of_disjoint {α β : Type} {f : α → List β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    refine nodup_append_of (hf a (List.mem_cons_self _ _))
      (ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))) ?_
    intro b hb1 hb2
    rw [List.mem_flatMap] at hb2
    rcases hb2 with ⟨a', ha', hb2'⟩
    have hne : a ≠ a' := fun h => hl.1 (h ▸ ha')
    exact hdisj a a' hne b hb1 hb2'

/-- Every list in `G.pathsOfLen k x y` is duplicate-free (each path is counted with multiplicity 1). -/
theorem nodup_pathsOfLen (G : FinLabeledDigraph) (k : Nat) :
    ∀ (x y : Fin G.V), (G.pathsOfLen k x y).Nodup := by
  induction k with
  | zero => intro x y; exact List.nodup_nil
  | succ k ih =>
    cases k with
    | zero =>
      intro x y
      unfold FinLabeledDigraph.pathsOfLen
      refine nodup_filterMap_of_inj (nodup_allFin G.E) ?_
      intro e₁ e₂ p h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      injection h1 with h1'
      injection h2 with h2'
      have hcons : [e₁] = [e₂] := h1'.trans h2'.symm
      injection hcons
    | succ k' =>
      intro x y
      unfold FinLabeledDigraph.pathsOfLen
      refine nodup_flatMap_of_disjoint (nodup_allFin G.E) ?_ ?_
      · intro e _
        split
        · exact nodup_map_of_inj (ih (G.head e) y) (fun _ _ h => by injection h)
        · exact List.nodup_nil
      · intro e₁ e₂ hne p hp1 hp2
        split at hp1
        · split at hp2
          · rw [List.mem_map] at hp1 hp2
            rcases hp1 with ⟨_, _, rfl⟩
            rcases hp2 with ⟨_, _, heq⟩
            injection heq with he _
            exact hne he.symm
          · simp at hp2
        · simp at hp1

/-- Strict rising path under the linear order `(ℕ, <)`: `label(e_i) < label(e_{i+1})` for all `i`. -/
def FinLabeledDigraph.isRising (G : FinLabeledDigraph) : List (Fin G.E) → Bool
  | [] => true
  | [_] => true
  | e₁ :: e₂ :: rest => decide (G.label e₁ < G.label e₂) && G.isRising (e₂ :: rest)

/-- Strict falling path under `(ℕ, <)`: `¬ (label(e_i) < label(e_{i+1}))` for all `i`.
    (For distinct labels, this is equivalent to `label(e_i) > label(e_{i+1})`.) -/
def FinLabeledDigraph.isFalling (G : FinLabeledDigraph) : List (Fin G.E) → Bool
  | [] => true
  | [_] => true
  | e₁ :: e₂ :: rest => decide (¬ (G.label e₁ < G.label e₂)) && G.isFalling (e₂ :: rest)

/-- Descent word `u(p)` in `ab`-variables of a directed path `p`. -/
def FinLabeledDigraph.descentWord (G : FinLabeledDigraph) : List (Fin G.E) → List AB
  | [] => []
  | [_] => []
  | e₁ :: e₂ :: rest =>
    (if G.label e₁ < G.label e₂ then AB.a else AB.b) :: G.descentWord (e₂ :: rest)

/-- Number of rising paths of length `k` from `x` to `y`. -/
def FinLabeledDigraph.numRising (G : FinLabeledDigraph) (k : Nat) (x y : Fin G.V) : Nat :=
  ((G.pathsOfLen k x y).filter G.isRising).length

/-- Number of falling paths of length `k` from `x` to `y`. -/
def FinLabeledDigraph.numFalling (G : FinLabeledDigraph) (k : Nat) (x y : Fin G.V) : Nat :=
  ((G.pathsOfLen k x y).filter G.isFalling).length

/-- **Balanced condition** (Ehrenborg–Readdy, Theorem 4.1(i) / Definition 4.2):
    For every pair of vertices `x, y` and every `k ≥ 1`, the number of rising paths from `x` to `y`
    of length `k` equals the number of falling paths from `x` to `y` of length `k`. -/
def FinLabeledDigraph.IsBalanced (G : FinLabeledDigraph) : Prop :=
  ∀ (x y : Fin G.V) (k : Nat), G.numRising k x y = G.numFalling k x y

/-- **Boundedness**: `G` has a unique source `s` and a unique sink `t` with `s ≠ t`,
    meaning every vertex `v ≠ s` has a directed path from `s`, every vertex `v ≠ t` has a
    directed path to `t`, `s` has no incoming edges, and `t` has no outgoing edges. -/
def FinLabeledDigraph.IsBounded (G : FinLabeledDigraph) (s t : Fin G.V) : Prop :=
  s ≠ t ∧
  (∀ e : Fin G.E, G.head e ≠ s) ∧
  (∀ e : Fin G.E, G.tail e ≠ t) ∧
  (∀ v : Fin G.V, v = s ∨ ∃ p, G.IsPath s v p) ∧
  (∀ v : Fin G.V, v = t ∨ ∃ p, G.IsPath v t p)

/-- Coefficient of an `ab`-word `u` in the **ab**-index `Ψ([s, t]) = ∑_p u(p)` of an acyclic
    digraph `G` (every path of word `u` has length `u.length + 1`, so summing over all paths of
    length `u.length + 1` captures EVERY path with descent word `u`!). -/
def FinLabeledDigraph.abIndexCoeff (G : FinLabeledDigraph) (s t : Fin G.V) (u : List AB) : Int :=
  Int.ofNat (((G.pathsOfLen (u.length + 1) s t).filter (fun p => decide (G.descentWord p = u))).length)

/-- Sanity lemma: every path `p` with `G.descentWord p = u` has `p.length = u.length + 1` (for `p ≠ []`). -/
theorem descentWord_length (G : FinLabeledDigraph) :
    ∀ p : List (Fin G.E), p ≠ [] → (G.descentWord p).length + 1 = p.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: e₂ :: rest, _ => by
    simp only [FinLabeledDigraph.descentWord, List.length_cons]
    have ih := descentWord_length G (e₂ :: rest) (by simp)
    simp only [List.length_cons] at ih
    omega

/-! ## Section 3: The 8-Vertex, 12-Edge Counterexample `G_B3` (Boolean Lattice `B_3`) -/

/-- The 12 labeled edges of `G_B3` (Hasse diagram of the 3-dimensional Boolean lattice `B_3`):
    `(tail, head, label)`. -/
def b3Edges : Fin 12 → Fin 8 × Fin 8 × Nat
  | ⟨0, _⟩  => (⟨0, by omega⟩, ⟨1, by omega⟩, 1)
  | ⟨1, _⟩  => (⟨0, by omega⟩, ⟨2, by omega⟩, 7)
  | ⟨2, _⟩  => (⟨0, by omega⟩, ⟨3, by omega⟩, 12)
  | ⟨3, _⟩  => (⟨1, by omega⟩, ⟨4, by omega⟩, 2)
  | ⟨4, _⟩  => (⟨1, by omega⟩, ⟨5, by omega⟩, 8)
  | ⟨5, _⟩  => (⟨2, by omega⟩, ⟨4, by omega⟩, 5)
  | ⟨6, _⟩  => (⟨2, by omega⟩, ⟨6, by omega⟩, 9)
  | ⟨7, _⟩  => (⟨3, by omega⟩, ⟨5, by omega⟩, 10)
  | ⟨8, _⟩  => (⟨3, by omega⟩, ⟨6, by omega⟩, 3)
  | ⟨9, _⟩  => (⟨4, by omega⟩, ⟨7, by omega⟩, 4)
  | ⟨10, _⟩ => (⟨5, by omega⟩, ⟨7, by omega⟩, 6)
  | ⟨11, _⟩ => (⟨6, by omega⟩, ⟨7, by omega⟩, 11)

/-- The counterexample digraph `G_B3`. -/
def G_B3 : FinLabeledDigraph where
  V := 8
  E := 12
  tail e := (b3Edges e).1
  head e := (b3Edges e).2.1
  label e := (b3Edges e).2.2

/-- Strict rank function witnessing that `G_B3` is acyclic (and graded of rank 3). -/
def b3Rank : Fin 8 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 3

/-- Every edge of `G_B3` increases `b3Rank` by exactly `1` (so `G_B3` is graded of rank 3 and acyclic). -/
theorem G_B3_graded : ∀ e : Fin 12, b3Rank (G_B3.head e) = b3Rank (G_B3.tail e) + 1 := by
  decide

theorem G_B3_acyclic : G_B3.IsAcyclic := by
  refine ⟨b3Rank, fun e => ?_⟩
  have h := G_B3_graded e
  omega

theorem G_B3_simple : G_B3.IsSimple := by
  unfold FinLabeledDigraph.IsSimple
  decide

theorem G_B3_distinct_labels : G_B3.HasDistinctLabels := by
  unfold FinLabeledDigraph.HasDistinctLabels
  decide

/-- Every directed path in `G_B3` from `x` to `y` has length `b3Rank y - b3Rank x ≤ 3`. -/
theorem G_B3_path_rank : ∀ (p : List (Fin 12)) (x y : Fin 8),
    G_B3.IsPath x y p → b3Rank y = b3Rank x + p.length := by
  intro p
  induction p with
  | nil => intro x y h; exact False.elim h
  | cons e rest ih =>
    cases rest with
    | nil =>
      intro x y ⟨ht, hh⟩
      have hg := G_B3_graded e
      rw [ht, hh] at hg
      exact hg
    | cons e' rest' =>
      intro x y ⟨ht, hconn, hrest⟩
      have hg := G_B3_graded e
      rw [ht, hconn] at hg
      have hih := ih (G_B3.tail e') y hrest
      simp only [List.length_cons] at hih ⊢
      omega

theorem b3Rank_le_three : ∀ v : Fin 8, b3Rank v ≤ 3 := by decide

/-- No path in `G_B3` can have length `≥ 4`. -/
theorem G_B3_pathsOfLen_ge4 (x y : Fin 8) (k : Nat) (hk : 4 ≤ k) :
    G_B3.pathsOfLen k x y = [] := by
  cases h : G_B3.pathsOfLen k x y with
  | nil => rfl
  | cons p ps =>
    have hmem : p ∈ G_B3.pathsOfLen k x y := by rw [h]; exact List.mem_cons_self _ _
    rw [mem_pathsOfLen_iff] at hmem
    have hrank := G_B3_path_rank p x y hmem.2
    have hle := b3Rank_le_three y
    omega

/-- `G_B3` is bounded with unique source `0` and unique sink `7`. -/
theorem G_B3_bounded : G_B3.IsBounded ⟨0, by decide⟩ ⟨7, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro v
    obtain ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, hv⟩ := v
    · exact Or.inl rfl
    · exact Or.inr ⟨[⟨0, by decide⟩], rfl, rfl⟩
    · exact Or.inr ⟨[⟨1, by decide⟩], rfl, rfl⟩
    · exact Or.inr ⟨[⟨2, by decide⟩], rfl, rfl⟩
    · exact Or.inr ⟨[⟨0, by decide⟩, ⟨3, by decide⟩], rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨[⟨0, by decide⟩, ⟨4, by decide⟩], rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨[⟨1, by decide⟩, ⟨6, by decide⟩], rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩], rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change _ < 8 at hv; omega
  · intro v
    obtain ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, hv⟩ := v
    · exact Or.inr ⟨[⟨0, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩], rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨[⟨3, by decide⟩, ⟨9, by decide⟩], rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨[⟨5, by decide⟩, ⟨9, by decide⟩], rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨[⟨7, by decide⟩, ⟨10, by decide⟩], rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨[⟨9, by decide⟩], rfl, rfl⟩
    · exact Or.inr ⟨[⟨10, by decide⟩], rfl, rfl⟩
    · exact Or.inr ⟨[⟨11, by decide⟩], rfl, rfl⟩
    · exact Or.inl rfl
    · change _ < 8 at hv; omega

/-- `G_B3` is **balanced** on every interval `[x, y]` and every length `k`! -/
theorem G_B3_balanced : G_B3.IsBalanced := by
  intro x y k
  match k with
  | 0 => rfl
  | 1 =>
    have h : ∀ x y : Fin 8, G_B3.numRising 1 x y = G_B3.numFalling 1 x y := by decide
    exact h x y
  | 2 =>
    have h : ∀ x y : Fin 8, G_B3.numRising 2 x y = G_B3.numFalling 2 x y := by decide
    exact h x y
  | 3 =>
    have h : ∀ x y : Fin 8, G_B3.numRising 3 x y = G_B3.numFalling 3 x y := by decide
    exact h x y
  | k' + 4 =>
    unfold FinLabeledDigraph.numRising FinLabeledDigraph.numFalling
    rw [G_B3_pathsOfLen_ge4 x y (k' + 4) (by omega)]
    rfl

/-- Exact **ab**-index of `G_B3`:
    `Ψ(G_B3) = 2·aa + 1·ab + 1·ba + 2·bb = 2·c² - d`. -/
theorem G_B3_abIndex_aa : G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ [AB.a, AB.a] = 2 := by
  decide

theorem G_B3_abIndex_ab : G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ [AB.a, AB.b] = 1 := by
  decide

theorem G_B3_abIndex_ba : G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ [AB.b, AB.a] = 1 := by
  decide

theorem G_B3_abIndex_bb : G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ [AB.b, AB.b] = 2 := by
  decide

/-- The explicit cd-index `2·c² - d` matches `G_B3`'s ab-index on EVERY `ab`-word `u`! -/
def psi_G_B3 : CDPoly := [([CD.c, CD.c], 2), ([CD.d], -1)]

theorem G_B3_has_cdIndex_2c2_sub_d :
    ∀ u : List AB, cdPolyToAB psi_G_B3 u = G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ u := by
  intro u
  match u with
  | [AB.a, AB.a] => decide
  | [AB.a, AB.b] => decide
  | [AB.b, AB.a] => decide
  | [AB.b, AB.b] => decide
  | [] =>
    have h0 : G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ [] = 0 := by decide
    rw [h0]; rfl
  | [AB.a] =>
    have h1 : G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ [AB.a] = 0 := by decide
    rw [h1]; rfl
  | [AB.b] =>
    have h1 : G_B3.abIndexCoeff ⟨0, by decide⟩ ⟨7, by decide⟩ [AB.b] = 0 := by decide
    rw [h1]; rfl
  | x :: y :: z :: rest =>
    have hge4 : 4 ≤ (x :: y :: z :: rest).length + 1 := by simp
    unfold FinLabeledDigraph.abIndexCoeff
    rw [G_B3_pathsOfLen_ge4 _ _ _ hge4]
    have hne1 : cdWordDeg [CD.c, CD.c] ≠ (x :: y :: z :: rest).length := by simp [cdWordDeg]
    have hne2 : cdWordDeg [CD.d] ≠ (x :: y :: z :: rest).length := by simp [cdWordDeg]
    simp only [psi_G_B3, cdPolyToAB, List.foldl_cons, List.foldl_nil,
      cdExpandCoeff_eq_zero_of_deg_ne _ _ hne1, cdExpandCoeff_eq_zero_of_deg_ne _ _ hne2]
    rfl

/-! ## Section 4: Main Disproof Theorem -/

/-- **COMPLETE DISPROOF OF EHRENBORG–READDY'S CONJECTURE (arXiv:1304.1169 / Ann. Comb. 2020):**
    There exists a finite, simple, graded, acyclic, bounded labeled digraph `G` with a
    balanced injective linear edge labeling (so `<` and `≤` coincide) such that:
    1. `G` has a valid **cd**-index (`2·c² - d`), and
    2. **NO** non-negative **cd**-polynomial has **ab**-expansion equal to `Ψ(G)`
       (in fact, EVERY **cd**-polynomial representing `Ψ(G)` has coefficient `-1 < 0` on `d`). -/
theorem disproof_ehrenborg_readdy_2013_conjecture :
    ∃ (G : FinLabeledDigraph) (s t : Fin G.V),
      G.IsAcyclic ∧
      G.IsSimple ∧
      G.HasDistinctLabels ∧
      G.IsBounded s t ∧
      G.IsBalanced ∧
      (∃ P : CDPoly, ∀ u : List AB, cdPolyToAB P u = G.abIndexCoeff s t u) ∧
      (∀ P : CDPoly, (∀ u : List AB, cdPolyToAB P u = G.abIndexCoeff s t u) →
        cdPolyCoeff P [CD.d] = -1 ∧ ¬ CDPolyNonneg P) := by
  refine ⟨G_B3, ⟨0, by decide⟩, ⟨7, by decide⟩,
    G_B3_acyclic, G_B3_simple, G_B3_distinct_labels, G_B3_bounded, G_B3_balanced,
    ⟨psi_G_B3, G_B3_has_cdIndex_2c2_sub_d⟩, ?_⟩
  intro P hP
  have hd : cdPolyCoeff P [CD.d] = -1 := by
    rw [cdPolyCoeff_d_eq_ab_sub_aa P, hP [AB.a, AB.b], hP [AB.a, AB.a],
        G_B3_abIndex_ab, G_B3_abIndex_aa]
    rfl
  refine ⟨hd, ?_⟩
  intro hnonneg
  have hge := hnonneg [CD.d]
  rw [hd] at hge
  omega

#print axioms disproof_ehrenborg_readdy_2013_conjecture

end Disproof1304_1169
