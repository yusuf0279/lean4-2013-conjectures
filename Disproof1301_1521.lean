/-!
# Complete Formal Disproof of Mazzuoccolo's 2013/2014 Conjecture 2 on the Excessive `[4]`-Index of Graphs

**Reference:** Giuseppe Mazzuoccolo, *On the excessive `[m]`-index of a tree*,
`arXiv:1301.1521` (January 2013), published in *Discrete Applied Mathematics* 162 (2014),
pp. 264–270.

**Conjecture 2 (Section "Final remarks and conjectures"):**
Let `G` be a `[4]`-coverable simple connected finite graph. Then
$$\chi'_{[4]}(G) = \max\{\chi'(G),\; \lceil |E(G)| / 4 \rceil,\; s^1(G),\; \lceil s^2(G) / 2 \rceil,\; \lceil s^3(G) / 3 \rceil\},$$
where for each `t ∈ {1, 2, 3}`, `s^t(G)` is the maximum cardinality of a `t`-splitting set
of `G` (a subgraph `S` of `G` that contains a `(t+1)`-matching, none of whose `(t+1)`-matchings
can be extended to a `[4]`-matching of `G`), or `0` if no `t`-splitting set exists.

**Complete Disproof:**
We exhibit a simple connected 9-vertex, 20-edge graph `G_Maz` on `Fin 9` with edge set:
```
(0,1), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8),
(1,2), (1,5), (1,6), (1,7),
(2,3), (2,5),
(3,6), (3,7),
(4,6),
(5,6), (5,7),
(6,7),
(7,8).
```
We formally prove in pure Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only):
1. `G_Maz` is a simple, connected, `[4]`-coverable graph with `|E(G_Maz)| = 20`, so `⌈|E|/4⌉ = 5 ≤ 7`.
2. `χ'(G_Maz) ≤ 7` (explicit proper 7-edge-coloring; in fact `χ'(G_Maz) = Δ(G_Maz) = 7`).
3. `s^1(G_Maz) ≤ 7`: every `1`-splitting set `S` satisfies `|S| ≤ 7`, proved via an explicit
   cover of `E(G_Maz)` by 7 subsets `C1..C7` in each of which every pair of distinct edges
   extends to a `[4]`-matching of `G_Maz`.
4. `⌈s^2(G_Maz) / 2⌉ ≤ 7` (i.e., `s^2(G_Maz) ≤ 14`): every `2`-splitting set `S` satisfies
   `|S| ≤ 14`, proved via 3 pairwise edge-disjoint `[4]`-matchings `disjM1, disjM2, disjM3`
   (each contributing at most `2` edges to `S`, plus at most `8` remaining edges).
5. `s^3(G_Maz) = 0`: no `3`-splitting set exists for `m = 4`, because every `[4]`-matching of a
   subgraph is already a `[4]`-matching of `G_Maz` and therefore extends to itself.
6. `χ'_{[4]}(G_Maz) = 8`:
   - `χ'_{[4]}(G_Maz) ≤ 8` via an explicit cover by 8 `[4]`-matchings.
   - `χ'_{[4]}(G_Maz) ≥ 8` via an explicit integer weight function `dualW : Edge 9 → Nat`
     assigning weight `2` to the triangle `{(0,6), (0,7), (6,7)}`, weight `1` to the 9 edges
     between `{0,6,7}` and `{1,3,5}`, and `0` elsewhere: `∑_{e ∈ E} dualW e = 15`, while
     every `[4]`-matching `M` of `G_Maz` satisfies `∑_{e ∈ M} dualW e ≤ 2` (by a direct
     pigeonhole inequality `dualW e + n48 e ≤ nA e` summed over the 8 distinct matched vertices
     in `Fin 9`), forcing `2 * k ≥ 15`, i.e., `k ≥ 8`.

Hence `χ'_{[4]}(G_Maz) = 8 > 7 ≥ max(χ'(G_Maz), ⌈|E|/4⌉, s^1(G_Maz), ⌈s^2(G_Maz)/2⌉, ⌈s^3(G_Maz)/3⌉)`,
completely refuting Mazzuoccolo's Conjecture 2.
-/

namespace Disproof1301_1521

/-! ## Section 1: Finite Simple Graphs, Matchings, Edge Colorings, and `t`-Splitting Sets -/

/-- An undirected edge on `Fin n`, represented canonically with `u.val < v.val`. -/
structure Edge (n : Nat) where
  u : Fin n
  v : Fin n
  lt : u.val < v.val
  deriving DecidableEq

/-- Two edges are vertex-disjoint iff they share no endpoint. -/
def Edge.disjoint {n : Nat} (e1 e2 : Edge n) : Prop :=
  e1.u ≠ e2.u ∧ e1.u ≠ e2.v ∧ e1.v ≠ e2.u ∧ e1.v ≠ e2.v

def Edge.disjointB {n : Nat} (e1 e2 : Edge n) : Bool :=
  (e1.u != e2.u) && (e1.u != e2.v) && (e1.v != e2.u) && (e1.v != e2.v)

theorem Edge.disjointB_iff {n : Nat} (e1 e2 : Edge n) :
    e1.disjointB e2 = true ↔ e1.disjoint e2 := by
  unfold Edge.disjointB Edge.disjoint
  simp only [Bool.and_eq_true, bne_iff_ne, and_assoc]

/-- Boolean membership helper using `DecidableEq`. -/
def memB {α : Type} [DecidableEq α] (x : α) (L : List α) : Bool :=
  L.any (fun y => decide (x = y))

theorem memB_iff {α : Type} [DecidableEq α] (x : α) (L : List α) :
    memB x L = true ↔ x ∈ L := by
  unfold memB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [decide_eq_true_eq] at hxy
    exact hxy ▸ hy
  · intro hx
    exact ⟨x, hx, decide_eq_true rfl⟩

/-- Boolean pairwise check. -/
def pairwiseB {α : Type} (R : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (R a) && pairwiseB R as

theorem pairwiseB_imp {α : Type} {R : α → α → Bool} {P : α → α → Prop}
    (hRP : ∀ a b, R a b = true → P a b) :
    ∀ L : List α, pairwiseB R L = true → L.Pairwise P
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    unfold pairwiseB at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun b hb => hRP a b (h.1 b hb)) (pairwiseB_imp hRP as h.2)

/-- A finite simple graph given by a duplicate-free list of canonical edges on `Fin n`. -/
structure Graph (n : Nat) where
  edges : List (Edge n)
  nodup : edges.Nodup

/-- Vertex adjacency in `G`. -/
def Graph.adj {n : Nat} (G : Graph n) (x y : Fin n) : Prop :=
  ∃ e ∈ G.edges, (e.u = x ∧ e.v = y) ∨ (e.u = y ∧ e.v = x)

/-- Reachability (reflexive-transitive closure of adjacency). -/
inductive Reachable {n : Nat} (G : Graph n) : Fin n → Fin n → Prop
  | refl (x : Fin n) : Reachable G x x
  | step {x y z : Fin n} : G.adj x y → Reachable G y z → Reachable G x z

/-- `G` is connected iff every pair of vertices is mutually reachable. -/
def Graph.Connected {n : Nat} (G : Graph n) : Prop :=
  ∀ x y : Fin n, Reachable G x y

/-- A list of edges `M` is an `[m]`-matching of `G` iff `M.length = m`, every edge of `M`
    lies in `G.edges`, and every pair of distinct entries in `M` is vertex-disjoint. -/
def IsMatchingOfSize {n : Nat} (G : Graph n) (m : Nat) (M : List (Edge n)) : Prop :=
  M.length = m ∧
  (∀ e ∈ M, e ∈ G.edges) ∧
  M.Pairwise Edge.disjoint

/-- List inclusion by membership. -/
def SubList {α : Type} (L S : List α) : Prop :=
  ∀ x ∈ L, x ∈ S

/-- A matching `M0` is extendable to an `[m]`-matching of `G` iff there exists an
    `[m]`-matching `M` of `G` containing every edge of `M0`. -/
def ExtendableTo {n : Nat} (G : Graph n) (m : Nat) (M0 : List (Edge n)) : Prop :=
  ∃ M : List (Edge n), IsMatchingOfSize G m M ∧ SubList M0 M

/-- `G` is `[m]`-coverable iff every edge of `G` belongs to some `[m]`-matching of `G`. -/
def IsMCoverable {n : Nat} (G : Graph n) (m : Nat) : Prop :=
  ∀ e ∈ G.edges, ∃ M : List (Edge n), IsMatchingOfSize G m M ∧ e ∈ M

/-- `HasMCover G m k` holds iff `G.edges` can be covered by at most `k` `[m]`-matchings of `G`.
    Equivalently, `χ'_[m](G) ≤ k`. -/
def HasMCover {n : Nat} (G : Graph n) (m k : Nat) : Prop :=
  ∃ Ms : List (List (Edge n)),
    Ms.length ≤ k ∧
    (∀ M ∈ Ms, IsMatchingOfSize G m M) ∧
    (∀ e ∈ G.edges, ∃ M ∈ Ms, e ∈ M)

/-- `ProperEdgeColorable G k` holds iff `G.edges` admits a proper edge-coloring with `k` colors
    (equivalently, `χ'(G) ≤ k`). -/
def ProperEdgeColorable {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∃ c : Edge n → Fin k,
    ∀ e1 ∈ G.edges, ∀ e2 ∈ G.edges, e1 ≠ e2 → c e1 = c e2 → e1.disjoint e2

/-- A duplicate-free edge subset `S ⊆ G.edges` is a `t`-splitting set of `G` (for matching size `m`)
    iff:
    (i)  no `(t + 1)`-matching contained in `S` is extendable to an `[m]`-matching of `G`;
    (ii) `S` contains at least one `(t + 1)`-matching.
    This matches Mazzuoccolo (`arXiv:1301.1521`, Section "Final remarks and conjectures") verbatim. -/
def IsTSplittingSet {n : Nat} (G : Graph n) (m t : Nat) (S : List (Edge n)) : Prop :=
  S.Nodup ∧
  SubList S G.edges ∧
  (∀ M0 : List (Edge n), IsMatchingOfSize G (t + 1) M0 → SubList M0 S → ¬ ExtendableTo G m M0) ∧
  (∃ M0 : List (Edge n), IsMatchingOfSize G (t + 1) M0 ∧ SubList M0 S)

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-! ## Section 2: General Helper Lemmas for Counting and Weighting on Duplicate-Free Lists -/

/-- Count of elements of `S` satisfying predicate `p`. -/
def countP {α : Type} (p : α → Bool) (S : List α) : Nat :=
  (S.filter p).length

theorem countP_cons {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    countP p (x :: xs) = (if p x then 1 else 0) + countP p xs := by
  unfold countP
  cases hp : p x <;> simp [List.filter, hp] <;> omega

theorem countP_nil {α : Type} (p : α → Bool) : countP p [] = 0 := rfl

theorem length_eq_countP_add_countP_not {α : Type} (p : α → Bool) (S : List α) :
    S.length = countP p S + countP (fun x => !p x) S := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    unfold countP at ih ⊢
    cases hx : p x <;> simp [List.filter, hx] <;> omega

/-- Standard pigeonhole lemma: if `A` has no duplicates and `A ⊆ B`, then `A.length ≤ B.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
    have ha : a ∈ B := hsub a (List.mem_cons_self _ _)
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : a ∉ as := (List.nodup_cons.mp hnd).1
    have hpos : 0 < B.length := List.length_pos_of_mem ha
    have heq : (B.erase a).length = B.length - 1 := List.length_erase_of_mem ha
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hxB : x ∈ B := hsub x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hxB
    have ih := nodup_length_le_of_subset hnd_as hsub'
    simp only [List.length_cons]
    omega

theorem countP_le_of_nodup_subset {α : Type} [DecidableEq α] (p : α → Bool)
    (S U : List α) (hnd : S.Nodup) (hsub : ∀ x ∈ S, p x = true → x ∈ U) :
    countP p S ≤ U.length := by
  have hndf : (S.filter p).Nodup := hnd.filter p
  have hsubf : ∀ x ∈ S.filter p, x ∈ U := by
    intro x hx
    rw [List.mem_filter] at hx
    exact hsub x hx.1 hx.2
  exact nodup_length_le_of_subset hndf hsubf

/-- If a `Nodup` list `S` contains no two distinct elements from `C`, then `countP (memB · C) S ≤ 1`. -/
theorem countP_le_one_of_no_pair {α : Type} [DecidableEq α] (C S : List α) (hnd : S.Nodup)
    (hnopair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∈ C → y ∈ C → False) :
    countP (fun x => memB x C) S ≤ 1 := by
  unfold countP
  have hndf : (S.filter (fun x => memB x C)).Nodup := hnd.filter _
  match hf : S.filter (fun x => memB x C) with
  | [] => exact Nat.zero_le 1
  | [_] => exact Nat.le_refl 1
  | x :: y :: rest =>
    exfalso
    rw [hf] at hndf
    have hxy : x ≠ y := fun h => (List.nodup_cons.mp hndf).1 (h ▸ List.mem_cons_self _ _)
    have hx : x ∈ S.filter (fun z => memB z C) := hf ▸ List.mem_cons_self _ _
    have hy : y ∈ S.filter (fun z => memB z C) := hf ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    rw [List.mem_filter] at hx hy
    exact hnopair x hx.1 y hy.1 hxy ((memB_iff x C).mp hx.2) ((memB_iff y C).mp hy.2)

/-- If a `Nodup` list `S` contains no three pairwise distinct elements from `C`, then `countP (memB · C) S ≤ 2`. -/
theorem countP_le_two_of_no_triple {α : Type} [DecidableEq α] (C S : List α) (hnd : S.Nodup)
    (hnotriple : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      x ∈ C → y ∈ C → z ∈ C → False) :
    countP (fun x => memB x C) S ≤ 2 := by
  unfold countP
  have hndf : (S.filter (fun x => memB x C)).Nodup := hnd.filter _
  match hf : S.filter (fun x => memB x C) with
  | [] => exact Nat.zero_le 2
  | [_] => exact Nat.le_succ 1
  | [_, _] => exact Nat.le_refl 2
  | x :: y :: z :: rest =>
    exfalso
    rw [hf] at hndf
    have hnd1 := List.nodup_cons.mp hndf
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hxy : x ≠ y := fun h => hnd1.1 (h ▸ List.mem_cons_self _ _)
    have hxz : x ≠ z := fun h => hnd1.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have hyz : y ≠ z := fun h => hnd2.1 (h ▸ List.mem_cons_self _ _)
    have hx : x ∈ S.filter (fun w => memB w C) := hf ▸ List.mem_cons_self _ _
    have hy : y ∈ S.filter (fun w => memB w C) := hf ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _)
    have hz : z ∈ S.filter (fun w => memB w C) := hf ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    rw [List.mem_filter] at hx hy hz
    exact hnotriple x hx.1 y hy.1 z hz.1 hxy hxz hyz
      ((memB_iff x C).mp hx.2) ((memB_iff y C).mp hy.2) ((memB_iff z C).mp hz.2)

theorem foldl_add_shift : ∀ (L : List Nat) (acc : Nat),
    L.foldl (· + ·) acc = acc + L.foldl (· + ·) 0
  | [], acc => by simp
  | a :: as, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift as (acc + a), foldl_add_shift as a]
    omega

/-- Union bound for `countP` over a list of covering sets `Cs`: if every element of `S`
    belongs to some `C ∈ Cs`, then `S.length ≤ ∑_{C ∈ Cs} countP (memB · C) S`. -/
theorem length_le_sum_countP {α : Type} [DecidableEq α] (Cs : List (List α)) (S : List α)
    (hcov : ∀ x ∈ S, ∃ C ∈ Cs, x ∈ C) :
    S.length ≤ (Cs.map (fun C => countP (fun x => memB x C) S)).foldl (· + ·) 0 := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hcov_xs : ∀ y ∈ xs, ∃ C ∈ Cs, y ∈ C := fun y hy => hcov y (List.mem_cons_of_mem x hy)
    have hih := ih hcov_xs
    obtain ⟨C0, hC0_mem, hxC0⟩ := hcov x (List.mem_cons_self _ _)
    have hstep : ∀ (Ds : List (List α)),
        (C0 ∈ Ds →
          (Ds.map (fun C => countP (fun y => memB y C) xs)).foldl (· + ·) 0 + 1 ≤
          (Ds.map (fun C => countP (fun y => memB y C) (x :: xs))).foldl (· + ·) 0) ∧
        ((Ds.map (fun C => countP (fun y => memB y C) xs)).foldl (· + ·) 0 ≤
          (Ds.map (fun C => countP (fun y => memB y C) (x :: xs))).foldl (· + ·) 0) := by
      intro Ds
      induction Ds with
      | nil =>
        constructor
        · intro h; cases h
        · exact Nat.le_refl _
      | cons D ds ihd =>
        simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift (ds.map _) (countP _ xs), foldl_add_shift (ds.map _) (countP _ (x :: xs))]
        have hD_le : countP (fun y => memB y D) xs ≤ countP (fun y => memB y D) (x :: xs) := by
          unfold countP
          cases h : memB x D
          · simp [List.filter, h]
          · simp [List.filter, h]
        constructor
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hinc : countP (fun y => memB y C0) (x :: xs) = countP (fun y => memB y C0) xs + 1 := by
              unfold countP
              have ht : memB x C0 = true := (memB_iff x C0).mpr hxC0
              simp [List.filter, ht]
            have htail := ihd.2
            omega
          · have htail := ihd.1 hmem'
            omega
        · have htail := ihd.2
          omega
    have hgt := (hstep Cs).1 hC0_mem
    simp only [List.length_cons]
    omega

/-- Weight sum over a list of edges. -/
def sumWeight {n : Nat} (w : Edge n → Nat) (L : List (Edge n)) : Nat :=
  (L.map w).foldl (· + ·) 0

theorem sumWeight_cons {n : Nat} (w : Edge n → Nat) (e : Edge n) (L : List (Edge n)) :
    sumWeight w (e :: L) = w e + sumWeight w L := by
  unfold sumWeight
  simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (L.map w) (w e)

theorem sumWeight_erase_add {n : Nat} (w : Edge n → Nat) (e : Edge n) :
    ∀ (M : List (Edge n)), e ∈ M → w e + sumWeight w (M.erase e) = sumWeight w M
  | [], h => by cases h
  | a :: as, h => by
    by_cases heq : a = e
    · subst heq
      simp only [List.erase_cons_head, sumWeight_cons]
    · have heas : e ∈ as := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl heq
        · exact h'
      have hneB : ¬ (a == e) = true := by
        rw [beq_eq_false_iff_ne.mpr heq]; decide
      rw [List.erase_cons_tail hneB, sumWeight_cons, sumWeight_cons]
      have ih := sumWeight_erase_add w e as heas
      omega

theorem sumWeight_le_of_nodup_subset {n : Nat} (w : Edge n → Nat) :
    ∀ (L M : List (Edge n)), L.Nodup → (∀ e ∈ L, e ∈ M) → sumWeight w L ≤ sumWeight w M
  | [], _, _, _ => Nat.zero_le _
  | e :: es, M, hnd, hsub => by
    rw [sumWeight_cons]
    have heM : e ∈ M := hsub e (List.mem_cons_self _ _)
    have hnd_es : es.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : e ∉ es := (List.nodup_cons.mp hnd).1
    have hsub_es : ∀ x ∈ es, x ∈ M.erase e := by
      intro x hx
      have hxM := hsub x (List.mem_cons_of_mem e hx)
      have hne : x ≠ e := fun h => hnot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hxM
    have htail := sumWeight_le_of_nodup_subset w es (M.erase e) hnd_es hsub_es
    have herase := sumWeight_erase_add w e M heM
    omega

theorem sumWeight_filter_split {n : Nat} (w : Edge n → Nat) (p : Edge n → Bool) :
    ∀ (E : List (Edge n)),
      sumWeight w E = sumWeight w (E.filter p) + sumWeight w (E.filter (fun e => !p e))
  | [] => rfl
  | e :: es => by
    have ih := sumWeight_filter_split w p es
    cases hp : p e
    · simp only [List.filter, hp, Bool.not_false, sumWeight_cons]; omega
    · simp only [List.filter, hp, Bool.not_true, sumWeight_cons]; omega

/-- General LP-dual lower bound for edge covers by `[m]`-matchings:
    if every `[m]`-matching of `G` has weight `≤ B`, and `G.edges` is covered by `Ms`,
    then `sumWeight w G.edges ≤ B * Ms.length`. -/
theorem sumWeight_le_of_cover {n : Nat} (G : Graph n) (m B : Nat) (w : Edge n → Nat)
    (hB : ∀ M : List (Edge n), IsMatchingOfSize G m M → sumWeight w M ≤ B)
    (Ms : List (List (Edge n)))
    (hMs : ∀ M ∈ Ms, IsMatchingOfSize G m M)
    (hcov : ∀ e ∈ G.edges, ∃ M ∈ Ms, e ∈ M) :
    sumWeight w G.edges ≤ B * Ms.length := by
  have hdouble : ∀ (Ns : List (List (Edge n))) (E : List (Edge n)),
      E.Nodup → (∀ e ∈ E, ∃ M ∈ Ns, e ∈ M) →
      sumWeight w E ≤ (Ns.map (fun M => sumWeight w M)).foldl (· + ·) 0 := by
    intro Ns
    induction Ns with
    | nil =>
      intro E _ hc
      cases E with
      | nil => exact Nat.le_refl 0
      | cons e _ =>
        obtain ⟨M, hM, _⟩ := hc e (List.mem_cons_self _ _)
        cases hM
    | cons M ms ih =>
      intro E hnd hc
      let E1 := E.filter (fun e => memB e M)
      let E2 := E.filter (fun e => !memB e M)
      have hsplit : sumWeight w E = sumWeight w E1 + sumWeight w E2 :=
        sumWeight_filter_split w (fun e => memB e M) E
      have hE1_le : sumWeight w E1 ≤ sumWeight w M :=
        sumWeight_le_of_nodup_subset w E1 M (hnd.filter _)
          (fun e he => (memB_iff e M).mp (List.mem_filter.mp he).2)
      have hE2_cov : ∀ e ∈ E2, ∃ N ∈ ms, e ∈ N := by
        intro e he
        rw [List.mem_filter] at he
        obtain ⟨N, hNmem, heN⟩ := hc e he.1
        rcases List.mem_cons.mp hNmem with hNM | hN'
        · have ht : memB e M = true := (memB_iff e M).mpr (hNM ▸ heN)
          have hf := he.2
          rw [ht] at hf
          exact Bool.noConfusion hf
        · exact ⟨N, hN', heN⟩
      have hE2_le := ih E2 (hnd.filter _) hE2_cov
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (ms.map _) (sumWeight w M)]
      omega
  have hsum_le : (Ms.map (fun M => sumWeight w M)).foldl (· + ·) 0 ≤ B * Ms.length := by
    clear hcov hdouble
    induction Ms with
    | nil => simp
    | cons M ms ih =>
      have hM := hB M (hMs M (List.mem_cons_self _ _))
      have hms := ih (fun N hN => hMs N (List.mem_cons_of_mem M hN))
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_shift (ms.map _) (sumWeight w M)]
      have hmul : B * (ms.length + 1) = B + B * ms.length := by
        rw [Nat.mul_succ, Nat.add_comm]
      omega
  exact Nat.le_trans (hdouble Ms G.edges G.nodup hcov) hsum_le

/-! ## Section 3: The 9-Vertex, 20-Edge Counterexample Graph `G_Maz` -/

/-- Helper constructor for canonical edges on `Fin 9`. -/
def mkE (u v : Nat) (hu : u < 9 := by decide) (hv : v < 9 := by decide)
    (hlt : u < v := by decide) : Edge 9 :=
  ⟨⟨u, hu⟩, ⟨v, hv⟩, hlt⟩

def e00 := mkE 0 1
def e01 := mkE 0 3
def e02 := mkE 0 4
def e03 := mkE 0 5
def e04 := mkE 0 6
def e05 := mkE 0 7
def e06 := mkE 0 8
def e07 := mkE 1 2
def e08 := mkE 1 5
def e09 := mkE 1 6
def e10 := mkE 1 7
def e11 := mkE 2 3
def e12 := mkE 2 5
def e13 := mkE 3 6
def e14 := mkE 3 7
def e15 := mkE 4 6
def e16 := mkE 5 6
def e17 := mkE 5 7
def e18 := mkE 6 7
def e19 := mkE 7 8

def mazEdges : List (Edge 9) :=
  [e00, e01, e02, e03, e04, e05, e06, e07, e08, e09,
   e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]

theorem mazEdges_nodup : mazEdges.Nodup := by decide

/-- The 9-vertex, 20-edge counterexample graph `G_Maz`. -/
def G_Maz : Graph 9 := ⟨mazEdges, mazEdges_nodup⟩

theorem G_Maz_edge_count : G_Maz.edges.length = 20 := by decide

theorem G_Maz_ceil_edges_div_4 : ceilDiv G_Maz.edges.length 4 = 5 := by decide

/-! ### Connectivity of `G_Maz` -/

theorem G_Maz_adj_0 (v : Fin 9) (hv : v.val ≠ 0 ∧ v.val ≠ 2) : G_Maz.adj ⟨0, by decide⟩ v := by
  match v with
  | ⟨0, _⟩ => exact absurd rfl hv.1
  | ⟨1, _⟩ => exact ⟨e00, by decide, Or.inl ⟨rfl, rfl⟩⟩
  | ⟨2, _⟩ => exact absurd rfl hv.2
  | ⟨3, _⟩ => exact ⟨e01, by decide, Or.inl ⟨rfl, rfl⟩⟩
  | ⟨4, _⟩ => exact ⟨e02, by decide, Or.inl ⟨rfl, rfl⟩⟩
  | ⟨5, _⟩ => exact ⟨e03, by decide, Or.inl ⟨rfl, rfl⟩⟩
  | ⟨6, _⟩ => exact ⟨e04, by decide, Or.inl ⟨rfl, rfl⟩⟩
  | ⟨7, _⟩ => exact ⟨e05, by decide, Or.inl ⟨rfl, rfl⟩⟩
  | ⟨8, _⟩ => exact ⟨e06, by decide, Or.inl ⟨rfl, rfl⟩⟩

theorem G_Maz_adj_symm {x y : Fin 9} (h : G_Maz.adj x y) : G_Maz.adj y x := by
  obtain ⟨e, he, hxy⟩ := h
  exact ⟨e, he, hxy.symm⟩

theorem G_Maz_reach_trans {x y z : Fin 9} (h1 : Reachable G_Maz x y) (h2 : Reachable G_Maz y z) :
    Reachable G_Maz x z := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

theorem G_Maz_reach_0 (x : Fin 9) : Reachable G_Maz x ⟨0, by decide⟩ := by
  match x with
  | ⟨0, _⟩ => exact Reachable.refl _
  | ⟨2, _⟩ =>
    have h21 : G_Maz.adj ⟨2, by decide⟩ ⟨1, by decide⟩ := ⟨e07, by decide, Or.inr ⟨rfl, rfl⟩⟩
    have h10 : G_Maz.adj ⟨1, by decide⟩ ⟨0, by decide⟩ := ⟨e00, by decide, Or.inr ⟨rfl, rfl⟩⟩
    exact Reachable.step h21 (Reachable.step h10 (Reachable.refl _))
  | ⟨1, _⟩ => exact Reachable.step (G_Maz_adj_symm (G_Maz_adj_0 ⟨1, by decide⟩ ⟨by decide, by decide⟩)) (Reachable.refl _)
  | ⟨3, _⟩ => exact Reachable.step (G_Maz_adj_symm (G_Maz_adj_0 ⟨3, by decide⟩ ⟨by decide, by decide⟩)) (Reachable.refl _)
  | ⟨4, _⟩ => exact Reachable.step (G_Maz_adj_symm (G_Maz_adj_0 ⟨4, by decide⟩ ⟨by decide, by decide⟩)) (Reachable.refl _)
  | ⟨5, _⟩ => exact Reachable.step (G_Maz_adj_symm (G_Maz_adj_0 ⟨5, by decide⟩ ⟨by decide, by decide⟩)) (Reachable.refl _)
  | ⟨6, _⟩ => exact Reachable.step (G_Maz_adj_symm (G_Maz_adj_0 ⟨6, by decide⟩ ⟨by decide, by decide⟩)) (Reachable.refl _)
  | ⟨7, _⟩ => exact Reachable.step (G_Maz_adj_symm (G_Maz_adj_0 ⟨7, by decide⟩ ⟨by decide, by decide⟩)) (Reachable.refl _)
  | ⟨8, _⟩ => exact Reachable.step (G_Maz_adj_symm (G_Maz_adj_0 ⟨8, by decide⟩ ⟨by decide, by decide⟩)) (Reachable.refl _)

theorem G_Maz_reach_from_0 (y : Fin 9) : Reachable G_Maz ⟨0, by decide⟩ y := by
  match y with
  | ⟨0, _⟩ => exact Reachable.refl _
  | ⟨2, _⟩ =>
    have h01 : G_Maz.adj ⟨0, by decide⟩ ⟨1, by decide⟩ := ⟨e00, by decide, Or.inl ⟨rfl, rfl⟩⟩
    have h12 : G_Maz.adj ⟨1, by decide⟩ ⟨2, by decide⟩ := ⟨e07, by decide, Or.inl ⟨rfl, rfl⟩⟩
    exact Reachable.step h01 (Reachable.step h12 (Reachable.refl _))
  | ⟨1, _⟩ => exact Reachable.step (G_Maz_adj_0 ⟨1, by decide⟩ ⟨by decide, by decide⟩) (Reachable.refl _)
  | ⟨3, _⟩ => exact Reachable.step (G_Maz_adj_0 ⟨3, by decide⟩ ⟨by decide, by decide⟩) (Reachable.refl _)
  | ⟨4, _⟩ => exact Reachable.step (G_Maz_adj_0 ⟨4, by decide⟩ ⟨by decide, by decide⟩) (Reachable.refl _)
  | ⟨5, _⟩ => exact Reachable.step (G_Maz_adj_0 ⟨5, by decide⟩ ⟨by decide, by decide⟩) (Reachable.refl _)
  | ⟨6, _⟩ => exact Reachable.step (G_Maz_adj_0 ⟨6, by decide⟩ ⟨by decide, by decide⟩) (Reachable.refl _)
  | ⟨7, _⟩ => exact Reachable.step (G_Maz_adj_0 ⟨7, by decide⟩ ⟨by decide, by decide⟩) (Reachable.refl _)
  | ⟨8, _⟩ => exact Reachable.step (G_Maz_adj_0 ⟨8, by decide⟩ ⟨by decide, by decide⟩) (Reachable.refl _)

theorem G_Maz_connected : G_Maz.Connected := fun x y =>
  G_Maz_reach_trans (G_Maz_reach_0 x) (G_Maz_reach_from_0 y)

/-! ## Section 4: `[4]`-Coverability and Exact Upper Bound `χ'_{[4]}(G_Maz) ≤ 8` -/

/-- Helper boolean check for a `[4]`-matching of `G_Maz`. -/
def is4MatchingB (M : List (Edge 9)) : Bool :=
  (M.length == 4) &&
  M.all (fun e => memB e mazEdges) &&
  pairwiseB Edge.disjointB M

theorem is4Matching_of_bool (M : List (Edge 9)) (h : is4MatchingB M = true) :
    IsMatchingOfSize G_Maz 4 M := by
  unfold is4MatchingB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · intro e he
    exact (memB_iff e mazEdges).mp (h.1.2 e he)
  · exact pairwiseB_imp (fun a b hab => (Edge.disjointB_iff a b).mp hab) M h.2

/-- Eight explicit `[4]`-matchings covering all 20 edges of `G_Maz`. -/
def covM1 : List (Edge 9) := [e04, e08, e11, e19] -- (0,6), (1,5), (2,3), (7,8)
def covM2 : List (Edge 9) := [e05, e08, e11, e15] -- (0,7), (1,5), (2,3), (4,6)
def covM3 : List (Edge 9) := [e02, e08, e11, e18] -- (0,4), (1,5), (2,3), (6,7)
def covM4 : List (Edge 9) := [e00, e11, e15, e17] -- (0,1), (2,3), (4,6), (5,7)
def covM5 : List (Edge 9) := [e03, e07, e13, e19] -- (0,5), (1,2), (3,6), (7,8)
def covM6 : List (Edge 9) := [e01, e07, e15, e17] -- (0,3), (1,2), (4,6), (5,7)
def covM7 : List (Edge 9) := [e02, e09, e12, e14] -- (0,4), (1,6), (2,5), (3,7)
def covM8 : List (Edge 9) := [e06, e10, e11, e16] -- (0,8), (1,7), (2,3), (5,6)

def cov8 : List (List (Edge 9)) := [covM1, covM2, covM3, covM4, covM5, covM6, covM7, covM8]

theorem cov8_validB :
    (cov8.all is4MatchingB && mazEdges.all (fun e => cov8.any (fun M => memB e M))) = true := by
  decide

theorem G_Maz_hasMCover_8 : HasMCover G_Maz 4 8 := by
  have hv := cov8_validB
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hv
  refine ⟨cov8, by decide, ?_, ?_⟩
  · intro M hM
    exact is4Matching_of_bool M (hv.1 M hM)
  · intro e he
    obtain ⟨M, hM, heM⟩ := hv.2 e he
    exact ⟨M, hM, (memB_iff e M).mp heM⟩

theorem G_Maz_is4Coverable : IsMCoverable G_Maz 4 := by
  obtain ⟨Ms, _, hMs, hcov⟩ := G_Maz_hasMCover_8
  intro e he
  obtain ⟨M, hM, heM⟩ := hcov e he
  exact ⟨M, hMs M hM, heM⟩

/-! ## Section 5: Proper 7-Edge-Coloring (`χ'(G_Maz) ≤ 7`) -/

/-- Explicit proper 7-edge-coloring of `G_Maz`:
    - color 0: `(0,1), (2,3), (4,6), (5,7)`
    - color 1: `(0,3), (1,2), (5,6), (7,8)`
    - color 2: `(0,4), (1,5), (3,6)`
    - color 3: `(0,5), (1,6), (3,7)`
    - color 4: `(0,6), (1,7), (2,5)`
    - color 5: `(0,7)`
    - color 6: `(0,8), (6,7)` -/
def color7 (e : Edge 9) : Fin 7 :=
  if e == e00 || e == e11 || e == e15 || e == e17 then ⟨0, by decide⟩
  else if e == e01 || e == e07 || e == e16 || e == e19 then ⟨1, by decide⟩
  else if e == e02 || e == e08 || e == e13 then ⟨2, by decide⟩
  else if e == e03 || e == e09 || e == e14 then ⟨3, by decide⟩
  else if e == e04 || e == e10 || e == e12 then ⟨4, by decide⟩
  else if e == e05 then ⟨5, by decide⟩
  else ⟨6, by decide⟩

theorem color7_properB :
    mazEdges.all (fun e1 => mazEdges.all (fun e2 =>
      (e1 == e2) || (color7 e1 != color7 e2) || e1.disjointB e2)) = true := by
  decide

theorem G_Maz_properEdgeColorable_7 : ProperEdgeColorable G_Maz 7 := by
  refine ⟨color7, ?_⟩
  intro e1 he1 e2 he2 hne hcol
  have h := color7_properB
  rw [List.all_eq_true] at h
  have h1 := h e1 he1
  rw [List.all_eq_true] at h1
  have h2 := h1 e2 he2
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
  rcases h2 with (heq | hnc) | hdisj
  · exact absurd heq hne
  · exact absurd hcol hnc
  · exact (Edge.disjointB_iff e1 e2).mp hdisj

/-! ## Section 6: Upper Bound `s^1(G_Maz) ≤ 7` -/

/-- Seven covering sets `C1..C7` of `G_Maz.edges`, in each of which EVERY pair of distinct
    edges extends to a `[4]`-matching of `G_Maz`. Hence any `1`-splitting set hits each `C_i`
    in at most 1 edge, proving `s^1(G_Maz) ≤ 7`. -/
def C1 : List (Edge 9) := [e04, e08, e11, e19]
def C2 : List (Edge 9) := [e05, e08, e11, e15]
def C3 : List (Edge 9) := [e02, e08, e11, e18]
def C4 : List (Edge 9) := [e00, e11, e15, e17]
def C5 : List (Edge 9) := [e03, e07, e13, e19]
def C6 : List (Edge 9) := [e01, e10, e16]
def C7 : List (Edge 9) := [e06, e09, e12, e14]

def C_all : List (List (Edge 9)) := [C1, C2, C3, C4, C5, C6, C7]

/-- Witness `[4]`-matchings for the 3 pairs in `C6` and for `C7` itself. -/
def witC6_a : List (Edge 9) := [e01, e10, e12, e15] -- (0,3), (1,7), (2,5), (4,6)
def witC6_b : List (Edge 9) := [e01, e07, e16, e19] -- (0,3), (1,2), (5,6), (7,8)
def witC6_c : List (Edge 9) := [e06, e10, e11, e16] -- (0,8), (1,7), (2,3), (5,6)
def witC7   : List (Edge 9) := [e06, e09, e12, e14] -- (0,8), (1,6), (2,5), (3,7)

def witS1 : List (List (Edge 9)) :=
  [covM1, covM2, covM3, covM4, covM5, witC6_a, witC6_b, witC6_c, witC7]

theorem s1_certB :
    (witS1.all is4MatchingB &&
     mazEdges.all (fun e => C_all.any (fun C => memB e C)) &&
     C_all.all (fun C =>
       C.all (fun a => C.all (fun b =>
         (a == b) || witS1.any (fun M => memB a M && memB b M))))) = true := by
  decide

/-- Distinct elements of a pairwise-disjoint list of edges are vertex-disjoint. -/
theorem disjoint_of_pairwise_mem {n : Nat} :
    ∀ {M : List (Edge n)}, M.Pairwise Edge.disjoint →
      ∀ {a b : Edge n}, a ∈ M → b ∈ M → a ≠ b → a.disjoint b
  | [], _, _, _, ha, _, _ => by cases ha
  | u :: us, hp, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hdu := hp.1 a ha'
        unfold Edge.disjoint at hdu ⊢
        exact ⟨hdu.1.symm, hdu.2.2.1.symm, hdu.2.1.symm, hdu.2.2.2.symm⟩
      · exact disjoint_of_pairwise_mem hp.2 ha' hb' hne

theorem s1_upper_bound (S : List (Edge 9)) (hS : IsTSplittingSet G_Maz 4 1 S) :
    S.length ≤ 7 := by
  obtain ⟨hnd, hsub, hnoext, _⟩ := hS
  have hcert := s1_certB
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hcert
  obtain ⟨⟨hwit, hcovC⟩, hpairC⟩ := hcert
  have hcov : ∀ e ∈ S, ∃ C ∈ C_all, e ∈ C := by
    intro e he
    obtain ⟨C, hCmem, heC⟩ := hcovC e (hsub e he)
    exact ⟨C, hCmem, (memB_iff e C).mp heC⟩
  have hsum := length_le_sum_countP C_all S hcov
  have hbound : ∀ C ∈ C_all, countP (fun x => memB x C) S ≤ 1 := by
    intro C hCmem
    apply countP_le_one_of_no_pair C S hnd
    intro x hx y hy hne hxC hyC
    rcases hpairC C hCmem x hxC y hyC with heq | ⟨M, hMmem, hxM, hyM⟩
    · exact absurd heq hne
    · have hM4 : IsMatchingOfSize G_Maz 4 M := is4Matching_of_bool M (hwit M hMmem)
      have hxM' : x ∈ M := (memB_iff x M).mp hxM
      have hyM' : y ∈ M := (memB_iff y M).mp hyM
      have hdisj : x.disjoint y := disjoint_of_pairwise_mem hM4.2.2 hxM' hyM' hne
      have hM2 : IsMatchingOfSize G_Maz 2 [x, y] := by
        refine ⟨rfl, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hsub e hx
          · rcases List.mem_cons.mp he' with rfl | hnil
            · exact hsub e hy
            · cases hnil
        · exact List.Pairwise.cons (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hnil
            · exact hdisj
            · cases hnil) (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      have hsub2 : SubList [x, y] S := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hx
        · rcases List.mem_cons.mp he' with rfl | hnil
          · exact hy
          · cases hnil
      have hext2 : ExtendableTo G_Maz 4 [x, y] := ⟨M, hM4, by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hxM'
        · rcases List.mem_cons.mp he' with rfl | hnil
          · exact hyM'
          · cases hnil⟩
      exact hnoext [x, y] hM2 hsub2 hext2
  have h1 := hbound C1 (by decide)
  have h2 := hbound C2 (by decide)
  have h3 := hbound C3 (by decide)
  have h4 := hbound C4 (by decide)
  have h5 := hbound C5 (by decide)
  have h6 := hbound C6 (by decide)
  have h7 := hbound C7 (by decide)
  simp only [C_all, List.map, List.foldl] at hsum
  omega

/-! ## Section 7: Upper Bound `s^2(G_Maz) ≤ 14` (hence `⌈s^2(G_Maz) / 2⌉ ≤ 7`) -/

/-- Three pairwise edge-disjoint `[4]`-matchings of `G_Maz` (12 edges total) plus the 8
    remaining edges `rem8`. Every `2`-splitting set contains at most 2 edges from each
    `[4]`-matching and at most 8 from `rem8`, giving `|S| ≤ 2 + 2 + 2 + 8 = 14`. -/
def disjM1 : List (Edge 9) := [e00, e11, e15, e17]
def disjM2 : List (Edge 9) := [e01, e07, e16, e19]
def disjM3 : List (Edge 9) := [e02, e09, e12, e14]
def rem8   : List (Edge 9) := [e03, e04, e05, e06, e08, e10, e13, e18]

def s2Cover : List (List (Edge 9)) := [disjM1, disjM2, disjM3, rem8]

theorem s2_certB :
    (is4MatchingB disjM1 && is4MatchingB disjM2 && is4MatchingB disjM3 &&
     (rem8.length == 8) &&
     mazEdges.all (fun e => s2Cover.any (fun C => memB e C))) = true := by
  decide

/-- If `S` is a `2`-splitting set and `M` is a `[4]`-matching of `G_Maz`, then `countP (memB · M) S ≤ 2`. -/
theorem countP_le_two_of_4matching (S M : List (Edge 9))
    (hS : IsTSplittingSet G_Maz 4 2 S) (hM : IsMatchingOfSize G_Maz 4 M) :
    countP (fun x => memB x M) S ≤ 2 := by
  obtain ⟨hnd, hsub, hnoext, _⟩ := hS
  apply countP_le_two_of_no_triple M S hnd
  intro x hx y hy z hz hxy hxz hyz hxM hyM hzM
  have hM3 : IsMatchingOfSize G_Maz 3 [x, y, z] := by
    refine ⟨rfl, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · exact hsub e hx
      · rcases List.mem_cons.mp he1 with rfl | he2
        · exact hsub e hy
        · rcases List.mem_cons.mp he2 with rfl | hnil
          · exact hsub e hz
          · cases hnil
    · refine List.Pairwise.cons (fun w hw => ?_) (List.Pairwise.cons (fun w hw => ?_)
        (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil))
      · rcases List.mem_cons.mp hw with rfl | hw1
        · exact disjoint_of_pairwise_mem hM.2.2 hxM hyM hxy
        · rcases List.mem_cons.mp hw1 with rfl | hnil
          · exact disjoint_of_pairwise_mem hM.2.2 hxM hzM hxz
          · cases hnil
      · rcases List.mem_cons.mp hw with rfl | hnil
        · exact disjoint_of_pairwise_mem hM.2.2 hyM hzM hyz
        · cases hnil
  have hsub3 : SubList [x, y, z] S := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he1
    · exact hx
    · rcases List.mem_cons.mp he1 with rfl | he2
      · exact hy
      · rcases List.mem_cons.mp he2 with rfl | hnil
        · exact hz
        · cases hnil
  have hext3 : ExtendableTo G_Maz 4 [x, y, z] := ⟨M, hM, by
    intro e he
    rcases List.mem_cons.mp he with rfl | he1
    · exact hxM
    · rcases List.mem_cons.mp he1 with rfl | he2
      · exact hyM
      · rcases List.mem_cons.mp he2 with rfl | hnil
        · exact hzM
        · cases hnil⟩
  exact hnoext [x, y, z] hM3 hsub3 hext3

theorem s2_upper_bound (S : List (Edge 9)) (hS : IsTSplittingSet G_Maz 4 2 S) :
    S.length ≤ 14 := by
  have hcert := s2_certB
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at hcert
  obtain ⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, hrem8⟩, hcovS2⟩ := hcert
  have hcov : ∀ e ∈ S, ∃ C ∈ s2Cover, e ∈ C := by
    intro e he
    obtain ⟨C, hCmem, heC⟩ := hcovS2 e (hS.2.1 e he)
    exact ⟨C, hCmem, (memB_iff e C).mp heC⟩
  have hsum := length_le_sum_countP s2Cover S hcov
  have h1 := countP_le_two_of_4matching S disjM1 hS (is4Matching_of_bool disjM1 hm1)
  have h2 := countP_le_two_of_4matching S disjM2 hS (is4Matching_of_bool disjM2 hm2)
  have h3 := countP_le_two_of_4matching S disjM3 hS (is4Matching_of_bool disjM3 hm3)
  have h4 : countP (fun x => memB x rem8) S ≤ 8 := by
    have hle := countP_le_of_nodup_subset (fun x => memB x rem8) S rem8 hS.1
      (fun x _ hx => (memB_iff x rem8).mp hx)
    omega
  simp only [s2Cover, List.map, List.foldl] at hsum
  omega

theorem ceil_s2_upper_bound (S : List (Edge 9)) (hS : IsTSplittingSet G_Maz 4 2 S) :
    ceilDiv S.length 2 ≤ 7 := by
  have h := s2_upper_bound S hS
  unfold ceilDiv
  omega

/-! ## Section 8: No `3`-Splitting Set Exists for `m = 4` (`s^3(G) = 0`) -/

/-- For every graph `G`, there is NO `3`-splitting set for `m = 4`, because any `[4]`-matching
    of a subgraph is already a `[4]`-matching of `G` and therefore extends to itself. -/
theorem no_3_splitting_set {n : Nat} (G : Graph n) (S : List (Edge n)) :
    ¬ IsTSplittingSet G 4 3 S := by
  intro ⟨_, _, hnoext, ⟨M0, hM0, hsub0⟩⟩
  exact hnoext M0 hM0 hsub0 ⟨M0, hM0, fun e he => he⟩

/-! ## Section 9: Exact Lower Bound `χ'_{[4]}(G_Maz) ≥ 8` via Integer Weight Certificate -/

/-- Vertex subsets `A = {0, 6, 7}` (triangle) and `B = {1, 3, 5}`. -/
def inA (v : Fin 9) : Bool := v.val == 0 || v.val == 6 || v.val == 7
def inB (v : Fin 9) : Bool := v.val == 1 || v.val == 3 || v.val == 5
def in48 (v : Fin 9) : Bool := v.val == 4 || v.val == 8

/-- Integer LP-dual weight function on edges of `G_Maz`:
    - `2` on the 3 triangle edges inside `A = {0, 6, 7}`: `(0,6), (0,7), (6,7)`
    - `1` on the 9 bipartite edges between `A = {0, 6, 7}` and `B = {1, 3, 5}`
    - `0` on the remaining 8 edges.
    Total weight across `G_Maz.edges` is `3 * 2 + 9 * 1 = 15`. -/
def dualW (e : Edge 9) : Nat :=
  if inA e.u && inA e.v then 2
  else if (inA e.u && inB e.v) || (inB e.u && inA e.v) then 1
  else 0

theorem sumWeight_G_Maz : sumWeight dualW G_Maz.edges = 15 := by decide

/-- Number of endpoints of `e` in `A = {0, 6, 7}` and in `{4, 8}`. -/
def nA (e : Edge 9) : Nat := (if inA e.u then 1 else 0) + (if inA e.v then 1 else 0)
def n48 (e : Edge 9) : Nat := (if in48 e.u then 1 else 0) + (if in48 e.v then 1 else 0)

theorem dualW_add_n48_le_nA_allB :
    mazEdges.all (fun e => decide (dualW e + n48 e ≤ nA e)) = true := by
  decide

/-- Pure structural pigeonhole proof: for any 4 pairwise vertex-disjoint edges `a, b, c, d`
    of `G_Maz`, `dualW a + dualW b + dualW c + dualW d ≤ 2`.
    Proof:
    1. Every edge `e ∈ G_Maz` satisfies `dualW e + n48 e ≤ nA e`.
    2. The 8 endpoints of `a, b, c, d` are pairwise distinct vertices in `Fin 9`, so:
       - at most `|A| = 3` of them lie in `A = {0, 6, 7}`, giving `∑ nA ≤ 3`;
       - at most `7` of them lie outside `{4, 8}`, giving `∑ n48 ≥ 8 - 7 = 1`.
    3. Hence `∑ dualW ≤ ∑ nA - ∑ n48 ≤ 3 - 1 = 2`. -/
theorem dualW_quad_le_two (a b c d : Edge 9)
    (ha : a ∈ mazEdges) (hb : b ∈ mazEdges) (hc : c ∈ mazEdges) (hd : d ∈ mazEdges)
    (hab : a.disjoint b) (hac : a.disjoint c) (had : a.disjoint d)
    (hbc : b.disjoint c) (hbd : b.disjoint d) (hcd : c.disjoint d) :
    dualW a + dualW b + dualW c + dualW d ≤ 2 := by
  have hedge : ∀ e ∈ mazEdges, dualW e + n48 e ≤ nA e := by
    have hB := dualW_add_n48_le_nA_allB
    rw [List.all_eq_true] at hB
    intro e he
    exact of_decide_eq_true (hB e he)
  let vs : List (Fin 9) := [a.u, a.v, b.u, b.v, c.u, c.v, d.u, d.v]
  have hne_self : ∀ e : Edge 9, e.u ≠ e.v := fun e h => Nat.ne_of_lt e.lt (congrArg Fin.val h)
  have hvs_nodup : vs.Nodup := by
    simp only [vs, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hne_self a, hab.1, hab.2.1, hac.1, hac.2.1, had.1, had.2.1⟩,
           ⟨hab.2.2.1, hab.2.2.2, hac.2.2.1, hac.2.2.2, had.2.2.1, had.2.2.2⟩,
           ⟨hne_self b, hbc.1, hbc.2.1, hbd.1, hbd.2.1⟩,
           ⟨hbc.2.2.1, hbc.2.2.2, hbd.2.2.1, hbd.2.2.2⟩,
           ⟨hne_self c, hcd.1, hcd.2.1⟩,
           ⟨hcd.2.2.1, hcd.2.2.2⟩,
           ⟨hne_self d, not_false⟩⟩
  have hnA_eq : nA a + nA b + nA c + nA d = countP inA vs := by
    simp only [vs, nA, countP_cons, countP_nil]
    omega
  have hA_le : countP inA vs ≤ 3 := by
    let listA : List (Fin 9) := [⟨0, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
    have hsubA : ∀ v ∈ vs, inA v = true → v ∈ listA := by
      intro v _ hv
      match v with
      | ⟨0, _⟩ => exact List.mem_cons_self _ _
      | ⟨6, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      | ⟨7, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨8, _⟩ => cases hv
    exact countP_le_of_nodup_subset inA vs listA hvs_nodup hsubA
  have hn48_eq : n48 a + n48 b + n48 c + n48 d = countP in48 vs := by
    simp only [vs, n48, countP_cons, countP_nil]
    omega
  have hnot48_le : countP (fun v => !in48 v) vs ≤ 7 := by
    let listNot48 : List (Fin 9) :=
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
    have hsubN : ∀ v ∈ vs, (!in48 v) = true → v ∈ listNot48 := by
      intro v _ hv
      match v with
      | ⟨0, _⟩ => exact List.mem_cons_self _ _
      | ⟨1, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
      | ⟨2, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      | ⟨3, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
      | ⟨5, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
      | ⟨6, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
      | ⟨7, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))))
      | ⟨4, _⟩ | ⟨8, _⟩ => cases hv
    exact countP_le_of_nodup_subset (fun v => !in48 v) vs listNot48 hvs_nodup hsubN
  have hlen8 : vs.length = 8 := rfl
  have hsplit := length_eq_countP_add_countP_not in48 vs
  have h48_ge1 : 1 ≤ countP in48 vs := by omega
  have hwa := hedge a ha
  have hwb := hedge b hb
  have hwc := hedge c hc
  have hwd := hedge d hd
  omega

/-- Every `[4]`-matching of `G_Maz` has `dualW`-weight at most `2`. -/
theorem dualW_4matching_le_two (M : List (Edge 9)) (hM : IsMatchingOfSize G_Maz 4 M) :
    sumWeight dualW M ≤ 2 := by
  obtain ⟨hlen, hmem, hpair⟩ := hM
  match M with
  | [a, b, c, d] =>
    rw [List.pairwise_cons] at hpair
    obtain ⟨ha_rest, hpair2⟩ := hpair
    rw [List.pairwise_cons] at hpair2
    obtain ⟨hb_rest, hpair3⟩ := hpair2
    rw [List.pairwise_cons] at hpair3
    obtain ⟨hc_rest, _⟩ := hpair3
    have hab := ha_rest b (by simp)
    have hac := ha_rest c (by simp)
    have had := ha_rest d (by simp)
    have hbc := hb_rest c (by simp)
    have hbd := hb_rest d (by simp)
    have hcd := hc_rest d (by simp)
    have hsum : sumWeight dualW [a, b, c, d] = dualW a + dualW b + dualW c + dualW d := by
      rw [sumWeight_cons, sumWeight_cons, sumWeight_cons, sumWeight_cons]
      change dualW a + (dualW b + (dualW c + (dualW d + 0))) = _
      omega
    rw [hsum]
    exact dualW_quad_le_two a b c d
      (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) (hmem d (by simp))
      hab hac had hbc hbd hcd
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    cases hlen

/-- `G_Maz` CANNOT be covered by `7` (or fewer) `[4]`-matchings: `χ'_{[4]}(G_Maz) ≥ 8`. -/
theorem G_Maz_not_hasMCover_7 : ¬ HasMCover G_Maz 4 7 := by
  rintro ⟨Ms, hlen, hMs, hcov⟩
  have hbound := sumWeight_le_of_cover G_Maz 4 2 dualW dualW_4matching_le_two Ms hMs hcov
  rw [sumWeight_G_Maz] at hbound
  omega

/-! ## Section 10: Main Disproof Theorem -/

/-- **MAIN THEOREM (Complete Disproof of Mazzuoccolo's 2013/2014 Conjecture 2, `arXiv:1301.1521`):**
    There exists a simple connected `[4]`-coverable finite graph `G` (specifically `G_Maz` on 9
    vertices and 20 edges) for which:
    - `χ'(G) ≤ 7`,
    - `⌈|E(G)| / 4⌉ = 5 ≤ 7`,
    - every `1`-splitting set has size `≤ 7` (so `s^1(G) ≤ 7`),
    - every `2`-splitting set has size `≤ 14` (so `⌈s^2(G) / 2⌉ ≤ 7`),
    - no `3`-splitting set exists (so `s^3(G) = 0`),
    yet `χ'_{[4]}(G) = 8 > 7` (`HasMCover G 4 8 ∧ ¬ HasMCover G 4 7`). -/
theorem disproof_mazzuoccolo_2013_conjecture2 :
    ∃ (n : Nat) (G : Graph n),
      G.Connected ∧
      IsMCoverable G 4 ∧
      ProperEdgeColorable G 7 ∧
      ceilDiv G.edges.length 4 ≤ 7 ∧
      (∀ S, IsTSplittingSet G 4 1 S → S.length ≤ 7) ∧
      (∀ S, IsTSplittingSet G 4 2 S → ceilDiv S.length 2 ≤ 7) ∧
      (∀ S, ¬ IsTSplittingSet G 4 3 S) ∧
      HasMCover G 4 8 ∧
      ¬ HasMCover G 4 7 :=
  ⟨9, G_Maz,
   G_Maz_connected,
   G_Maz_is4Coverable,
   G_Maz_properEdgeColorable_7,
   by rw [G_Maz_ceil_edges_div_4]; exact Nat.le_of_lt (by decide),
   s1_upper_bound,
   ceil_s2_upper_bound,
   no_3_splitting_set G_Maz,
   G_Maz_hasMCover_8,
   G_Maz_not_hasMCover_7⟩

/-- Explicit negation of the universal statement of Mazzuoccolo's Conjecture 2. -/
theorem not_mazzuoccolo_conjecture2 :
    ¬ (∀ (n : Nat) (G : Graph n), G.Connected → IsMCoverable G 4 →
      ∀ k : Nat,
        ProperEdgeColorable G k →
        ceilDiv G.edges.length 4 ≤ k →
        (∀ S, IsTSplittingSet G 4 1 S → S.length ≤ k) →
        (∀ S, IsTSplittingSet G 4 2 S → ceilDiv S.length 2 ≤ k) →
        (∀ S, IsTSplittingSet G 4 3 S → ceilDiv S.length 3 ≤ k) →
        HasMCover G 4 k) := by
  intro hall
  have h7 := hall 9 G_Maz G_Maz_connected G_Maz_is4Coverable 7
    G_Maz_properEdgeColorable_7
    (by rw [G_Maz_ceil_edges_div_4]; decide)
    s1_upper_bound
    ceil_s2_upper_bound
    (fun S hS => absurd hS (no_3_splitting_set G_Maz S))
  exact G_Maz_not_hasMCover_7 h7

/-! ## Axiom Audit -/
#print axioms G_Maz_connected
#print axioms G_Maz_is4Coverable
#print axioms G_Maz_properEdgeColorable_7
#print axioms s1_upper_bound
#print axioms ceil_s2_upper_bound
#print axioms no_3_splitting_set
#print axioms G_Maz_hasMCover_8
#print axioms G_Maz_not_hasMCover_7
#print axioms disproof_mazzuoccolo_2013_conjecture2
#print axioms not_mazzuoccolo_conjecture2

end Disproof1301_1521
