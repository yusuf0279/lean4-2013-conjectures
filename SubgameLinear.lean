/-
  Additive three-move subtraction games: wall nimber in the linear regime `d ≤ m`

  Move set S(m,δ) = {m, m+δ, 2m+δ} (m, δ ≥ 1), wall convention:
      v_wall(0) = 0,   v_wall(x) = mex { v_wall(x - s) : s ∈ S, s ≤ x }.

  This file proves the δ = d ≤ m case of the pure-periodicity conjecture of
  Bhagat–Larsson–Manabe–Yamashita (arXiv:2601.18715v3; OpenProblems MATH-CO-COMB-0189):
  if 1 ≤ d ≤ m and δ = d, then v_wall is purely periodic from x = 0 with period
  p = 3m + d, and one period is the block word

      0^m 1^m 2^m 3^d.

  Main theorems:
    wall_linear_formula : wall m d x = phi m d (x % (3*m + d))
    wall_linear_period  : wall m d (x + (3*m + d)) = wall m d x
    wall_linear_blocks  : block reading 0^m 1^m 2^m 3^d

  Pure Lean 4.14, no Mathlib, no sorry, no native_decide, no custom axioms.
  (The computational verification for 1 ≤ m ≤ 250, 1 ≤ δ ≤ 500 and the general
   formula for δ = 2km + d are in subgame_results.md / subgame_verify.cpp.)
-/
namespace SubgameLinear
set_option linter.unusedVariables false

def mex3 (a b c : Nat) : Nat :=
  if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 then 1
  else if a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 then 2
  else 3

def wall (m d : Nat) (hm : 1 ≤ m) : Nat → Nat
  | 0 => 0
  | x + 1 =>
      mex3
        (if h : m ≤ x + 1 then wall m d hm (x + 1 - m) else 4)
        (if h : m + d ≤ x + 1 then wall m d hm (x + 1 - (m + d)) else 4)
        (if h : 2 * m + d ≤ x + 1 then wall m d hm (x + 1 - (2 * m + d)) else 4)
termination_by x => x
decreasing_by all_goals omega

def phi (m d r : Nat) : Nat :=
  if r < m then 0 else if r < 2 * m then 1 else if r < 3 * m then 2 else 3

def P (m d : Nat) : Nat := 3 * m + d
def F (m d x : Nat) : Nat := phi m d (x % (P m d))

theorem F_eq_phi (m d x : Nat) (hx : x < 3 * m + d) : F m d x = phi m d x := by
  simp only [F, P]
  rw [Nat.mod_eq_of_lt hx]

theorem phi_lt_m (m d x : Nat) (h : x < m) : phi m d x = 0 := by
  simp [phi, h]
theorem phi_m_2m (m d x : Nat) (h1 : m ≤ x) (h2 : x < 2*m) : phi m d x = 1 := by
  simp only [phi]; rw [if_neg (by omega), if_pos h2]
theorem phi_2m_3m (m d x : Nat) (h1 : 2*m ≤ x) (h2 : x < 3*m) : phi m d x = 2 := by
  simp only [phi]; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
theorem phi_3m (m d x : Nat) (h1 : 3*m ≤ x) : phi m d x = 3 := by
  simp only [phi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem base_step (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∀ x, x < 2*m + d →
      F m d x = mex3 (if m ≤ x then F m d (x - m) else 4)
                     (if m + d ≤ x then F m d (x - (m + d)) else 4)
                     (if 2*m + d ≤ x then F m d (x - (2*m + d)) else 4) := by
  intro x hx
  have hxp : x < 3*m + d := by omega
  have hxphi : F m d x = phi m d x := F_eq_phi m d x hxp
  by_cases c1 : x < m
  · have e1 : ¬ m ≤ x := by omega
    have e2 : ¬ m + d ≤ x := by omega
    have e3 : ¬ 2*m + d ≤ x := by omega
    rw [hxphi, if_neg e1, if_neg e2, if_neg e3]
    rw [phi_lt_m m d x c1]
    decide
  · have h1 : m ≤ x := by omega
    by_cases c2 : x < m + d
    · have e2 : ¬ m + d ≤ x := by omega
      have e3 : ¬ 2*m + d ≤ x := by omega
      rw [hxphi, if_pos h1, if_neg e2, if_neg e3]
      have hxm : x - m < m := by omega
      have hxm' : x - m < 3*m + d := by omega
      rw [F_eq_phi m d (x-m) hxm', phi_lt_m m d (x-m) hxm]
      have hx1 : phi m d x = 1 := by
        apply phi_m_2m m d x h1; omega
      rw [hx1]; decide
    · have h2 : m + d ≤ x := by omega
      by_cases c3 : x < 2*m
      · have e3 : ¬ 2*m + d ≤ x := by omega
        rw [hxphi, if_pos h1, if_pos h2, if_neg e3]
        have hxm : x - m < m := by omega
        have hxm' : x - m < 3*m + d := by omega
        have hx2 : x - (m+d) < m - d := by omega
        have hx2' : x - (m+d) < 3*m + d := by omega
        rw [F_eq_phi m d (x-m) hxm', phi_lt_m m d (x-m) hxm, F_eq_phi m d (x-(m+d)) hx2']
        have hpx2 : phi m d (x - (m+d)) = 0 := by
          apply phi_lt_m m d; omega
        rw [hpx2]
        have hx1 : phi m d x = 1 := by apply phi_m_2m m d x h1; omega
        rw [hx1]; decide
      · have h2m : 2*m ≤ x := by omega
        have e3 : ¬ 2*m + d ≤ x := by omega
        rw [hxphi, if_pos h1, if_pos h2, if_neg e3]
        have hxm1 : m ≤ x - m := by omega
        have hxm2 : x - m < 2*m := by omega
        have hxm' : x - m < 3*m + d := by omega
        rw [F_eq_phi m d (x-m) hxm', phi_m_2m m d (x-m) hxm1 hxm2]
        have ha1 : m - d ≤ x - (m+d) := by omega
        have ha2 : x - (m+d) < m := by omega
        have ha' : x - (m+d) < 3*m + d := by omega
        rw [F_eq_phi m d (x-(m+d)) ha', phi_lt_m m d (x-(m+d)) ha2]
        have hpx : phi m d x = 2 := by apply phi_2m_3m m d x h2m; omega
        rw [hpx]; decide

end SubgameLinear

namespace SubgameLinear

theorem F_sub (m d r s : Nat) (hrs : s ≤ r) (_hr : r < P m d) :
    F m d (r + P m d - s) = F m d (r - s) := by
  unfold F
  have h1 : r + P m d - s = (r - s) + P m d := by omega
  rw [h1, Nat.add_mod_right]

theorem residue_step (m d r : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) (hr : r < 3*m + d) :
    F m d r = mex3 (F m d (r + P m d - m))
                   (F m d (r + P m d - (m + d)))
                   (F m d (r + P m d - (2*m + d))) := by
  have hrphi : F m d r = phi m d r := F_eq_phi m d r hr
  have hP : P m d = 3*m + d := rfl
  by_cases b0 : r < m
  · -- Block 0
    have e1 : r < m := b0
    have e2 : r < m + d := by omega
    have e3 : r < 2*m + d := by omega
    -- s1 wrapped: value r + P - m = r + 2m + d < P
    have w1 : r + P m d - m = r + 2*m + d := by rw [hP]; omega
    have w2 : r + P m d - (m+d) = r + 2*m := by rw [hP]; omega
    have w3 : r + P m d - (2*m+d) = r + m := by rw [hP]; omega
    rw [hrphi, w1, w2, w3]
    have hp1 : r + 2*m + d < 3*m + d := by omega
    have hp2 : r + 2*m < 3*m + d := by omega
    have hp3 : r + m < 3*m + d := by omega
    rw [F_eq_phi m d (r+2*m+d) hp1, F_eq_phi m d (r+2*m) hp2, F_eq_phi m d (r+m) hp3]
    have h3 : phi m d (r + m) = 1 := by apply phi_m_2m <;> omega
    have h2 : phi m d (r + 2*m) = 2 := by apply phi_2m_3m <;> omega
    rw [phi_lt_m m d r b0, h3, h2]
    by_cases c1 : r + 2*m + d < 3*m
    · have h1 : phi m d (r + 2*m + d) = 2 := by apply phi_2m_3m <;> omega
      rw [h1]; decide
    · have h1 : phi m d (r + 2*m + d) = 3 := by apply phi_3m; omega
      rw [h1]; decide
  · have hmr : m ≤ r := by omega
    by_cases b1 : r < 2*m
    · -- Block 1
      have R1 : F m d (r + P m d - m) = F m d (r - m) := F_sub m d r m hmr hr
      have e2a : r < m + d → F m d (r + P m d - (m+d)) = phi m d (r + 2*m) := by
        intro hc
        have w2 : r + P m d - (m+d) = r + 2*m := by rw [hP]; omega
        rw [w2]
        apply F_eq_phi; omega
      have e3 : r < 2*m + d := by omega
      have h2 : F m d (r + P m d - (m+d)) =
          (if r < m + d then phi m d (r + 2*m) else phi m d (r - (m+d))) := by
        by_cases hc : r < m + d
        · rw [if_pos hc]; exact e2a hc
        · rw [if_neg hc]
          have hge : m + d ≤ r := by omega
          rw [F_sub m d r (m+d) hge hr]
          apply F_eq_phi; omega
      have w3 : r + P m d - (2*m+d) = r + m := by rw [hP]; omega
      rw [hrphi, R1, h2, w3]
      rw [F_eq_phi m d (r-m) (by omega), phi_lt_m m d (r-m) (by omega)]
      rw [F_eq_phi m d (r+m) (by omega)]
      have h3 : phi m d (r + m) = 2 := by apply phi_2m_3m <;> omega
      have hr1 : phi m d r = 1 := by apply phi_m_2m <;> omega
      rw [h3, hr1]
      by_cases hc : r < m + d
      · rw [if_pos hc]
        have h2v : phi m d (r + 2*m) = 3 := by apply phi_3m; omega
        rw [h2v]; decide
      · rw [if_neg hc]
        have h2v : phi m d (r - (m+d)) = 0 := by apply phi_lt_m; omega
        rw [h2v]; decide
    · have hr2 : 2*m ≤ r := by omega
      by_cases b2 : r < 3*m
      · -- Block 2
        have R1 : F m d (r + P m d - m) = F m d (r - m) := F_sub m d r m (by omega) hr
        have R2 : F m d (r + P m d - (m+d)) = F m d (r - (m+d)) := F_sub m d r (m+d) (by omega) hr
        have h3 : F m d (r + P m d - (2*m+d)) =
            (if r < 2*m + d then phi m d (r + m) else phi m d (r - (2*m+d))) := by
          by_cases hc : r < 2*m + d
          · rw [if_pos hc]
            have w : r + P m d - (2*m+d) = r + m := by rw [hP]; omega
            rw [w]; apply F_eq_phi; omega
          · rw [if_neg hc]
            have hge : 2*m + d ≤ r := by omega
            rw [F_sub m d r (2*m+d) hge hr]
            apply F_eq_phi; omega
        rw [hrphi, R1, R2, h3]
        have hr1 : phi m d r = 2 := by apply phi_2m_3m <;> omega
        rw [hr1]
        rw [F_eq_phi m d (r - m) (by omega)]
        have h1v : phi m d (r - m) = 1 := by apply phi_m_2m <;> omega
        rw [h1v]
        have h2v : F m d (r - (m+d)) = phi m d (r - (m+d)) := F_eq_phi m d _ (by omega)
        rw [h2v]
        by_cases hc : r < 2*m + d
        · have H2 : phi m d (r - (m+d)) = 0 := by apply phi_lt_m; omega
          rw [if_pos hc, H2]
          have H3 : phi m d (r + m) = 3 := by apply phi_3m; omega
          rw [H3]; decide
        · have H2 : phi m d (r - (m+d)) = 1 := by apply phi_m_2m <;> omega
          rw [if_neg hc, H2]
          have H3 : phi m d (r - (2*m+d)) = 0 := by apply phi_lt_m; omega
          rw [H3]; decide
      · -- Block 3
        have hr3 : 3*m ≤ r := by omega
        have R1 : F m d (r + P m d - m) = F m d (r - m) := F_sub m d r m (by omega) hr
        have R2 : F m d (r + P m d - (m+d)) = F m d (r - (m+d)) := F_sub m d r (m+d) (by omega) hr
        have R3 : F m d (r + P m d - (2*m+d)) = F m d (r - (2*m+d)) := F_sub m d r (2*m+d) (by omega) hr
        rw [hrphi, R1, R2, R3]
        rw [F_eq_phi m d (r-m) (by omega), F_eq_phi m d (r-(m+d)) (by omega), F_eq_phi m d (r-(2*m+d)) (by omega)]
        have h0 : phi m d r = 3 := by apply phi_3m; omega
        have h1v : phi m d (r - m) = 2 := by apply phi_2m_3m <;> omega
        have h2v : phi m d (r - (m+d)) = 1 := by apply phi_m_2m <;> omega
        have h3v : phi m d (r - (2*m+d)) = 0 := by apply phi_lt_m; omega
        rw [h0, h1v, h2v, h3v]; decide

end SubgameLinear

namespace SubgameLinear

theorem F_congr (m d a b : Nat) (h : a % (P m d) = b % (P m d)) : F m d a = F m d b := by
  simp only [F, h]

theorem sub_mod_lemma (m d x s : Nat) (hsx : s ≤ x) (hsp : s ≤ P m d) :
    (x - s) % (P m d) = ((x % (P m d)) + (P m d) - s) % (P m d) := by
  have h1 : (x % (P m d)) + (P m d) - s = (x % (P m d)) + ((P m d) - s) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : x + ((P m d) - s) = (x - s) + (P m d) := by omega
  rw [h2, Nat.add_mod_right]

theorem F_mod_sub (m d x s : Nat) (hsx : s ≤ x) (hsp : s ≤ P m d) :
    F m d (x - s) = F m d ((x % (P m d)) + P m d - s) :=
  F_congr m d _ _ (sub_mod_lemma m d x s hsx hsp)

theorem F_step_ge (m d x : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) (hx : 2*m + d ≤ x) :
    F m d x = mex3 (F m d (x - m)) (F m d (x - (m + d))) (F m d (x - (2*m + d))) := by
  let r := x % (P m d)
  have hPpos : 0 < P m d := by simp only [P]; omega
  have hrlt : r < P m d := Nat.mod_lt _ hPpos
  have hrlt' : r < 3*m + d := by simpa [P] using hrlt
  have hxr : F m d x = F m d r := by
    simp only [F, r, Nat.mod_mod]
  rw [hxr]
  rw [residue_step m d r hm hd hdm hrlt']
  have h1 : F m d (x - m) = F m d (r + P m d - m) := by
    unfold r
    exact F_mod_sub m d x m (by omega) (by simp only [P]; omega)
  have h2 : F m d (x - (m + d)) = F m d (r + P m d - (m + d)) := by
    unfold r
    exact F_mod_sub m d x (m + d) (by omega) (by simp only [P]; omega)
  have h3 : F m d (x - (2*m + d)) = F m d (r + P m d - (2*m + d)) := by
    unfold r
    exact F_mod_sub m d x (2*m + d) (by omega) (by simp only [P]; omega)
  rw [h1, h2, h3]

end SubgameLinear

namespace SubgameLinear

theorem wall_eq_F (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∀ x, wall m d hm x = F m d x :=
  fun x => Nat.strongRecOn (motive := fun z => wall m d hm z = F m d z) x (fun x ih => by
    cases x with
    | zero =>
      have h0m : 0 < m := by omega
      rw [wall]
      simp [F, phi, Nat.zero_mod, h0m]
    | succ y =>
      have hstep : wall m d hm (y + 1) =
          mex3
            (if h : m ≤ y + 1 then wall m d hm (y + 1 - m) else 4)
            (if h : m + d ≤ y + 1 then wall m d hm (y + 1 - (m + d)) else 4)
            (if h : 2 * m + d ≤ y + 1 then wall m d hm (y + 1 - (2 * m + d)) else 4) := by
        rw [wall]
      by_cases hx : y + 1 < 2 * m + d
      · have hb := base_step m d hm hd hdm (y + 1) hx
        rw [hstep]
        have e1 : (if h : m ≤ y + 1 then wall m d hm (y + 1 - m) else 4) =
                  (if h : m ≤ y + 1 then F m d (y + 1 - m) else 4) := by
          by_cases h : m ≤ y + 1
          · simp only [dif_pos h]; exact ih (y + 1 - m) (by omega)
          · simp only [dif_neg h]
        have e2 : (if h : m + d ≤ y + 1 then wall m d hm (y + 1 - (m + d)) else 4) =
                  (if h : m + d ≤ y + 1 then F m d (y + 1 - (m + d)) else 4) := by
          by_cases h : m + d ≤ y + 1
          · simp only [dif_pos h]; exact ih (y + 1 - (m + d)) (by omega)
          · simp only [dif_neg h]
        have e3 : (if h : 2 * m + d ≤ y + 1 then wall m d hm (y + 1 - (2 * m + d)) else 4) =
                  (if h : 2 * m + d ≤ y + 1 then F m d (y + 1 - (2 * m + d)) else 4) := by
          by_cases h : 2 * m + d ≤ y + 1
          · simp only [dif_pos h]; exact ih (y + 1 - (2 * m + d)) (by omega)
          · simp only [dif_neg h]
        rw [e1, e2, e3]
        exact hb.symm
      · have hx' : 2 * m + d ≤ y + 1 := by omega
        have h1 : m ≤ y + 1 := by omega
        have h2 : m + d ≤ y + 1 := by omega
        have h3 : 2 * m + d ≤ y + 1 := by omega
        rw [hstep]
        simp only [dif_pos h1, dif_pos h2, dif_pos h3]
        rw [ih (y + 1 - m) (by omega), ih (y + 1 - (m + d)) (by omega), ih (y + 1 - (2 * m + d)) (by omega)]
        exact (F_step_ge m d (y + 1) hm hd hdm hx').symm)


/-- Linear regime (d ≤ m, wall convention): the wall nimber equals the block function
`phi` of `x mod (3m+d)`: blocks `0^m 1^m 2^m 3^d`. -/
theorem wall_linear_formula (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) (x : Nat) :
    wall m d hm x = phi m d (x % (3 * m + d)) := by
  have h := wall_eq_F m d hm hd hdm x
  simpa only [F, P] using h

/-- Pure periodicity from `x = 0` with period `p = 3m + d`, for `d ≤ m`. -/
theorem wall_linear_period (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) (x : Nat) :
    wall m d hm (x + (3 * m + d)) = wall m d hm x := by
  rw [wall_linear_formula m d hm hd hdm (x + (3 * m + d)), wall_linear_formula m d hm hd hdm x]
  rw [Nat.add_mod_right]

/-- Block reading of the linear-regime wall nimber. -/
theorem wall_linear_blocks (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) (x : Nat) :
    let r := x % (3 * m + d)
    wall m d hm x = (if r < m then 0 else if r < 2 * m then 1 else if r < 3 * m then 2 else 3) := by
  intro r
  rw [wall_linear_formula m d hm hd hdm x]
  simp only [phi, r]

end SubgameLinear


#print axioms SubgameLinear.wall_linear_formula
#print axioms SubgameLinear.wall_linear_period
#print axioms SubgameLinear.wall_linear_blocks
