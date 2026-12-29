import SpinGram

/-! The constant-wave example has a positive energy barrier of square-root
width in the action. Here `R` is the real component of `R+iI`. -/
noncomputable section

namespace KAMSpin

def resonanceCenter (m : ℝ) : ℝ := Real.sqrt 2*m/beta

def resonancePeak (m : ℝ) : ℝ := (Real.sqrt 2*m)^2/(2*beta)

def resonanceEnergy (m ε D R : ℝ) : ℝ := Real.sqrt 2*m*D - beta/2*D^2 - 4*m*ε*R

private theorem beta_pos : 0 < beta := (by norm_num : (0:ℝ) < 3).trans beta_bounds.1

theorem resonanceCenter_eq (m : ℝ) : resonanceCenter m = (Real.sqrt 2-1)*m := by
  have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hd : Real.sqrt 2 = (Real.sqrt 2-1)*beta := by
    unfold beta
    nlinarith only [hs]
  unfold resonanceCenter
  apply (div_eq_iff (ne_of_gt beta_pos)).2
  calc
    _ = ((Real.sqrt 2-1)*beta)*m := congrArg (fun z : ℝ => z*m) hd
    _ = _ := by ring

theorem resonance_square (m ε D R : ℝ) :
    resonanceEnergy m ε D R = resonancePeak m - beta/2*(D-resonanceCenter m)^2 - 4*m*ε*R := by
  unfold resonanceEnergy resonancePeak resonanceCenter
  field_simp [ne_of_gt beta_pos]
  ring

theorem resonance_section_le {m ε D R : ℝ} (hm : 0 ≤ m) (he : 0 ≤ ε) (hR : 0 ≤ R) :
    resonanceEnergy m ε D R ≤ resonancePeak m := by
  rw [resonance_square]
  have h₁ := mul_nonneg (div_nonneg beta_pos.le (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (D-resonanceCenter m))
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hm) he) hR
  linarith only [h₁,h₂]

def resonanceHalfWidth (m ε a : ℝ) : ℝ := Real.sqrt (2*m*a*ε/beta)

theorem resonance_width_pos {m ε a : ℝ} (hm : 0 < m) (he : 0 < ε) (ha : 0 < a) :
    0 < resonanceHalfWidth m ε a :=
  Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hm) ha) he) beta_pos)

theorem resonance_width_scale {m ε a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) :
    resonanceHalfWidth m ε a = Real.sqrt (2*m*a/beta) * Real.sqrt ε := by
  unfold resonanceHalfWidth
  rw [show 2*m*a*ε/beta = (2*m*a/beta)*ε by ring]
  exact Real.sqrt_mul (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm) ha) beta_pos.le) ε

theorem resonance_barrier {m ε a D R : ℝ} (hm : 0 < m) (he : 0 < ε) (ha : 0 < a)
    (hD : |D-resonanceCenter m| < resonanceHalfWidth m ε a) (hR : R ≤ -a/2) :
    resonancePeak m + m*a*ε < resonanceEnergy m ε D R := by
  have hw : (resonanceHalfWidth m ε a)^2 = 2*m*a*ε/beta := by
    unfold resonanceHalfWidth
    exact Real.sq_sqrt (div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm.le) ha.le) he.le) beta_pos.le)
  have hsq : (D-resonanceCenter m)^2 < (resonanceHalfWidth m ε a)^2 := by
    rw [← sq_abs (D-resonanceCenter m)]
    exact (pow_lt_pow_left₀ hD (abs_nonneg _) (by decide : (2:ℕ) ≠ 0))
  rw [hw] at hsq
  have hloss : beta/2*(D-resonanceCenter m)^2 < m*a*ε := by
    have hs := (lt_div_iff₀ beta_pos).mp hsq
    nlinarith only [hs]
  have hgain : 2*m*a*ε ≤ -4*m*ε*R := by
    have hs := mul_le_mul_of_nonneg_left hR
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hm.le) he.le)
    nlinarith only [hs]
  rw [resonance_square]
  linarith only [hloss,hgain]

/-- An initial point in the high-energy region cannot reach the `R≥0`
section if its energy is conserved. -/
theorem resonance_no_crossing {m ε a D R D' R' : ℝ} (hm : 0 < m) (he : 0 < ε)
    (ha : 0 < a) (hD : |D-resonanceCenter m| < resonanceHalfWidth m ε a) (hR : R ≤ -a/2)
    (hconserved : resonanceEnergy m ε D' R' = resonanceEnergy m ε D R) : R' < 0 := by
  by_contra h
  have hsection := resonance_section_le (D := D') hm.le he.le (le_of_not_gt h)
  have hbarrier := resonance_barrier hm he ha hD hR
  linarith only [hsection,hbarrier,hconserved,mul_pos (mul_pos hm ha) he]

end KAMSpin
