import KAMGauge

/-! Phase rigidity of the actual rootEnergy21. Differences between opposite
inputs kill every counterterm depending only on the two channel masses. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMInfinite
open scoped InnerProductSpace ComplexConjugate

def defect37 (z w : ℂ) (x y : V) :=
  rootEnergy21 ![z • x,w • y] - rootEnergy21 ![x,y]

def contrast37 (z w : ℂ) (x y : V) :=
  defect37 z w x y - defect37 z w x (-y)

theorem odd37 (x y : V) :
    rootEnergy21 ![x,y] - rootEnergy21 ![x,-y] =
      -Real.sqrt 2 * (‖x‖^2 + ‖y‖^2) * ⟪x,y⟫_ℝ := by
  norm_num [rootEnergy21,coupledEnergy21,energy21,Fin.sum_univ_two,
    mass21,matrix21,norm_add_sq_real,norm_sub_sq_real,inner_neg_right]
  ring

variable {z w : ℂ}

theorem contrast37_formula (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x y : V) :
    contrast37 z w x y = -Real.sqrt 2 * (‖x‖^2 + ‖y‖^2) *
      ((conj z * w - 1) * ⟪x,y⟫_ℂ).re := by
  unfold contrast37 defect37
  rw [smul_neg,sub_sub_sub_comm,odd37,odd37,norm_smul,norm_smul,hz,hw,one_mul,one_mul,
    real_complex22,real_complex22,inner_smul_left,inner_smul_right,← mul_assoc,
    sub_mul (conj z * w) 1,one_mul,Complex.sub_re,mul_sub]

theorem four37 (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x y : V) :
    (contrast37 z w x y)^2 + (contrast37 z w x (Complex.I • y))^2 =
    2 * ((‖x‖^2 + ‖y‖^2) * ‖⟪x,y⟫_ℂ‖ * ‖w-z‖)^2 := by
  let a := (conj z * w - 1) * ⟪x,y⟫_ℂ
  have he : (conj z * w - 1) * ⟪x,Complex.I • y⟫_ℂ = Complex.I * a := by
    rw [inner_smul_right]
    unfold a
    ring
  have hn : ‖a‖ = ‖w-z‖ * ‖⟪x,y⟫_ℂ‖ := by
    have h : conj z * w - 1 = conj z * (w-z) := by
      rw [mul_sub,Complex.conj_mul',hz]
      simp
    unfold a
    rw [h,norm_mul,norm_mul,
      Complex.norm_conj,hz,one_mul]
  rw [contrast37_formula hz hw,contrast37_formula hz hw,he,norm_smul,Complex.norm_I,
    one_mul,Complex.mul_re Complex.I a,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
  change (-Real.sqrt 2 * (‖x‖^2 + ‖y‖^2) * a.re)^2 + _ = _
  rw [mul_pow,mul_pow (-Real.sqrt 2),neg_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    mul_pow (-Real.sqrt 2 * _),mul_pow (-Real.sqrt 2),neg_sq,neg_sq,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← mul_add]
  have hi : a.re^2 + a.im^2 = (‖w-z‖ * ‖⟪x,y⟫_ℂ‖)^2 := by
    rw [← hn,Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [hi]
  ring

/-- Uniform residual after subtracting an arbitrary mass-only correction.
The four probes have the same two masses, so the correction is one number. -/
theorem residual37_lower (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x y : V) (c B : ℝ)
    (hr : ∀ v : V, ‖v‖ = ‖y‖ → |defect37 z w x v - c| ≤ B) :
    (‖x‖^2 + ‖y‖^2) * ‖⟪x,y⟫_ℂ‖ * ‖w-z‖ ≤ 2 * B := by
  have hb := (abs_nonneg _).trans (hr y rfl)
  have h (v : V) (hv : ‖v‖ = ‖y‖) : (contrast37 z w x v)^2 ≤ (2 * B)^2 := by
    have h1 := abs_le.mp (hr v hv)
    have h2 := abs_le.mp (hr (-v) ((norm_neg _).trans hv))
    have he : |contrast37 z w x v| ≤ 2 * B := by
      unfold contrast37
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hs := add_le_add (h y rfl) (h (Complex.I • y) (by simp [norm_smul]))
  rw [four37 hz hw] at hs
  exact le_of_sq_le_sq (by linarith only [hs]) (by positivity)

theorem relative37_rigid (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x y : V)
    (hxy : ⟪x,y⟫_ℂ ≠ 0) (c : ℝ)
    (hr : ∀ v : V, ‖v‖ = ‖y‖ → defect37 z w x v = c) :
    w = z := by
  have h := residual37_lower hz hw x y c 0 (fun v hv => by simp [hr v hv])
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun he => by simp [he] at hxy
  have hp := norm_pos_iff.mpr hxy
  by_contra hn
  have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [mul_zero] at h
  exact (not_le.mpr (by positivity)) h

theorem defect37_common (hz : ‖z‖ = 1) (x y : V) : defect37 z z x y = 0 := by
  simp [defect37,rootEnergy21,coupledEnergy21,energy21,mass21,Fin.sum_univ_two,
    ← smul_add,← smul_sub,norm_smul,hz]

theorem shell37_lower (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (c B : ℝ)
    (he : ∀ x y : V, ‖x‖ = r → ‖y‖ = s → |defect37 z w x y - c| ≤ B) :
    (r^2 + s^2) * (r*s) * ‖w-z‖ ≤ 2 * B := by
  let e := (lp.single 2 0 1 : V)
  have hu : ‖e‖ = 1 := unit18 _
  have hx : ‖(r : ℂ) • e‖ = r := by
    rw [norm_smul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hy : ‖(s : ℂ) • e‖ = s := by
    rw [norm_smul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hi : ‖⟪(r : ℂ) • e,(s : ℂ) • e⟫_ℂ‖ = r*s := by
    rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
    simp [abs_of_pos hr,abs_of_pos hs]
  have hf := residual37_lower hz hw ((r : ℂ) • e) ((s : ℂ) • e) c B
    (fun v hv => he _ v hx (hv.trans hy))
  rwa [hx,hy,hi] at hf

theorem shell37_iff (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) :
    (∃ c : ℝ, ∀ x y : V, ‖x‖ = r → ‖y‖ = s → defect37 z w x y = c) ↔ w = z := by
  constructor
  · rintro ⟨c,hc⟩
    have h := shell37_lower hz hw hr hs c 0 (fun x y hx hy => by simp [hc x y hx hy])
    by_contra hn
    have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    rw [mul_zero] at h
    exact (not_le.mpr (by positivity)) h
  · rintro rfl
    exact ⟨0,fun x y _ _ => defect37_common hw x y⟩

def delta37 (z w : ℂ) (x y : V) := ((conj z * w - 1) * ⟪x,y⟫_ℂ).re

def linearDefect37 (z w : ℂ) (x y : V) :=
  ((2 + Real.sqrt 2) * ⟪x,y⟫_ℝ - Real.sqrt 2 / 2 * (‖x‖^2 + ‖y‖^2)) * delta37 z w x y

theorem defect37_expansion (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x y : V) :
    defect37 z w x y - linearDefect37 z w x y =
      (2 + Real.sqrt 2)/2 * (delta37 z w x y)^2 := by
  have he : ⟪z • x,w • y⟫_ℝ = ⟪x,y⟫_ℝ + delta37 z w x y := by
    rw [real_complex22,real_complex22,inner_smul_left,inner_smul_right,← mul_assoc,
      delta37,sub_mul,one_mul,Complex.sub_re]
    ring
  unfold defect37 linearDefect37
  norm_num [rootEnergy21,coupledEnergy21,energy21,Fin.sum_univ_two,
    mass21,matrix21,norm_add_sq_real,norm_sub_sq_real,norm_smul,hz,hw,he]
  ring

theorem defect37_quadratic (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x y : V) :
    |defect37 z w x y - linearDefect37 z w x y| ≤
      (2 + Real.sqrt 2)/2 * (‖w-z‖ * ‖x‖ * ‖y‖)^2 := by
  have h : conj z * w - 1 = conj z * (w-z) := by
    rw [mul_sub,Complex.conj_mul',hz]
    simp
  have hd : |delta37 z w x y| ≤ ‖w-z‖ * ‖x‖ * ‖y‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [h,norm_mul,norm_mul,Complex.norm_conj,hz,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  rw [defect37_expansion hz hw,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2

end KAMDrift.MatrixNF
