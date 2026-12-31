import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A mass secant estimate for two spinors driven by the same real profile. -/
noncomputable section

namespace KAMDrift.MatrixNF

structure LabelSpinor (p : ℝ → ℝ) (δ m : ℝ) (a b : ℝ → ℂ) : Prop where
  da : ∀ t, HasDerivAt a ((Complex.I/2) *
    (((δ - Real.sqrt 2*m : ℝ) : ℂ) * a t + ((m*p t : ℝ) : ℂ) * b t)) t
  db : ∀ t, HasDerivAt b ((Complex.I/2) *
    (((δ + Real.sqrt 2*m : ℝ) : ℂ) * b t + ((m*p t : ℝ) : ℂ) * a t)) t
  ca : ∀ t, ‖a t - 1‖ ≤ (1 : ℝ)/16
  cb : ∀ t, ‖b t‖ ≤ (1 : ℝ)/16

namespace LabelSpinor

variable {p : ℝ → ℝ} {δ₁ δ₂ m₁ m₂ : ℝ} {a₁ b₁ a₂ b₂ : ℝ → ℂ}

private def overlap (a₁ b₁ a₂ b₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  star (a₁ t) * a₂ t + star (b₁ t) * b₂ t

private def overlapError (p : ℝ → ℝ) (a₁ b₁ a₂ b₂ : ℝ → ℂ) (t : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (star (b₁ t) * b₂ t).re +
    p t * (star (a₁ t) * b₂ t + star (b₁ t) * a₂ t).re

private theorem hasDerivAt_star {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => star (f s)) (star d) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

private theorem overlap_im_deriv
    (h₁ : LabelSpinor p δ₁ m₁ a₁ b₁) (h₂ : LabelSpinor p δ₂ m₂ a₂ b₂) (t : ℝ) :
    HasDerivAt (fun s => (overlap a₁ b₁ a₂ b₂ s).im)
      ((((δ₂-δ₁) - Real.sqrt 2*(m₂-m₁)) * (overlap a₁ b₁ a₂ b₂ t).re +
        (m₂-m₁) * overlapError p a₁ b₁ a₂ b₂ t) / 2) t := by
  have ha := (hasDerivAt_star (h₁.da t)).mul (h₂.da t)
  have hb := (hasDerivAt_star (h₁.db t)).mul (h₂.db t)
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ha.add hb)
  change HasDerivAt (fun s => (overlap a₁ b₁ a₂ b₂ s).im) _ t at hd
  have hi : Complex.I/2 = ((1/2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  convert hd using 1
  rw [hi]
  simp only [overlap, overlapError, Complex.imCLM_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem norm_a_le {z : ℂ} (h : ‖z - 1‖ ≤ (1 : ℝ)/16) : ‖z‖ ≤ (17 : ℝ)/16 := by
  have hn : ‖z‖ ≤ ‖z - 1‖ + 1 := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (z - 1) (1 : ℂ)
  linarith only [h, hn]

private theorem overlap_sub_one_bound
    (h₁ : LabelSpinor p δ₁ m₁ a₁ b₁) (h₂ : LabelSpinor p δ₂ m₂ a₂ b₂) (t : ℝ) :
    ‖overlap a₁ b₁ a₂ b₂ t - 1‖ ≤ (1 : ℝ)/4 := by
  have hs : overlap a₁ b₁ a₂ b₂ t - 1 =
      star (a₁ t) * (a₂ t - 1) + star (a₁ t - 1) + star (b₁ t) * b₂ t := by
    unfold overlap
    rw [star_sub, star_one]
    ring
  rw [hs]
  calc
    _ ≤ ‖star (a₁ t) * (a₂ t - 1)‖ + ‖star (a₁ t - 1)‖ + ‖star (b₁ t) * b₂ t‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = ‖a₁ t‖ * ‖a₂ t - 1‖ + ‖a₁ t - 1‖ + ‖b₁ t‖ * ‖b₂ t‖ := by
      simp only [norm_mul, Complex.star_def, Complex.norm_conj]
    _ ≤ _ := by
      have ha := mul_le_mul (norm_a_le (h₁.ca t)) (h₂.ca t)
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 17/16)
      have hb := mul_le_mul (h₁.cb t) (h₂.cb t)
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/16)
      linarith only [ha, hb, h₁.ca t]

private theorem abs_re_star_mul_le (z w : ℂ) :
    |(star z * w).re| ≤ ‖z‖ * ‖w‖ := by
  simpa only [norm_mul, Complex.star_def, Complex.norm_conj] using
    Complex.abs_re_le_norm (star z * w)

private theorem overlap_error_bound
    (h₁ : LabelSpinor p δ₁ m₁ a₁ b₁) (h₂ : LabelSpinor p δ₂ m₂ a₂ b₂)
    (hp : ∀ t, |p t| ≤ 1) (t : ℝ) :
    |overlapError p a₁ b₁ a₂ b₂ t| ≤ (1 : ℝ)/6 := by
  have hB : |(star (b₁ t) * b₂ t).re| ≤ (1 : ℝ)/256 := by
    have hb := mul_le_mul (h₁.cb t) (h₂.cb t)
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/16)
    exact (abs_re_star_mul_le _ _).trans (by linarith only [hb])
  have hC : |(star (a₁ t) * b₂ t + star (b₁ t) * a₂ t).re| ≤ (17 : ℝ)/128 := by
    have hab : |(star (a₁ t) * b₂ t).re| ≤ (17 : ℝ)/256 := by
      have hm := mul_le_mul (norm_a_le (h₁.ca t)) (h₂.cb t)
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 17/16)
      exact (abs_re_star_mul_le _ _).trans (by linarith only [hm])
    have hba : |(star (b₁ t) * a₂ t).re| ≤ (17 : ℝ)/256 := by
      have hm := mul_le_mul (h₁.cb t) (norm_a_le (h₂.ca t))
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/16)
      exact (abs_re_star_mul_le _ _).trans (by linarith only [hm])
    rw [Complex.add_re]
    exact (abs_add_le _ _).trans ((add_le_add hab hba).trans_eq (by norm_num))
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 2)]
  have hs₀ : 0 ≤ 2 * Real.sqrt 2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have ht₁ := mul_le_mul (show 2 * Real.sqrt 2 ≤ 4 by linarith only [hs]) hB
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have ht₂ := mul_le_mul (hp t) hC (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  unfold overlapError
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hs₀, abs_mul]
  linarith only [ht₁, ht₂]

private theorem no_uniform_deriv_lower {f d : ℝ → ℝ} {B c : ℝ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hB : ∀ t, |f t| ≤ B)
    (hc : 0 < c) (hlower : ∀ t, c ≤ d t) : False := by
  let T : ℝ := (2*B+1)/c
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hT : 0 < T := div_pos (by linarith only [hB₀]) hc
  have hDiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope f hT hDiff.continuous.continuousOn hDiff.differentiableOn
  rw [(hd t).deriv, sub_zero] at ht
  have hh := hlower t
  rw [ht] at hh
  have hscaled := (le_div_iff₀ hT).1 hh
  have hprod : c*T = 2*B+1 := by
    dsimp [T]
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  rw [hprod] at hscaled
  linarith only [hscaled, (abs_le.mp (hB T)).2, (abs_le.mp (hB 0)).1]

private theorem secant_one_side
    (h₁ : LabelSpinor p δ₁ m₁ a₁ b₁) (h₂ : LabelSpinor p δ₂ m₂ a₂ b₂)
    (hp : ∀ t, |p t| ≤ 1) :
    (δ₂-δ₁) - Real.sqrt 2*(m₂-m₁) ≤ (1 : ℝ)/4 * |m₂-m₁| := by
  let X := (δ₂-δ₁) - Real.sqrt 2*(m₂-m₁)
  let M := m₂-m₁
  let S := overlap a₁ b₁ a₂ b₂
  let E := overlapError p a₁ b₁ a₂ b₂
  change X ≤ (1 : ℝ)/4 * |M|
  by_contra! hbad
  have hX : 0 < X := lt_of_le_of_lt (mul_nonneg (by norm_num) (abs_nonneg _)) hbad
  let c : ℝ := ((3/4)*X - (1/6)*|M|)/2
  have hc : 0 < c := by
    dsimp [c]
    linarith only [hbad, abs_nonneg M]
  have hd (t : ℝ) : HasDerivAt (fun s => (S s).im) ((X * (S t).re + M * E t)/2) t :=
    overlap_im_deriv h₁ h₂ t
  have hb (t : ℝ) : |(S t).im| ≤ (1 : ℝ)/4 := by
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      (Complex.abs_im_le_norm (S t - 1)).trans (overlap_sub_one_bound h₁ h₂ t)
  refine no_uniform_deriv_lower hd hb hc ?_
  intro t
  have hre : |(S t).re - 1| ≤ (1 : ℝ)/4 := by
    simpa only [Complex.sub_re, Complex.one_re] using
      (Complex.abs_re_le_norm (S t - 1)).trans (overlap_sub_one_bound h₁ h₂ t)
  have hr : (3 : ℝ)/4 ≤ (S t).re := by linarith only [(abs_le.mp hre).1]
  have hx := mul_le_mul_of_nonneg_left hr hX.le
  have he : |E t| ≤ (1 : ℝ)/6 := overlap_error_bound h₁ h₂ hp t
  have hm : |M * E t| ≤ |M| * (1/6) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  dsimp [c]
  linarith only [hx, (abs_le.mp hm).1]

/-- Near the reference spinor, two labels driven by one profile obey a uniform mass secant bound. -/
theorem secant
    (h₁ : LabelSpinor p δ₁ m₁ a₁ b₁) (h₂ : LabelSpinor p δ₂ m₂ a₂ b₂)
    (hp : ∀ t, |p t| ≤ 1) :
    |(δ₂-δ₁)-Real.sqrt 2*(m₂-m₁)| ≤ (1 : ℝ)/4 * |m₂-m₁| := by
  apply abs_le.mpr
  refine ⟨?_, secant_one_side h₁ h₂ hp⟩
  have h := secant_one_side h₂ h₁ hp
  rw [show m₁-m₂ = -(m₂-m₁) by ring, abs_neg] at h
  nlinarith only [h]

end LabelSpinor
end KAMDrift.MatrixNF
