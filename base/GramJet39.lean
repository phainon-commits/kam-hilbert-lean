import Seed39

/-! The first jet of the four real Gram observables in the ambient
Hilbert pair, with the sup norm in both finite products. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

def axis39 (x : Pair25) : ℝ := 2 * (⟪x 0,x 1⟫_ℂ).re

def obs39 (x : Pair25) : ℝ × ℝ × ℝ × ℝ :=
  (total37 x, axis39 x, (beat38 x).re, (beat38 x).im)

theorem obs39_smooth : ContDiff ℝ ω obs39 := by
  have ha : ContDiff ℝ ω axis39 :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp
      ((contDiff_apply ℝ V 0).inner ℂ (contDiff_apply ℝ V 1)))
  exact total37_analytic.prodMk (ha.prodMk
    ((Complex.reCLM.contDiff.comp beat38_smooth).prodMk
      (Complex.imCLM.contDiff.comp beat38_smooth)))

def polar39 (x y : Pair25) : ℝ × ℝ × ℝ × ℝ :=
  (⟪x 0,y 0⟫_ℝ + ⟪x 1,y 1⟫_ℝ, 2 * (⟪x 0,y 1⟫_ℂ).re,
    (⟪merge21 x 0,merge21 y 1⟫_ℂ).re, (⟪merge21 x 0,merge21 y 1⟫_ℂ).im)

theorem polar39_self (x : Pair25) : polar39 x x = obs39 x := by
  simp only [polar39,obs39,total37,axis39,beat38,Fin.sum_univ_two,mass21,
    real_inner_self_eq_norm_sq]

theorem polar39_bound (x y : Pair25) : ‖polar39 x y‖ ≤ 4 * ‖x‖ * ‖y‖ := by
  have ha (i j : Fin 2) : ‖⟪x i,y j⟫_ℝ‖ ≤ ‖x‖ * ‖y‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (norm_le_pi_norm x i)
      (norm_le_pi_norm y j) (norm_nonneg _) (norm_nonneg _))
  have hb : |(⟪x 0,y 1⟫_ℂ).re| ≤ ‖x‖ * ‖y‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul
      (norm_le_pi_norm x 0) (norm_le_pi_norm y 1) (norm_nonneg _) (norm_nonneg _)))
  have hc : ‖⟪merge21 x 0,merge21 y 1⟫_ℂ‖ ≤ 4 * ‖x‖ * ‖y‖ := by
    have hx : ‖merge21 x 0‖ ≤ ‖x‖ + ‖x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
    have hy : ‖merge21 y 1‖ ≤ ‖y‖ + ‖y‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm y 0) (norm_le_pi_norm y 1))
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul hx hy (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  simp only [polar39,Prod.norm_def,max_le_iff]
  refine ⟨(norm_add_le _ _).trans ?_,?_,?_,?_⟩
  · nlinarith [ha 0 0,ha 1 1,mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  · rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hc
  · rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans hc

theorem obs39_deriv (x v : Pair25) :
    fderiv ℝ obs39 x v = polar39 x v + polar39 v x := by
  let c : ℝ → Pair25 := fun s => x + s • v
  have hc : c 0 = x := by simp [c]
  have hd : HasDerivAt c v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he := ((obs39_smooth.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hc.symm
  have hu (i : Fin 2) : HasDerivAt (fun t => c t i) (v i) 0 :=
    (ContinuousLinearMap.proj i : Pair25 →L[ℝ] V).hasFDerivAt.comp_hasDerivAt 0 hd
  have hf := ((hu 0).inner ℝ (hu 0)).add ((hu 1).inner ℝ (hu 1))
  have ha := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((hu 0).inner ℂ (hu 1))).const_mul 2
  have hb := ((hu 0).add (hu 1)).inner ℂ ((hu 0).sub (hu 1))
  have hz := hf.prodMk (ha.prodMk ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hb).prodMk
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hb)))
  have hh : obs39 ∘ c = fun s => polar39 (c s) (c s) := by
    funext s
    exact (polar39_self _).symm
  rw [hh] at he
  rw [he.unique hz]
  simp only [polar39,merge21,Matrix.cons_val_zero,Matrix.cons_val_one,Prod.mk_add_mk,
    Complex.reCLM_apply,Complex.imCLM_apply,Complex.add_re,
    Complex.add_im,Pi.add_apply,Pi.sub_apply,hc]
  rw [mul_add,add_add_add_comm ⟪x 0,v 0⟫_ℝ ⟪v 0,x 0⟫_ℝ]

theorem obs39_bounds (x : Pair25) : ‖obs39 x‖ ≤ 4 * ‖x‖^2 ∧ ‖fderiv ℝ obs39 x‖ ≤ 8*‖x‖ := by
  constructor
  · rw [← polar39_self]
    exact (polar39_bound x x).trans_eq (by ring)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [obs39_deriv]
  exact (norm_add_le _ _).trans ((add_le_add (polar39_bound x v)
    (polar39_bound v x)).trans_eq (by ring))

end KAMDrift.MatrixNF
