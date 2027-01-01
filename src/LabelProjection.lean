import WindingNear

/-! Extract a two-component solution from an actual balanced Hilbert orbit.
The two coordinates use the same constant reference vector in the Hilbert
space and are phased by the same scalar. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {m δ ε : ℝ} {f : Frequency d → ℝ} {x : Pair25} {b : Frequency d}

def labelCoord (m : ℝ) (x : Pair25) (j : Fin 2) : Pair25 →L[ℂ] ℂ :=
  ((m/2 : ℝ) : ℂ)⁻¹ •
    ((innerSL ℂ (had40 x 0)).comp ((ContinuousLinearMap.proj j).comp had40L))

theorem labelCoord_apply (m : ℝ) (x : Pair25) (j : Fin 2) (y : Pair25) :
    labelCoord m x j y = ((m/2 : ℝ) : ℂ)⁻¹ * ⟪had40 x 0,had40 y j⟫_ℂ := rfl

theorem Shell40.labelCoord_zero (hx : Shell40 m (b,x)) (hm : 0 < m) :
    labelCoord m x 0 x = 1 := by
  have h : ‖had40 x 0‖^2 = m/2 := hx.had_mass41 0
  have hs : ⟪had40 x 0,had40 x 0⟫_ℂ = ((m/2 : ℝ) : ℂ) := by
    calc
      _ = ((‖had40 x 0‖ : ℝ) : ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      _ = (↑(‖had40 x 0‖^2 : ℝ) : ℂ) := (Complex.ofReal_pow _ 2).symm
      _ = _ := congrArg Complex.ofReal h
  rw [labelCoord_apply,hs]
  exact inv_mul_cancel₀ (by exact_mod_cast (by positivity : (m/2:ℝ) ≠ 0))

theorem Shell40.labelCoord_one (hx : Shell40 m (b,x)) :
    labelCoord m x 1 x = 0 := by
  have hy := hx.had_mem41 b
  have hre : 2 * (⟪had40 x 0,had40 x 1⟫_ℂ).re = 0 := hy.2.1
  have him : -2 * (⟪had40 x 0,had40 x 1⟫_ℂ).im = 0 :=
    (beat39_im _).symm.trans hy.2.2.2
  have hz : ⟪had40 x 0,had40 x 1⟫_ℂ = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]; linarith
    · rw [Complex.zero_im]; linarith
  rw [labelCoord_apply,hz,mul_zero]

theorem Shell40.labelCoord_small (hx : Shell40 m (b,x)) (hm : 0 < m)
    (j : Fin 2) {z : Pair25} (hz : ‖z‖ ≤ Real.sqrt m / 64) :
    ‖labelCoord m x j z‖ ≤ (1:ℝ)/16 := by
  have hr : ‖had40 x 0‖ ≤ Real.sqrt m :=
    (Real.le_sqrt (norm_nonneg _) hm.le).2 ((hx.had_mass41 0).trans_le (by linarith))
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hu : ‖had40 z j‖ ≤ 2 * (Real.sqrt m / 64) :=
    (norm_le_pi_norm _ j).trans ((had40_norm _).trans
      (mul_le_mul hs hz (norm_nonneg _) (by norm_num)))
  rw [labelCoord_apply,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < m/2)]
  refine (inv_mul_le_iff₀ (by positivity : 0 < m/2)).mpr ?_
  calc
    _ ≤ ‖had40 x 0‖ * ‖had40 z j‖ := norm_inner_le_norm _ _
    _ ≤ Real.sqrt m * (2 * (Real.sqrt m / 64)) :=
      mul_le_mul hr hu (norm_nonneg _) (by positivity)
    _ = _ := by nlinarith [Real.sq_sqrt hm.le]

theorem labelCoord_hadPhase (m : ℝ) (x : Pair25) (j : Fin 2) (p : Ang25 2) :
    labelCoord m x j (hadPhase41 x p) = (p j : ℂ) * labelCoord m x j x := by
  rw [labelCoord_apply,labelCoord_apply,hadPhase41,had40_inv,phaseState41,inner_smul_right]
  ring

private theorem labelCoord_swap0 (m : ℝ) (x y : Pair25) :
    labelCoord m x 0 (swap41 y) = labelCoord m x 0 y := by
  have h : had40 (swap41 y) 0 = had40 y 0 := by
    simp only [swap41_eval,had40,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [add_comm]
  rw [labelCoord_apply,labelCoord_apply,h]

private theorem labelCoord_swap1 (m : ℝ) (x y : Pair25) :
    labelCoord m x 1 (swap41 y) = -labelCoord m x 1 y := by
  have h : had40 (swap41 y) 1 = -had40 y 1 := by
    simp only [swap41_eval,had40,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← neg_sub (y 0) (y 1),smul_neg]
  rw [labelCoord_apply,labelCoord_apply,h,inner_neg_right,mul_neg]

private theorem labelCoord_diag0 (m : ℝ) (x y : Pair25) :
    labelCoord m x 0 (diag41 y) = labelCoord m x 1 y := by
  rw [labelCoord_apply,labelCoord_apply]
  simp only [diag41_eval,had40,Matrix.cons_val_zero,Matrix.cons_val_one,sub_eq_add_neg]

private theorem labelCoord_diag1 (m : ℝ) (x y : Pair25) :
    labelCoord m x 1 (diag41 y) = labelCoord m x 0 y := by
  rw [labelCoord_apply,labelCoord_apply]
  simp only [diag41_eval,had40,Matrix.cons_val_zero,Matrix.cons_val_one,sub_neg_eq_add]

private theorem labelCoord_real (m : ℝ) (x : Pair25) (j : Fin 2) (r : ℝ) (y : Pair25) :
    labelCoord m x j (r • y) = (r : ℂ) * labelCoord m x j y := by
  change ((labelCoord m x j).restrictScalars ℝ) (r • y) = _
  rw [map_smul,Complex.real_smul]
  rfl

theorem labelCoord_target (m ε : ℝ) (f : Frequency d → ℝ) (b : Frequency d) (x y : Pair25) :
    labelCoord m x 0 (target41 m ε f b y) = (Complex.I/2) *
        (((-Real.sqrt 2*m : ℝ) : ℂ) * labelCoord m x 0 y +
          ((m * (4*ε*f b) : ℝ) : ℂ) * labelCoord m x 1 y) ∧
    labelCoord m x 1 (target41 m ε f b y) = (Complex.I/2) *
        (((Real.sqrt 2*m : ℝ) : ℂ) * labelCoord m x 1 y +
          ((m * (4*ε*f b) : ℝ) : ℂ) * labelCoord m x 0 y) := by
  simp only [target41,rowField41,speed39,mul_zero,sub_zero,zero_sub,zero_smul,add_zero,
    labelCoord_real,map_smul,map_add,labelCoord_swap0,labelCoord_swap1,
    labelCoord_diag0,labelCoord_diag1,smul_eq_mul]
  push_cast
  constructor <;> ring

def labelPhase (δ t : ℝ) := Complex.exp (symbol (δ/2*t))

theorem labelPhase_eq (δ t : ℝ) : labelPhase δ t = (Circle.exp (δ/2*t) : ℂ) := by
  rw [labelPhase,symbol,Circle.coe_exp,mul_comm]

theorem labelPhase_norm (δ t : ℝ) : ‖labelPhase δ t‖ = 1 := by
  rw [labelPhase_eq,Circle.norm_coe]

theorem labelPhase_deriv (δ t : ℝ) :
    HasDerivAt (labelPhase δ) (labelPhase δ t * (Complex.I/2) * (δ : ℂ)) t := by
  have h : HasDerivAt (fun s : ℝ => δ/2*s) (δ/2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (δ/2)
  have hg : HasDerivAt (labelPhase δ) (labelPhase δ t * symbol (δ/2)) t :=
    (h.ofReal_comp.const_mul Complex.I).cexp
  convert! hg using 1
  rw [symbol]
  push_cast
  ring

theorem Shell40.label_free (hx : Shell40 m (b,x)) (hm : 0 < m) (δ t : ℝ) :
    labelPhase δ t * labelCoord m x 0 (free41 m δ x t) = 1 ∧
    labelPhase δ t * labelCoord m x 1 (free41 m δ x t) = 0 := by
  have he := hx.free_hadPhase41 hm δ t 1
  rw [hadPhase_one41] at he
  rw [he,labelCoord_hadPhase,labelCoord_hadPhase,hx.labelCoord_zero hm,hx.labelCoord_one]
  simp only [mul_zero,mul_one,and_true,rot25,Pi.one_apply,phaseRate41,Matrix.cons_val_zero]
  rw [labelPhase_eq,← Circle.coe_mul,← Circle.exp_add,
    show δ/2*t + -δ/2*t = 0 by ring,Circle.exp_zero,Circle.coe_one]

end KAMDrift.MatrixNF
