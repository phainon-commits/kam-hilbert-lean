import Flat40
import SilverChain40

/-! The balanced shell contains a point above every angle and in every
two-site subspace.  In a transverse direction the contrast perturbation is
visible even after adding an arbitrary multiple of the axial observable. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {μ ε : ℝ} {b : Frequency d} {x : Pair25}

def shellPair40 (μ : ℝ) (i j : ℕ) : Pair25 :=
  ![(Real.sqrt (μ/2) : ℂ) • atom25 i,(Real.sqrt (μ/2) : ℂ) • atom25 j]

theorem shellPair40_mem (hμ : 0 < μ) (b : Frequency d) {i j : ℕ} (hij : i ≠ j) :
    Shell40 μ (b,shellPair40 μ i j) := by
  let v (k : ℕ) := (Real.sqrt (μ/2) : ℂ) • atom25 k
  have hm (k : ℕ) : ‖v k‖^2 = μ/2 := by
    unfold v
    rw [norm_smul,atom25_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  have ho : ⟪v i,v j⟫_ℂ = 0 := by
    unfold v
    rw [inner_smul_left,inner_smul_right,atom25,atom25,lp.inner_single_left,
      lp.single_apply_ne _ _ _ hij,inner_zero_right,mul_zero,mul_zero]
  change Shell40 μ (b,![v i,v j])
  refine ⟨?_,?_,?_,?_⟩
  · simp only [total37,Fin.sum_univ_two,mass21,Matrix.cons_val_zero,Matrix.cons_val_one,hm]
    ring
  · simp [axis39,ho]
  · simp [beat38_real_torus,mass21,hm]
  · simp [beat38_im,ho]

theorem shell40_nonempty (hμ : 0 < μ) (b : Frequency d) :
    ∃ x : Pair25, Shell40 μ (b,x) :=
  ⟨shellPair40 μ 0 1,shellPair40_mem hμ b (by decide)⟩

theorem axis39_transverse (x : Pair25) :
    fderiv ℝ axis39 x ![x 0,-x 1] = 0 := by
  have hp (i : Fin 2) := (ContinuousLinearMap.proj i : Pair25 →L[ℝ] V).hasFDerivAt (x:=x)
  have hd : HasFDerivAt axis39 _ x :=
    (Complex.reCLM.hasFDerivAt.comp x ((hp 0).inner ℂ (hp 1))).const_mul 2
  rw [hd.fderiv]
  simp [ContinuousLinearMap.comp_apply,inner_neg_right]

theorem Shell40.contrast_deriv (hx : Shell40 μ (b,x)) :
    fderiv ℝ contrastEnergy38 x ![x 0,-x 1] = 2*μ^2 := by
  have hm : mass21 x 0 = mass21 x 1 := by
    apply sub_eq_zero.mp
    rw [← beat38_real_torus]
    exact hx.2.2.1
  have hmass : total37 x = μ := hx.1
  rw [contrastEnergy38_deriv,← hmass,total37,Fin.sum_univ_two,hm]
  ring

theorem Shell40.transverse (hx : Shell40 μ (b,x)) (r κ : ℝ) :
    fderiv ℝ (fun y => r * contrastEnergy38 y + κ * axis39 y) x ![x 0,-x 1] = 2*r*μ^2 := by
  have ha : Differentiable ℝ axis39 := (obs39_smooth.differentiable (by simp)).snd.fst
  have hd := ((contrastHamilton38 x).differentiableAt.hasFDerivAt.const_mul r).fun_add
    ((ha x).hasFDerivAt.const_mul κ)
  rw [hd.fderiv,add_apply,smul_apply,
    smul_apply,hx.contrast_deriv,axis39_transverse,smul_eq_mul,smul_zero,add_zero]
  ring

theorem shell40_active (hμ : 0 < μ) (hε : ε ≠ 0) {f : Frequency d → ℝ} (hf : f 0 = 1) :
    ∃ x : Pair25, Shell40 μ ((0 : Frequency d),x) ∧ ∀ κ : ℝ,
      fderiv ℝ (fun y => ε*f 0 * contrastEnergy38 y + κ * axis39 y) x ![x 0,-x 1] ≠ 0 := by
  obtain ⟨x,hx⟩ := shell40_nonempty hμ (0 : Frequency d)
  refine ⟨x,hx,fun κ => ?_⟩
  rw [hx.transverse,hf]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hε one_ne_zero)) (pow_ne_zero _ hμ.ne')

end KAMDrift.MatrixNF
