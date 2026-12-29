import UniformJet39
import Effect39

/-! One constant controls both errors, uniformly for every map into the
fixed parameter space whose value and first derivative stay bounded. -/
noncomputable section
namespace KAMDrift.MatrixNF
open scoped ContDiff

theorem bounded_jet39 (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (z : Params39), |t| ≤ 1 → ‖z‖ ≤ R →
      |error39 (t,z)| ≤ C*t^2 ∧ ∀ v : Params39, ‖v‖ ≤ R →
        |fderiv ℝ error39 (t,z) (0,v)| ≤ C*t^2 := by
  obtain ⟨A,hA,ha⟩ := flat_bound39 error39 error39_smooth error39_zero error39_deriv R
  obtain ⟨B,_,hb⟩ := flat_bound39 (jet39 error39) (jet39_analytic error39_smooth)
    (fun p => jet39_zero error39_smooth error39_zero p.1 p.2)
    (fun p => jet39_vanish error39_smooth error39_deriv p.1 p.2) R
  refine ⟨max A B,hA.trans (le_max_left _ _),fun t z ht hz => ⟨?_,fun v hv => ?_⟩⟩
  · exact (ha t z ht hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
  exact (hb t (z,v) ht (by rw [Prod.norm_def]; exact max_le hz hv)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))

theorem bound_comp39 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (g : E → Params39) (x : E),
      |t| ≤ 1 → DifferentiableAt ℝ g x → ‖g x‖ ≤ R → ‖fderiv ℝ g x‖ ≤ R →
      |error39 (t,g x)| ≤ C*t^2 ∧
        ‖fderiv ℝ (fun y => error39 (t,g y)) x‖ ≤ C*t^2 := by
  obtain ⟨C,hC,h⟩ := bounded_jet39 R
  refine ⟨C,hC,fun t g x ht hg hx hd => ?_⟩
  obtain ⟨ha,hb⟩ := h t (g x) ht hx
  refine ⟨ha,ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_⟩
  have h₁ := (hasFDerivAt_const (𝕜:=ℝ) t x).prodMk hg.hasFDerivAt
  have h₂ := (error39_smooth.differentiable (by simp) (t,g x)).hasFDerivAt.comp x h₁
  change ‖fderiv ℝ (error39 ∘ (fun y => (t,g y))) x v‖ ≤ _
  rw [h₂.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    zero_apply,Real.norm_eq_abs]
  exact hb _ (((fderiv ℝ g x).le_opNorm v).trans (by rw [hv,mul_one]; exact hd))

end KAMDrift.MatrixNF
