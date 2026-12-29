import Result39

/-! A shrinking tube is allowed: loss of flatness away from the torus
is quantified at the level of the joint first jet. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff
open Metric

def detuning39 (z : Params39) := speed39 z.2.1 z.2.2.1 - z.1.2.2.2
def cross39 (z : Params39) :=
  z.1.1 * (z.2.1 * z.2.2.2.2) - z.1.2.1 * (z.2.1 * z.2.2.2.1)

theorem detuning39_smooth : ContDiff ℝ ω detuning39 := by
  unfold detuning39 speed39
  fun_prop

theorem cross39_smooth : ContDiff ℝ ω cross39 := by
  unfold cross39
  fun_prop

theorem bounded_factor39 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Params39 → ℝ) (hf : ContDiff ℝ ω f) (B : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : E → Params39) (x : E), DifferentiableAt ℝ g x →
      ‖g x‖ ≤ B → ‖fderiv ℝ g x‖ ≤ B → ‖fderiv ℝ (f ∘ g) x‖ ≤ A := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Params39) B).exists_bound_of_continuousOn
    (hf.fderiv_right (m:=ω) (by simp)).continuous.continuousOn
  refine ⟨|K| * |B|,by positivity,fun g x hg hv hd => ?_⟩
  rw [fderiv_comp x (hf.differentiable (by simp) _) hg]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul ((hK (g x) (by simpa using hv)).trans (le_abs_self _))
    (hd.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

theorem product39 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {A B K ε : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hA : ‖fderiv ℝ f x‖ ≤ A) (hB : ‖fderiv ℝ g x‖ ≤ B)
    (he : |ε| ≤ 1) (hK : 0 ≤ K) (ha : |f x| ≤ |ε|) (hb : |g x| ≤ K * |ε|) :
    |ε * (f x * g x)| ≤ K * ε^2 ∧
    ‖fderiv ℝ (fun y => ε * (f y * g y)) x‖ ≤ (B+K*A)*ε^2 := by
  have hAn := (norm_nonneg _).trans hA
  have hBn := (norm_nonneg _).trans hB
  constructor
  · rw [abs_mul,abs_mul]
    calc
      _ ≤ |ε| * (1 * (K * |ε|)) := by gcongr; exact ha.trans he
      _ = _ := by rw [← sq_abs]; ring
  rw [((hf.hasFDerivAt.fun_mul hg.hasFDerivAt).const_mul ε).fderiv,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ |ε| * (|ε| * B + K * |ε| * A) := by gcongr
    _ = _ := by rw [← sq_abs]; ring

end KAMDrift.MatrixNF
