import Seed39
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Finite parameter balls control the remainder and its parameter jet.
The Hilbert state ball itself need not be compact. -/
noncomputable section
namespace KAMDrift.MatrixNF
open scoped ContDiff
open Metric

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem flat_bound39 (H : ℝ × Z → ℝ) (h : ContDiff ℝ ω H)
    (h0 : ∀ z, H (0,z) = 0) (h1 : ∀ z, HasDerivAt (fun t => H (t,z)) 0 0)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (z : Z), |t| ≤ 1 → ‖z‖ ≤ R → |H (t,z)| ≤ C*t^2 := by
  let J := fun p : ℝ × Z => fderiv ℝ H p (1,0)
  have hj : ContDiff ℝ ω J := (h.fderiv_right (m:=ω) (by simp)).clm_apply contDiff_const
  have hd (t : ℝ) (z : Z) : HasDerivAt (fun s => H (s,z)) (J (t,z)) t :=
    ((h.differentiable (by simp) (t,z)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ z))
  have hz (z : Z) : J (0,z) = 0 := (hd 0 z).unique (h1 z)
  let K := closedBall (0 : ℝ × Z) (max 1 R)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℝ × Z) (max 1 R)).exists_bound_of_continuousOn
    (hj.fderiv_right (m:=ω) (by simp)).continuous.continuousOn
  refine ⟨|B|,abs_nonneg _,fun t z ht hr => ?_⟩
  have hmem (s : ℝ) (hs : |s| ≤ 1) : (s,z) ∈ K := by
    simpa [K,Metric.mem_closedBall,Prod.norm_def] using
      (max_le_max hs hr : max |s| ‖z‖ ≤ max 1 R)
  have hb (s : ℝ) (hs : ‖s‖ ≤ |t|) : ‖deriv (fun r => H (r,z)) s‖ ≤ |B| * |t| := by
    rw [(hd s z).deriv]
    have ha := (convex_closedBall (0 : ℝ × Z) (max 1 R)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hj.differentiable (by simp) p) hB
      (hmem 0 (by norm_num)) (hmem s (hs.trans ht))
    rw [hz,sub_zero,show (s,z)-((0,z) : ℝ × Z) = (s,0) by ext <;> simp,
      Prod.norm_def] at ha
    simp only [norm_zero,max_eq_left (norm_nonneg _)] at ha
    exact ha.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg s)).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg B)))
  have ha := (convex_closedBall (0:ℝ) |t|).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s z).differentiableAt) (fun s hs => hb s (by simpa using hs))
    (mem_closedBall_self (abs_nonneg t)) (show t ∈ closedBall (0:ℝ) |t| by simp)
  simpa [h0,mul_assoc,← pow_two,sq_abs] using ha

end KAMDrift.MatrixNF
