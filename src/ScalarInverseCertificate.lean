import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Whole-residual inverse certificates for the scalar denominators in the wide-disc proof. -/
noncomputable section
open scoped BigOperators

namespace KAMScalarCertificate

section Inverse

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]

def HasInverseBound (a : R) (K : ℝ) : Prop :=
  ∃ v : R, a * v = 1 ∧ ‖v‖ ≤ K

private theorem geometric_inverse_certificate (a A : R) {η : ℝ}
    (hη : η < 1) (hres : ‖1-a*A‖ ≤ η) :
    ∃ g : R, (a*A)*g = 1 ∧ ‖g‖ ≤ 1/(1-η) := by
  let r : R := 1-a*A
  have hr : ‖r‖ < 1 := hres.trans_lt hη
  refine ⟨∑' n : ℕ, r^n, ?_, ?_⟩
  · have he : 1-r = a*A := by unfold r; ring
    rw [← he]
    exact mul_neg_geom_series r hr
  · have hg := tsum_geometric_le_of_norm_lt_one r hr
    rw [norm_one, sub_self, zero_add, ← one_div] at hg
    exact hg.trans (one_div_le_one_div_of_le (sub_pos.mpr hη) (sub_le_sub_left hres _))

/-- The product with the candidate inverse is formed before taking the norm of the numerator. -/
theorem approximate_division_bound (a A F : R) {η : ℝ}
    (hη : η < 1) (hres : ‖1-a*A‖ ≤ η) :
    ∃ y : R, a*y = F ∧ ‖y‖ ≤ ‖A*F‖/(1-η) := by
  obtain ⟨g,hg,hgn⟩ := geometric_inverse_certificate a A hη hres
  refine ⟨(A*F)*g, ?_, ?_⟩
  · calc
      a*((A*F)*g) = F*((a*A)*g) := by ring
      _ = F := by rw [hg,mul_one]
  · exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hgn (norm_nonneg _)).trans_eq (mul_one_div _ _))

theorem approximate_inverse_bound (a A : R) {η : ℝ}
    (hη : η < 1) (hres : ‖1-a*A‖ ≤ η) :
    HasInverseBound a (‖A‖/(1-η)) := by
  simpa only [HasInverseBound,mul_one] using approximate_division_bound a A 1 hη hres

/-- The quotient can be certified after retaining the signed convolution of its numerator. -/
theorem approximate_division_perturbed (a δ A F : R) {η e : ℝ}
    (hres : ‖1-a*A‖ ≤ η) (he : ‖δ‖ ≤ e) (hsmall : η+‖A‖*e < 1) :
    ∃ y : R, (a+δ)*y = F ∧ ‖y‖ ≤ ‖A*F‖/(1-η-‖A‖*e) := by
  have hnew : ‖1-(a+δ)*A‖ ≤ η+‖A‖*e := by
    rw [show 1-(a+δ)*A = (1-a*A)-A*δ by ring]
    exact (norm_sub_le _ _).trans
      (add_le_add hres ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))
  rw [show (1:ℝ)-η-‖A‖*e = 1-(η+‖A‖*e) by ring]
  exact approximate_division_bound (a+δ) A F hsmall hnew

/-- A certified inverse is preserved throughout a ball of radius z. -/
theorem inverse_bound_in_tube {a δ : R} {K z : ℝ}
    (ha : HasInverseBound a K) (hz : ‖δ‖ ≤ z) (hsmall : K*z < 1) :
    HasInverseBound (a+δ) (K/(1-K*z)) := by
  obtain ⟨v,hv,hvn⟩ := ha
  have hnew : ‖1-(a+δ)*v‖ ≤ K*z := by
    have he : 1-(a+δ)*v = -(v*δ) := by rw [add_mul,hv]; ring
    rw [he,norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul hvn hz (norm_nonneg _) ((norm_nonneg _).trans hvn))
  obtain ⟨y,hy,hyn⟩ := approximate_inverse_bound (a+δ) v hsmall hnew
  exact ⟨y,hy,hyn.trans (div_le_div_of_nonneg_right hvn (sub_pos.mpr hsmall).le)⟩

/-- The direct preconditioner for the average direction. -/
theorem average_inverse_bound (g B error residual : R) {r X : ℝ}
    (hidentity : B*g = 1-residual+B*error)
    (hr : ‖residual‖ ≤ r) (hX : ‖error‖ ≤ X) (hsmall : r+‖B‖*X < 1) :
    HasInverseBound g (‖B‖/(1-r-‖B‖*X)) := by
  have he : 1-g*B = residual-B*error := by rw [mul_comm g B, hidentity]; ring
  have hnorm : ‖1-g*B‖ ≤ r+‖B‖*X := by
    rw [he]
    exact (norm_sub_le _ _).trans
      (add_le_add hr ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))))
  rw [show (1:ℝ)-r-‖B‖*X = 1-(r+‖B‖*X) by ring]
  exact approximate_inverse_bound g B hsmall hnorm

omit [NormOneClass R] [CompleteSpace R] in
/-- Solving the scalar average equation with the same bound used by the Newton budget. -/
theorem zero_mean_counterterm (p g : R) {A P : ℝ}
    (hg : HasInverseBound g A) (hp : ‖p‖ ≤ P) :
    ∃ ζ : R, p+g*ζ = 0 ∧ ‖ζ‖ ≤ A*P := by
  obtain ⟨v,hv,hvn⟩ := hg
  refine ⟨-(v*p),?_,?_⟩
  · calc
      _ = p-(g*v)*p := by ring
      _ = 0 := by rw [hv,one_mul,sub_self]
  · rw [norm_neg]
    exact (norm_mul_le _ _).trans
      (mul_le_mul hvn hp (norm_nonneg _) ((norm_nonneg _).trans hvn))

end Inverse

end KAMScalarCertificate
