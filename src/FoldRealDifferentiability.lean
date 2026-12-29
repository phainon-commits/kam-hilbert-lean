import FoldRealCertificate
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Even a finite derivative from below is incompatible with inverting the fold. -/
noncomputable section
open Set

namespace KAMFoldReal

theorem incompatible_composition_derivative
    {X Y F : ℝ → ℝ} {p d dF : ℝ} {s t : Set ℝ}
    (hp : p ∈ s) (hs : UniqueDiffWithinAt ℝ s p) (hmap : MapsTo X s t)
    (hX : HasDerivAt X 0 p) (hY : HasDerivWithinAt Y d t (X p))
    (hF : HasDerivAt F dF p) (hne : dF ≠ 0)
    (hidentity : ∀ u ∈ s, Y (X u) = F u) : False := by
  have hchain : HasDerivWithinAt (Y ∘ X) 0 s p := by
    simpa only [mul_zero] using hY.comp p hX.hasDerivWithinAt hmap
  have hzero : HasDerivWithinAt F 0 s p :=
    hchain.congr_of_mem (fun u hu => (hidentity u hu).symm) hp
  exact hne ((hF.hasDerivWithinAt.derivWithin hs).symm.trans (hzero.derivWithin hs))

theorem correction_hasDerivAt (p : ℝ) :
    HasDerivAt correction ((11/14)*(2*p)) p := by
  have h := (hasDerivAt_pow 2 p).const_mul (11/14:ℝ)
  norm_num [correction] at h ⊢
  exact h

theorem branchMass_hasDerivAt (p : ℝ) :
    HasDerivAt branchMass (-((11/14)*(2*p))/Real.sqrt 2) p := by
  simpa only [branchMass,KAMRigidity.physicalMass,zero_sub] using
    ((hasDerivAt_const p (1/2:ℝ)).sub (correction_hasDerivAt p)).div_const (Real.sqrt 2)

namespace ShapeInputs

variable {X V A : ℝ → ℝ} (H : ShapeInputs X V A)
include H

theorem incompatible_branch_derivative {p a b d dF : ℝ} {Y F : ℝ → ℝ}
    (P : CertifiedPeak X V A p) (hab : a < b) (hp : p ∈ Icc a b)
    (hsub : Icc a b ⊆ Icc 0 radius)
    (hF : HasDerivAt F dF p) (hne : dF ≠ 0)
    (hidentity : ∀ u ∈ Icc a b, Y (X u) = F u) :
    ¬ HasDerivWithinAt Y d (Iic (X p)) (X p) := by
  intro hY
  have hmap : MapsTo X (Icc a b) (Iic (X p)) := by
    intro u hu
    change X u ≤ X p
    by_cases he : u = p
    · exact le_of_eq (congrArg X he)
    · exact (P.strictPeak u (hsub hu) he).le
  have hX : HasDerivAt X 0 p := by
    simpa only [P.zeroSlope] using H.derivatives.curveDeriv p (hsub hp)
  exact incompatible_composition_derivative hp (uniqueDiffOn_Icc hab p hp) hmap hX hY hF hne hidentity

theorem no_finite_inverse_derivative_at_peak {p a b d : ℝ} {Y : ℝ → ℝ}
    (P : CertifiedPeak X V A p) (hab : a < b) (hp : p ∈ Icc a b)
    (hsub : Icc a b ⊆ Icc 0 radius)
    (hidentity : ∀ u ∈ Icc a b, Y (X u) = u) :
    ¬ HasDerivWithinAt Y d (Iic (X p)) (X p) :=
  H.incompatible_branch_derivative P hab hp hsub (hasDerivAt_id p) one_ne_zero hidentity

theorem no_finite_correction_derivative_at_peak {p a b d : ℝ} {Y : ℝ → ℝ}
    (P : CertifiedPeak X V A p) (hab : a < b) (hp : p ∈ Icc a b)
    (hsub : Icc a b ⊆ Icc 0 radius)
    (hidentity : ∀ u ∈ Icc a b, Y (X u) = correction u) :
    ¬ HasDerivWithinAt Y d (Iic (X p)) (X p) :=
  H.incompatible_branch_derivative P hab hp hsub (correction_hasDerivAt p)
    (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) P.interior.1.ne')) hidentity

theorem no_finite_mass_derivative_at_peak {p a b d : ℝ} {Y : ℝ → ℝ}
    (P : CertifiedPeak X V A p) (hab : a < b) (hp : p ∈ Icc a b)
    (hsub : Icc a b ⊆ Icc 0 radius)
    (hidentity : ∀ u ∈ Icc a b, Y (X u) = branchMass u) :
    ¬ HasDerivWithinAt Y d (Iic (X p)) (X p) :=
  H.incompatible_branch_derivative P hab hp hsub (branchMass_hasDerivAt p)
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) P.interior.1.ne')))
      (Real.sqrt_pos.2 (by norm_num)).ne') hidentity

end ShapeInputs

end KAMFoldReal
