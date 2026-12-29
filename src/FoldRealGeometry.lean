import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! Real fold geometry from the first and second derivatives on a closed interval. -/
noncomputable section
open Set

namespace KAMFoldReal

structure CurveDerivatives (X V A : ℝ → ℝ) (R : ℝ) : Prop where
  curveDeriv : ∀ u ∈ Icc 0 R, HasDerivAt X (V u) u
  slopeDeriv : ∀ u ∈ Icc 0 R, HasDerivAt V (A u) u
  negative : ∀ u ∈ Ioo 0 R, A u < 0

namespace CurveDerivatives

variable {X V A : ℝ → ℝ} {R : ℝ} (D : CurveDerivatives X V A R)
include D

theorem continuous_curve : ContinuousOn X (Icc 0 R) :=
  fun u hu => (D.curveDeriv u hu).continuousAt.continuousWithinAt

theorem continuous_slope : ContinuousOn V (Icc 0 R) :=
  fun u hu => (D.slopeDeriv u hu).continuousAt.continuousWithinAt

theorem slope_strictAntiOn : StrictAntiOn V (Icc 0 R) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) D.continuous_slope
  intro u hu
  rw [interior_Icc] at hu
  rw [(D.slopeDeriv u (Ioo_subset_Icc_self hu)).deriv]
  exact D.negative u hu

theorem left_of_positive_slope {p a : ℝ} (hp : p ∈ Icc 0 R) (ha : a ∈ Icc 0 R)
    (hzero : V p = 0) (hsign : 0 < V a) : a < p := by
  by_contra! hle
  have h := D.slope_strictAntiOn.antitoneOn hp ha hle
  rw [hzero] at h
  exact hsign.not_ge h

theorem branches {p : ℝ} (hp : p ∈ Icc 0 R) (hzero : V p = 0) :
    StrictMonoOn X (Icc 0 p) ∧ StrictAntiOn X (Icc p R) := by
  have hL : Icc 0 p ⊆ Icc 0 R := Icc_subset_Icc le_rfl hp.2
  have hU : Icc p R ⊆ Icc 0 R := Icc_subset_Icc hp.1 le_rfl
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (D.continuous_curve.mono hL)
    intro u hu
    rw [interior_Icc] at hu
    have hmem := hL (Ioo_subset_Icc_self hu)
    rw [(D.curveDeriv u hmem).deriv,← hzero]
    exact D.slope_strictAntiOn hmem hp hu.2
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (D.continuous_curve.mono hU)
    intro u hu
    rw [interior_Icc] at hu
    have hmem := hU (Ioo_subset_Icc_self hu)
    rw [(D.curveDeriv u hmem).deriv,← hzero]
    exact D.slope_strictAntiOn hp hmem hu.1

theorem strict_peak {p u : ℝ} (hp : p ∈ Icc 0 R) (hzero : V p = 0)
    (hu : u ∈ Icc 0 R) (hne : u ≠ p) : X u < X p := by
  obtain ⟨hleft,hright⟩ := D.branches hp hzero
  obtain h | h := lt_or_gt_of_ne hne
  · exact hleft ⟨hu.1,h.le⟩ ⟨hp.1,le_rfl⟩ h
  · exact hright ⟨le_rfl,hp.2⟩ ⟨h.le,hu.2⟩ h

/-- Opposite derivative signs give a unique interior zero, with nonzero curvature. -/
theorem exists_simple_peak {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (hVa : 0 < V a) (hVb : V b < 0) :
    ∃ p ∈ Ioo a b, p ∈ Ioo 0 R ∧ V p = 0 ∧ A p < 0 ∧
      (∀ u ∈ Icc 0 R, V u = 0 → u = p) ∧
      StrictMonoOn X (Icc 0 p) ∧ StrictAntiOn X (Icc p R) := by
  have hsub : Icc a b ⊆ Icc 0 R := Icc_subset_Icc ha hb
  obtain ⟨p,hp,hzero⟩ := intermediate_value_Icc' hab.le (D.continuous_slope.mono hsub)
    (show (0:ℝ) ∈ Icc (V b) (V a) from ⟨hVb.le,hVa.le⟩)
  have hap : a < p := lt_of_le_of_ne hp.1 (fun he => hVa.ne' (he.symm ▸ hzero))
  have hpb : p < b := lt_of_le_of_ne hp.2 (fun he => hVb.ne (he ▸ hzero))
  have hp' : p ∈ Ioo 0 R := ⟨ha.trans_lt hap,hpb.trans_le hb⟩
  have hu (u : ℝ) (hu : u ∈ Icc 0 R) (huv : V u = 0) : u = p :=
    D.slope_strictAntiOn.injOn hu (hsub hp) (huv.trans hzero.symm)
  exact ⟨p,⟨hap,hpb⟩,hp',hzero,D.negative p hp',hu,D.branches (hsub hp) hzero⟩

/-- A level above both boundary values and below the peak has precisely one
preimage on each open branch, and no other preimages in the closed interval. -/
theorem exactly_two_preimages {p x : ℝ} (hp : p ∈ Ioo 0 R) (hzero : V p = 0)
    (h0 : X 0 < x) (hR : X R < x) (hpeak : x < X p) :
    ∃ u v, u ∈ Ioo 0 p ∧ v ∈ Ioo p R ∧ X u = x ∧ X v = x ∧
      ∀ w ∈ Icc 0 R, X w = x → w = u ∨ w = v := by
  have hL : Icc 0 p ⊆ Icc 0 R := Icc_subset_Icc le_rfl hp.2.le
  have hU : Icc p R ⊆ Icc 0 R := Icc_subset_Icc hp.1.le le_rfl
  obtain ⟨u,hu,hux⟩ := intermediate_value_Icc hp.1.le (D.continuous_curve.mono hL)
    (show x ∈ Icc (X 0) (X p) from ⟨h0.le,hpeak.le⟩)
  obtain ⟨v,hv,hvx⟩ := intermediate_value_Icc' hp.2.le (D.continuous_curve.mono hU)
    (show x ∈ Icc (X R) (X p) from ⟨hR.le,hpeak.le⟩)
  have hu' : u ∈ Ioo 0 p :=
    ⟨lt_of_le_of_ne hu.1 (fun h => h0.ne (h.symm ▸ hux)),
      lt_of_le_of_ne hu.2 (fun h => hpeak.ne' (h ▸ hux))⟩
  have hv' : v ∈ Ioo p R :=
    ⟨lt_of_le_of_ne hv.1 (fun h => hpeak.ne' (h.symm ▸ hvx)),
      lt_of_le_of_ne hv.2 (fun h => hR.ne (h ▸ hvx))⟩
  obtain ⟨hinc,hdec⟩ := D.branches (Ioo_subset_Icc_self hp) hzero
  refine ⟨u,v,hu',hv',hux,hvx,?_⟩
  intro w hw hwx
  by_cases hwp : w ≤ p
  · exact Or.inl (hinc.injOn ⟨hw.1,hwp⟩ hu (hwx.trans hux.symm))
  · exact Or.inr (hdec.injOn ⟨(lt_of_not_ge hwp).le,hw.2⟩ hv (hwx.trans hvx.symm))

end CurveDerivatives

end KAMFoldReal
