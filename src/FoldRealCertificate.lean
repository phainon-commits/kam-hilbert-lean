import FoldRealGeometry
import Rigidity

/-! Exact real consequences of the scalar enclosures in the fold certificate. -/
noncomputable section
open Set

namespace KAMFoldReal

def radius : ℝ := 81/200

def correction (u : ℝ) : ℝ := (11/14)*u^2

def branchMass (u : ℝ) : ℝ := KAMRigidity.physicalMass (correction u)

structure ShapeInputs (X V A : ℝ → ℝ) : Prop where
  derivatives : CurveDerivatives X V A radius
  origin : X 0 = 0
  slopeOrigin : V 0 = 1
  leftSlope : 0 < V (9/25)
  rightSlope : V (37/100) < 0
  endpoint : X radius ∈ Ioo (29/100) (291/1000)
  leftHeight : (30249:ℝ)/100000 < X (9/25)
  nearHeight : (30318:ℝ)/100000 < X (369/1000)

structure CertifiedPeak (X V A : ℝ → ℝ) (p : ℝ) : Prop where
  bracket : p ∈ Ioo (9/25) (37/100)
  interior : p ∈ Ioo 0 radius
  zeroSlope : V p = 0
  negativeCurvature : A p < 0
  uniqueStationary : ∀ u ∈ Icc 0 radius, V u = 0 → u = p
  increasing : StrictMonoOn X (Icc 0 p)
  decreasing : StrictAntiOn X (Icc p radius)
  strictPeak : ∀ u ∈ Icc 0 radius, u ≠ p → X u < X p
  height : (30318:ℝ)/100000 < X p

theorem branchMass_pos {u : ℝ} (hu : u ∈ Icc 0 radius) : 0 < branchMass u := by
  have hu₂ := pow_le_pow_left₀ hu.1 hu.2 2
  have hκ : correction u < 1/2 := by
    calc
      correction u ≤ (11/14)*radius^2 :=
        mul_le_mul_of_nonneg_left hu₂ (by norm_num)
      _ < 1/2 := by norm_num [radius]
  unfold branchMass KAMRigidity.physicalMass
  exact div_pos (sub_pos.mpr hκ) (Real.sqrt_pos.2 (by norm_num))

theorem branchMass_strictAntiOn : StrictAntiOn branchMass (Icc 0 radius) := by
  intro u hu v hv huv
  have hsum : 0 < u+v := by linarith only [hu.1,huv]
  have hsquare : u^2 < v^2 := by nlinarith only [mul_pos (sub_pos.mpr huv) hsum]
  have hc : correction u < correction v :=
    mul_lt_mul_of_pos_left hsquare (by norm_num)
  unfold branchMass KAMRigidity.physicalMass
  exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 (by norm_num))).mpr
    (sub_lt_sub_left hc _)

namespace ShapeInputs

variable {X V A : ℝ → ℝ} (H : ShapeInputs X V A)
include H

theorem certified_peak : ∃! p, CertifiedPeak X V A p := by
  obtain ⟨p,hbr,hinside,hzero,hcurv,huniq,hinc,hdec⟩ :=
    H.derivatives.exists_simple_peak (a := 9/25) (b := 37/100)
      (by norm_num) (by norm_num) (by norm_num [radius]) H.leftSlope H.rightSlope
  have hmax (u : ℝ) (hu : u ∈ Icc 0 radius) (hne : u ≠ p) : X u < X p :=
    H.derivatives.strict_peak (Ioo_subset_Icc_self hinside) hzero hu hne
  have hnear : X (369/1000) ≤ X p := by
    by_cases he : (369/1000:ℝ) = p
    · exact le_of_eq (congrArg X he)
    · exact (hmax (369/1000) (by norm_num [radius]) he).le
  exact ⟨p,⟨hbr,hinside,hzero,hcurv,huniq,hinc,hdec,
    hmax,H.nearHeight.trans_le hnear⟩,
    fun q hq => huniq q (Ioo_subset_Icc_self hq.interior) hq.zeroSlope⟩

/-- A certified positive derivative at a narrower left bracket endpoint
retains the tighter lower bound for the critical point. -/
theorem peak_in_narrow_bracket {p a : ℝ} (P : CertifiedPeak X V A p)
    (ha : (369/1000:ℝ) ≤ a) (haR : a ≤ radius) (hVa : 0 < V a) :
    p ∈ Ioo (369/1000) (37/100) := by
  have ha' : a ∈ Icc 0 radius := ⟨(by norm_num : (0:ℝ) ≤ 369/1000).trans ha,haR⟩
  have h := H.derivatives.left_of_positive_slope (Ioo_subset_Icc_self P.interior) ha' P.zeroSlope hVa
  exact ⟨ha.trans_lt h,P.bracket.2⟩

theorem certified_peak_with_narrow_bracket
    (hnarrow : ∃ a ∈ Icc (369/1000) radius, 0 < V a) :
    ∃! p, CertifiedPeak X V A p ∧ p ∈ Ioo (369/1000) (37/100) := by
  obtain ⟨p,hp,huniq⟩ := H.certified_peak
  obtain ⟨a,ha,hVa⟩ := hnarrow
  exact ⟨p,⟨hp,H.peak_in_narrow_bracket hp ha.1 ha.2 hVa⟩,fun q h => huniq q h.1⟩

theorem two_positive_masses {p x : ℝ} (P : CertifiedPeak X V A p)
    (hR : X radius < x) (hpeak : x < X p) :
    ∃ u v, u ∈ Ioo 0 p ∧ v ∈ Ioo p radius ∧ X u = x ∧ X v = x ∧
      0 < branchMass v ∧ branchMass v < branchMass u ∧
      ∀ w ∈ Icc 0 radius, X w = x → w = u ∨ w = v := by
  have h0 : X 0 < x := by
    rw [H.origin]
    exact (by norm_num : (0:ℝ) < 29/100).trans (H.endpoint.1.trans hR)
  obtain ⟨u,v,hu,hv,hux,hvx,hcover⟩ :=
    H.derivatives.exactly_two_preimages P.interior P.zeroSlope h0 hR hpeak
  have huR : u ∈ Icc 0 radius := ⟨hu.1.le,(hu.2.trans P.interior.2).le⟩
  have hvR : v ∈ Icc 0 radius := ⟨(P.interior.1.trans hv.1).le,hv.2.le⟩
  exact ⟨u,v,hu,hv,hux,hvx,branchMass_pos hvR,branchMass_strictAntiOn huR hvR (hu.2.trans hv.1),hcover⟩

theorem three_tenths_two_positive_masses {p : ℝ} (P : CertifiedPeak X V A p) :
    ∃ u v, u ∈ Ioo 0 (9/25) ∧ v ∈ Ioo p radius ∧ X u = 3/10 ∧ X v = 3/10 ∧
      0 < branchMass v ∧ branchMass v < branchMass u ∧
      ∀ w ∈ Icc 0 radius, X w = 3/10 → w = u ∨ w = v := by
  have hR : X radius < 3/10 := H.endpoint.2.trans (by norm_num)
  have hpeak : (3/10:ℝ) < X p := (by norm_num : (3/10:ℝ) < 30318/100000).trans P.height
  obtain ⟨u,v,hu,hv,hux,hvx,hpos,hmass,hcover⟩ := H.two_positive_masses P hR hpeak
  have hmid : (9/25:ℝ) ∈ Icc 0 p := ⟨by norm_num,P.bracket.1.le⟩
  have hul : u < 9/25 := by
    by_contra! hnot
    have hm := P.increasing.monotoneOn hmid (Ioo_subset_Icc_self hu) hnot
    rw [hux] at hm
    exact ((by norm_num : (3/10:ℝ) < 30249/100000).trans H.leftHeight).not_ge hm
  exact ⟨u,v,⟨hu.1,hul⟩,hv,hux,hvx,hpos,hmass,hcover⟩

end ShapeInputs

end KAMFoldReal
