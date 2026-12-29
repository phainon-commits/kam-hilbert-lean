import FoldErrorSeries
import FoldPolynomial

/-! The real two-mass conclusion for every power-series error in a single
absolute coefficient ball around the 160th-order polynomial. -/
noncomputable section
open Set
namespace KAMFoldReal
open Numerical

def curve (e : ℕ → ℝ) (u : ℝ) : ℝ := poly u + errSeries e u

theorem TailBudget.shape {e : ℕ → ℝ} (he : TailBudget e) :
    ∃ V A : ℝ → ℝ, ShapeInputs (curve e) V A ∧ 0 < V (369/1000) := by
  obtain ⟨v,a,hE,hV,hB,hv,ha,h0,hv0⟩ := he.derivatives
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇⟩ := pointwise_certificate
  have hl : (9/25:ℝ) ∈ Icc (0:ℝ) (81/200) := by constructor <;> norm_num
  have hm : (369/1000:ℝ) ∈ Icc (0:ℝ) (81/200) := by constructor <;> norm_num
  have hr : (37/100:ℝ) ∈ Icc (0:ℝ) (81/200) := by constructor <;> norm_num
  have hR : radius ∈ Icc (0:ℝ) (81/200) := by constructor <;> norm_num [radius]
  refine ⟨fun x => velocity x + v x,fun x => accel x + a x,?_,?_⟩
  · refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun u hu => (poly_deriv u).add (hE u hu)
    · exact fun u hu => (velocity_deriv u).add (hV u hu)
    · intro u hu
      have hb := (abs_le.mp (ha u (Ioo_subset_Icc_self hu))).2
      linarith only [negative_curvature hu.1,hb]
    · rw [curve,poly_zero,h0,add_zero]
    · rw [velocity_zero,hv0,add_zero]
    · linarith only [b₁,(abs_le.mp (hv _ hl)).1]
    · linarith only [b₃,(abs_le.mp (hv _ hr)).2]
    · unfold curve
      constructor
      · linarith only [b₆,(abs_le.mp (hB radius hR)).1]
      · linarith only [b₇,(abs_le.mp (hB radius hR)).2]
    · unfold curve
      linarith only [b₄,(abs_le.mp (hB _ hl)).1]
    · unfold curve
      linarith only [b₅,(abs_le.mp (hB _ hm)).1]
  · linarith only [b₂,(abs_le.mp (hv _ hm)).1]

theorem TailBudget.simple_fold {e : ℕ → ℝ} (he : TailBudget e) :
    ∃ V A : ℝ → ℝ, ShapeInputs (curve e) V A ∧
      ∃! p, CertifiedPeak (curve e) V A p ∧ p ∈ Ioo (369/1000) (37/100) := by
  obtain ⟨V,A,h,hv⟩ := he.shape
  exact ⟨V,A,h,h.certified_peak_with_narrow_bracket
    ⟨369/1000,⟨le_rfl,by norm_num [radius]⟩,hv⟩⟩

/-- No derivative, shape or endpoint hypothesis. Only a summable series
with absolute budget 3e-8 at the radius 0.41 is needed. -/
theorem TailBudget.two_masses {e : ℕ → ℝ} (he : TailBudget e) :
    ∃ u v, u ∈ Ioo 0 (9/25) ∧ v ∈ Ioo (369/1000) radius ∧
      curve e u = 3/10 ∧ curve e v = 3/10 ∧
      0 < branchMass v ∧ branchMass v < branchMass u ∧
      ∀ w ∈ Icc 0 radius, curve e w = 3/10 → w = u ∨ w = v := by
  obtain ⟨V,A,h,p,⟨hp,hbr⟩,_⟩ := he.simple_fold
  obtain ⟨u,v,hu,hv,hu',hv',hpos,hlt,hall⟩ := h.three_tenths_two_positive_masses hp
  exact ⟨u,v,hu,⟨hbr.1.trans hv.1,hv.2⟩,hu',hv',hpos,hlt,hall⟩

end KAMFoldReal

