import LabelSelection
import LabelBudget
import WindingApprox

/-! Quantitative selection of positive shells and approximation by genuine
fixed-frequency shells. All data except the normal label remain fixed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite KAMWinding Set

variable {h γ B ε x m : ℝ} {f : Frequency 2 → ℝ}

def labelInterval : Set ℝ := Icc (1/2) 1

def physicalInterval : Set ℝ := Icc (windingCenter (1/2)) (windingCenter 1)

def safeLabels (γ : ℝ) : Set ℝ := {x | Safe38 silver40 x γ}

theorem Wiener40.track_mass (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hg : 0 < γ) (he : LabelSmall h γ ε B)
    (hx : x ∈ labelInterval) (hs : Safe38 silver40 x γ) :
    ∃ m : ℝ, TrackedMass41 silver40 x m ε f ∧
      |Real.sqrt 2*m - x| ≤ labelShift h γ ε B := by
  obtain ⟨hμ,_,hc⟩ := windingCenter_bounds hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := label_bounds hh hg hf.nn hx he
  obtain ⟨c,m,H⟩ := hf.kam41 hμ hc hh hs hg silver40_free (by norm_num) h₁ h₂
  have hp (t : ℝ) : |labelProfile silver40 ε f t| ≤ 1 := by
    rw [labelProfile,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (mul_le_mul_of_nonneg_left (hf.bound (by positivity) _) (by positivity)).trans h₄
  refine ⟨m,⟨hp,_,_,_,_,_,hh,c,H,h₃⟩,?_⟩
  have hdist := H.original.distance.trans h₅
  rw [speed39,mul_zero,sub_zero] at hc
  rw [← abs_of_nonneg (Real.sqrt_nonneg 2),← abs_mul,mul_sub,hc] at hdist
  exact hdist

theorem Wiener40.select_masses (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hg : 0 < γ) (he : LabelSmall h γ ε B) :
    ∃ M : ℝ → ℝ, ∀ x ∈ labelInterval ∩ safeLabels γ, TrackedMass41 silver40 x (M x) ε f ∧
      |Real.sqrt 2*M x - x| ≤ labelShift h γ ε B := by
  classical
  have hm (x : ℝ) (hx : x ∈ labelInterval ∩ safeLabels γ) :=
    hf.track_mass hh hg he hx.1 hx.2
  refine ⟨fun x => if hx : x ∈ labelInterval ∩ safeLabels γ then
    Classical.choose (hm x hx) else 0,?_⟩
  intro x hx
  simp only [dif_pos hx]
  exact Classical.choose_spec (hm x hx)

def TrackedSet41 (ε : ℝ) (f : Frequency 2 → ℝ) : Set ℝ :=
  {m | ∃ x ∈ labelInterval, TrackedMass41 silver40 x m ε f}

def WoundSet41 (ε : ℝ) (f : Frequency 2 → ℝ) : Set ℝ :=
  TrackedSet41 ε f ∩ {m | FixedGap41 silver40 (1/2) m ε f}

def WoundLimit41 (ε : ℝ) (f : Frequency 2 → ℝ) : Set ℝ :=
  {m | ∀ r : ℝ, 0 < r → ∃ n ∈ WoundSet41 ε f, 0 < |n-m| ∧ |n-m| < r}

theorem Wiener40.wound_accumulation (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : LabelSmall h (γ/4096) ε B)
    (hx : x ∈ labelInterval) (hs : Safe38 silver40 x γ)
    (H : TrackedMass41 silver40 x m ε f) : m ∈ WoundLimit41 ε f := by
  intro r hr
  obtain ⟨y,hy,hyx,hyr,hys,k,hk⟩ := winding_approx hx hg hg' hs
    (show 0 < r/2 by positivity)
  obtain ⟨n,G,_⟩ := hf.track_mass hh (by positivity) he hy hys
  refine ⟨n,⟨⟨y,hy,G⟩,G.shift k hk⟩,abs_pos.mpr (sub_ne_zero.mpr ?_),?_⟩
  · rintro rfl
    exact (abs_pos.mp hyx) (sub_eq_zero.mpr (G.unique_label H))
  · exact lt_of_le_of_lt ((H.compare G).1.trans (H.compare G).2.1)
      (by linarith only [hyr])

theorem Wiener40.select_limit_masses (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : LabelSmall h (γ/4096) ε B) :
    ∃ M : ℝ → ℝ, ∀ x ∈ labelInterval ∩ safeLabels γ, TrackedMass41 silver40 x (M x) ε f ∧
      |Real.sqrt 2*M x-x| ≤ labelShift h (γ/4096) ε B ∧ M x ∈ WoundLimit41 ε f := by
  obtain ⟨M,hM⟩ := hf.select_masses hh (by positivity) he
  refine ⟨M,fun x hx => ?_⟩
  have hs : x ∈ safeLabels (γ/4096) := by
    intro j hj k
    exact le_trans (by linarith only [hg] : 3*(γ/4096) ≤ 3*γ) (hx.2 j hj k)
  have hm := hM x ⟨hx.1,hs⟩
  exact ⟨hm.1,hm.2,hf.wound_accumulation hh hg hg' he hx.1 hx.2 hm.1⟩

end KAMDrift.MatrixNF
