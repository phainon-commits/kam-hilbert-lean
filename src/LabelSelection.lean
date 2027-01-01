import LabelOrbits
import WindingFlow

/-! The natural small-chart normal label and the physical mass determine
one another, independent of strip widths and arithmetic tolerances. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {x y m n ε : ℝ} {f : Frequency d → ℝ}

/-- A small chart before any winding. -/
def TrackedMass41 (Ω : Frequency d) (x m ε : ℝ) (f : Frequency d → ℝ) : Prop :=
  (∀ t, |labelProfile Ω ε f t| ≤ 1) ∧
  ∃ (γ γ₀ h e μ : ℝ) (hh : 0 < h) (c : Chain40 Ω x γ γ₀ h e),
    Return41 c hh μ m ε f ∧ toll40 γ γ₀ (h/2)*e ≤ 1/4096

theorem TrackedMass41.shift (H : TrackedMass41 Ω x m ε f) (k : Mode d)
    (hk : x = y + 2 * mode k Ω) : FixedGap41 Ω y m ε f := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := H
  exact h.fixed_gap_of_shift k hk

theorem TrackedMass41.fixed (H : TrackedMass41 Ω x m ε f) : FixedGap41 Ω x m ε f :=
  H.shift 0 (by simp [mode])

theorem TrackedMass41.secant (H : TrackedMass41 Ω x m ε f)
    (G : TrackedMass41 Ω y n ε f) :
    |(y-x) - Real.sqrt 2*(n-m)| ≤ 1/4*|n-m| := by
  obtain ⟨hp,_,_,_,_,_,_,_,h,hc⟩ := H
  obtain ⟨_,_,_,_,_,_,_,_,g,gc⟩ := G
  exact h.mass_secant g hc gc hp

theorem label_sqrt_le : 1 ≤ Real.sqrt 2 := by
  nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem TrackedMass41.compare (H : TrackedMass41 Ω x m ε f)
    (G : TrackedMass41 Ω y n ε f) :
    |n-m| ≤ |Real.sqrt 2*n - Real.sqrt 2*m| ∧
    |Real.sqrt 2*n - Real.sqrt 2*m| ≤ 2*|y-x| ∧
    |y-x| ≤ 2*|Real.sqrt 2*n - Real.sqrt 2*m| := by
  let D := Real.sqrt 2*(n-m)
  have hD : |n-m| ≤ |D| := by
    dsimp [D]
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_left (abs_nonneg _) label_sqrt_le
  have hb : |(y-x)-D| ≤ 1/4*|n-m| := H.secant G
  have ht : |D| ≤ |y-x| + |(y-x)-D| := by
    have ha := abs_add_le (y-x) (-((y-x)-D))
    rwa [show y-x + -((y-x)-D) = D by ring,abs_neg] at ha
  have hu : |y-x| ≤ |(y-x)-D| + |D| := by
    simpa only [sub_add_cancel] using abs_add_le ((y-x)-D) D
  rw [← mul_sub]
  change _ ≤ |D| ∧ |D| ≤ _ ∧ _ ≤ 2*|D|
  exact ⟨hD,by linarith only [hD,ht,hb,abs_nonneg D],
    by linarith only [hD,hu,hb,abs_nonneg D]⟩

theorem TrackedMass41.unique_mass (H : TrackedMass41 Ω x m ε f)
    (G : TrackedMass41 Ω x n ε f) : m = n := by
  have he := (H.compare G).1.trans (H.compare G).2.1
  rw [sub_self,abs_zero,mul_zero] at he
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm

theorem TrackedMass41.unique_label (H : TrackedMass41 Ω x m ε f)
    (G : TrackedMass41 Ω y m ε f) : x = y := by
  have he := (H.compare G).2.2
  rw [sub_self,abs_zero,mul_zero] at he
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm

theorem TrackedMass41.order (H : TrackedMass41 Ω x m ε f)
    (G : TrackedMass41 Ω y n ε f) (hxy : x < y) : m < n := by
  by_contra! hn
  have he := (abs_le.mp (H.secant G)).2
  rw [abs_of_nonpos (sub_nonpos.mpr hn)] at he
  have hm := mul_le_mul_of_nonpos_right label_sqrt_le (sub_nonpos.mpr hn)
  linarith only [hm,he,hn,hxy]

end KAMDrift.MatrixNF
