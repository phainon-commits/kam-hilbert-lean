import LabelCalibration
import LabelMeasure
import LabelTransfer
import GapSpectrum

/-! A measure estimate on the actual mass axis. The accumulation set
of a countable collection of fixed-gap shells covers almost all of the
interval in the small-perturbation limit. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Set
open scoped ENNReal

variable {h γ B ε : ℝ} {f : Frequency 2 → ℝ}

theorem woundSet_countable (ε : ℝ) (f : Frequency 2 → ℝ) :
    (WoundSet41 ε f).Countable := by
  apply (tracked_fixed_countable silver40 (1/2) ε f).mono
  rintro m ⟨⟨x,_,H⟩,G⟩
  exact ⟨⟨x,H⟩,G⟩

theorem exclude_countable_labels (ε : ℝ) (f : Frequency 2 → ℝ)
    {D : Set ℝ} (hD : D.Countable) :
    Set.Countable {m | m ∈ TrackedSet41 ε f ∧ ∃ δ ∈ D, FixedGap41 silver40 δ m ε f} := by
  have hc := hD.biUnion (fun δ _ => tracked_fixed_countable silver40 δ ε f)
  apply hc.mono
  rintro m ⟨⟨x,_,H⟩,δ,hδ,G⟩
  exact mem_iUnion.mpr ⟨δ,mem_iUnion.mpr ⟨hδ,⟨x,H⟩,G⟩⟩

private theorem interval_rescale (S : Set ℝ) :
    volume (physicalInterval \ S) ≤ volume (labelInterval \ (fun m => Real.sqrt 2*m) '' S) := by
  have hs : 0 < Real.sqrt 2 := zero_lt_one.trans_le label_sqrt_le
  let A := labelInterval \ (fun m => Real.sqrt 2*m) '' S
  have hsub : physicalInterval \ S ⊆ (Real.sqrt 2 * ·) ⁻¹' A := by
    intro x hx
    have hl := (div_le_iff₀ hs).mp hx.1.1
    have hr := (le_div_iff₀ hs).mp hx.1.2
    refine ⟨⟨by rwa [mul_comm],by rwa [mul_comm]⟩,?_⟩
    rintro ⟨m,hm,he⟩
    have hmx : m = x := mul_left_cancel₀ hs.ne' he
    exact hx.2 (hmx ▸ hm)
  calc
    _ ≤ volume ((Real.sqrt 2 * ·) ⁻¹' A) := measure_mono hsub
    _ = ENNReal.ofReal |(Real.sqrt 2)⁻¹| * volume A := Real.volume_preimage_mul_left hs.ne' A
    _ ≤ 1 * volume A := by
      gcongr
      rw [abs_of_pos (inv_pos.mpr hs),ENNReal.ofReal_le_one]
      exact inv_le_one_of_one_le₀ label_sqrt_le
    _ = _ := one_mul _

theorem mass_sweep {M : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ γ)
    (hM : ∀ x ∈ labelInterval ∩ safeLabels γ, TrackedMass41 silver40 x (M x) ε f ∧
      |Real.sqrt 2*M x-x| ≤ a) :
    volume (physicalInterval \ M '' (labelInterval ∩ safeLabels γ)) ≤
      ENNReal.ofReal (2*a + 600*γ) := by
  let G := fun x => Real.sqrt 2*M x
  have hL : ∀ x ∈ labelInterval ∩ safeLabels γ, ∀ y ∈ labelInterval ∩ safeLabels γ,
      |G x - G y| ≤ 2*|x-y| :=
    fun x hx y hy => ((hM y hy).1.compare (hM x hx).1).2.1
  have hb := label_transfer (1/2) 1 (S := safeLabels γ) (f := G)
    ha (fun x hx => (hM x hx).2) hL
  have hbad : volume (safeLabels γ)ᶜ ≤ ENNReal.ofReal (300*γ) := label_bad_volume γ hg
  apply (interval_rescale _).trans
  rw [Set.image_image]
  apply hb.trans
  have hdouble : 2 * volume (safeLabels γ)ᶜ ≤ ENNReal.ofReal (600*γ) := by
    rw [two_mul,show (600 : ℝ)*γ = 300*γ + 300*γ by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hbad hbad
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl hdouble

/-- Each mass has a true KAM orbit for some label in the interval. The
complement is estimated in Lebesgue outer measure on the mass axis. -/
theorem Wiener40.mass_estimate (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hg : 0 < γ) (he : LabelSmall h γ ε B) :
    volume (physicalInterval \ TrackedSet41 ε f) ≤
      ENNReal.ofReal (2*labelShift h γ ε B + 600*γ) := by
  obtain ⟨M,hM⟩ := hf.select_masses hh hg he
  apply le_trans _ (mass_sweep (a := labelShift h γ ε B) (by unfold labelShift; positivity) hg.le hM)
  apply measure_mono
  rintro m ⟨hi,hm⟩
  refine ⟨hi,?_⟩
  rintro ⟨x,hx,rfl⟩
  exact hm ⟨x,hx.1,(hM x hx).1⟩

/-- Masses with a genuine small-chart normal form, approximated by
distinct fixed-gap shells, even after excluding any countable collection
of possible target gaps for the mass itself. -/
def TypicalMass41 (ε : ℝ) (f : Frequency 2 → ℝ) (D : Set ℝ) : Set ℝ :=
  {m | m ∈ TrackedSet41 ε f ∧ m ∈ WoundLimit41 ε f ∧
    ∀ δ ∈ D, ¬ FixedGap41 silver40 δ m ε f}

theorem Wiener40.limit_measure (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : LabelSmall h (γ/4096) ε B)
    {D : Set ℝ} (hD : D.Countable) :
    volume (physicalInterval \ TypicalMass41 ε f D) ≤
      ENNReal.ofReal (2*labelShift h (γ/4096) ε B + 600*γ) := by
  classical
  obtain ⟨M,hM⟩ := hf.select_limit_masses hh hg hg' he
  let A := M '' (labelInterval ∩ safeLabels γ)
  let E := {m | m ∈ TrackedSet41 ε f ∧ ∃ δ ∈ D, FixedGap41 silver40 δ m ε f}
  have hnull : volume E = 0 := (exclude_countable_labels ε f hD).measure_zero volume
  have hsub : physicalInterval \ TypicalMass41 ε f D ⊆ (physicalInterval \ A) ∪ E := by
    rintro m ⟨hi,hm⟩
    by_cases hma : m ∈ A
    · right
      obtain ⟨x,hx,rfl⟩ := hma
      have ht : M x ∈ TrackedSet41 ε f := ⟨x,hx.1,(hM x hx).1⟩
      refine ⟨ht,?_⟩
      by_contra h
      exact hm ⟨ht,(hM x hx).2.2,fun δ hδ he' => h ⟨δ,hδ,he'⟩⟩
    · exact Or.inl ⟨hi,hma⟩
  apply (measure_mono hsub).trans
  apply (measure_union_le _ _).trans
  rw [hnull,add_zero]
  exact mass_sweep (M := M) (a := labelShift h (γ/4096) ε B) (by unfold labelShift; positivity) hg.le
    (fun x hx => ⟨(hM x hx).1,(hM x hx).2.1⟩)

/-- The same constants work simultaneously for every countable list D.
Only the exceptional set may depend on the list. -/
theorem Wiener40.typical_mass (hf : Wiener40 (2*h) f B) (hh : 0 < h) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < |ε| → |ε| ≤ η →
      ∀ D : Set ℝ, D.Countable →
        volume (physicalInterval \ TypicalMass41 ε f D) ≤ ENNReal.ofReal (C * Real.sqrt |ε|) := by
  obtain ⟨C,η,hC,hη,hsmall⟩ := label_asymptotic hh hf.nn
  refine ⟨C,η,hC,hη,?_⟩
  intro ε he he' D hD
  obtain ⟨γ,hg,hg',hs,hb⟩ := hsmall ε he he'
  exact (hf.limit_measure hh hg hg' hs hD).trans (ENNReal.ofReal_le_ofReal hb)

theorem double40_typical_mass (hh : 0 < h) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < |ε| → |ε| ≤ η →
      ∀ D : Set ℝ, D.Countable →
        volume (physicalInterval \ TypicalMass41 ε double40_wave D) ≤
          ENNReal.ofReal (C * Real.sqrt |ε|) :=
  (double40_wiener hh).typical_mass hh

end KAMDrift.MatrixNF
