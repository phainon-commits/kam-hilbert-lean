import GapCharacters
import GapOscillations
import GapSymmetry

/-! Exact classification at the prescribed half gap. Both directions
allow arbitrary periodic homeomorphisms in the definition of FixedGap41. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ τ m ε : ℝ} {f : Frequency d → ℝ}

theorem gap_neg_mode (k : Mode d) (Ω : Frequency d) :
    mode (-k) Ω = - mode k Ω := by
  simp [mode,Finset.sum_neg_distrib]

theorem gapSpectrum41_lattice (h : τ ∈ gapSpectrum41 Ω δ) :
    ∃ (k : Mode d) (n : ℤ), τ = 2*mode k Ω + (n:ℝ)*δ := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨ι,I,k,n,c,hc⟩ := gap_sample_approx Ω δ F
  let w (i : ι) := mode (k i) Ω + (n i : ℝ)*δ/2
  obtain ⟨i,_,hi⟩ := pure_frequency_mem (@Finset.univ ι I) c w (-τ/2) (by
    intro t
    have hh := hc t
    rw [hF] at hh
    exact hh)
  refine ⟨-k i,-n i,?_⟩
  rw [gap_neg_mode,Int.cast_neg]
  unfold w at hi
  linarith only [hi]

theorem FixedGap41.necessary (H : FixedGap41 Ω δ m ε f)
    (G : FixedGap41 Ω τ m ε f) :
    ∃ (k : Mode d) (n : ℤ), τ = 2*mode k Ω + (n:ℝ)*δ :=
  gapSpectrum41_lattice (H.spectrum G)

/-- Every possible label at one mass is listed. -/
theorem FixedGap41.half_class {g : Frequency 2 → ℝ}
    (H : FixedGap41 silver40 (1/2) m ε g) :
    FixedGap41 silver40 τ m ε g ↔
      ∃ k : Mode 2, τ = 1/2 + 2*mode k silver40 ∨ τ = -(1/2) + 2*mode k silver40 := by
  constructor
  · intro G
    exact half_winding_class (H.necessary G) (G.necessary H)
  · rintro ⟨k,hk|hk⟩
    · exact H.shift (-k) (by rw [gap_neg_mode,hk]; ring)
    · exact H.neg.shift (-k) (by rw [gap_neg_mode,hk]; ring)

theorem TrackedMass41.half_iff {g : Frequency 2 → ℝ}
    (H : TrackedMass41 silver40 τ m ε g) :
    FixedGap41 silver40 (1/2) m ε g ↔
      ∃ k : Mode 2, τ = 1/2 + 2*mode k silver40 ∨ τ = -(1/2) + 2*mode k silver40 := by
  constructor
  · exact fun G => G.half_class.mp H.fixed
  · rintro ⟨k,hk|hk⟩
    · exact H.shift k hk
    · simpa only [neg_neg] using (H.shift k hk).neg

end KAMDrift.MatrixNF
