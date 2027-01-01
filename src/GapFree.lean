import GapClasses
import MassCantor

/-! Full gap classification on the nonresonant Cantor sets. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {Ω : Frequency d} {δ τ m ε : ℝ} {f : Frequency d → ℝ}

def GapIndependent41 (Ω : Frequency d) (δ : ℝ) : Prop :=
  ∀ k : Mode d, ∀ n : ℤ, mode k Ω + (n:ℝ)*δ = 0 → k = 0 ∧ n = 0

def labelRelations41 (Ω : Frequency d) : Set ℝ :=
  range (fun p : Mode d × ℤ => -mode p.1 Ω / (p.2:ℝ))

theorem labelRelations_countable (Ω : Frequency d) : (labelRelations41 Ω).Countable :=
  Set.countable_range _

theorem silver40_label_independent (h : δ ∉ labelRelations41 silver40) :
    GapIndependent41 silver40 δ := by
  intro k n he
  by_cases hn : n = 0
  · refine ⟨?_,hn⟩
    by_contra hk
    apply silver40_free.mode_ne37 (by norm_num) hk
    simpa only [hn,Int.cast_zero,zero_mul,add_zero] using he
  · exfalso
    apply h
    refine ⟨(k,n),?_⟩
    change -mode k silver40 / (n:ℝ) = δ
    apply (div_eq_iff (by exact_mod_cast hn : (n:ℝ) ≠ 0)).mpr
    linarith only [he]

private theorem mode_combined (Ω : Frequency d) (l k : Mode d) (j : ℤ) :
    mode (fun i => 2*l i + 2*j*k i) Ω = 2*mode l Ω + 2*(j:ℝ)*mode k Ω := by
  unfold mode
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  push_cast
  ring

theorem FixedGap41.independent_class (H : FixedGap41 Ω δ m ε f)
    (hδ : GapIndependent41 Ω δ) :
    FixedGap41 Ω τ m ε f ↔ ∃ k : Mode d,
      τ = δ + 2*mode k Ω ∨ τ = -δ + 2*mode k Ω := by
  constructor
  · intro G
    obtain ⟨k,n,hn⟩ := H.necessary G
    obtain ⟨l,j,hj⟩ := G.necessary H
    have hp := (hδ (fun i => 2*l i + 2*j*k i) (j*n - 1) (by
      rw [mode_combined]
      push_cast
      rw [hn] at hj
      linarith only [hj])).2
    have hd : n ∣ (1 : ℤ) := ⟨j,by rw [mul_comm]; exact (sub_eq_zero.mp hp).symm⟩
    have hu : |n| = 1 := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hd)
    refine ⟨k,?_⟩
    have hs : n = 1 ∨ n = -1 := by
      rcases le_total 0 n with h|h
      · rw [abs_of_nonneg h] at hu
        exact Or.inl hu
      · rw [abs_of_nonpos h] at hu
        exact Or.inr (by omega)
    rcases hs with rfl|rfl
    · left
      rw [hn,Int.cast_one,one_mul,add_comm]
    · right
      rw [hn,Int.cast_neg,Int.cast_one,neg_one_mul,add_comm]
  · rintro ⟨k,hk|hk⟩
    · exact H.shift (-k) (by rw [gap_neg_mode,hk]; ring)
    · exact H.neg.shift (-k) (by rw [gap_neg_mode,hk]; ring)

/-- Every shell in the set has an incommensurate normal gap. The formula
lists all its presentations, even by nonlinear periodic homeomorphisms. -/
def FreeMass41 (m ε : ℝ) (g : Frequency 2 → ℝ) : Prop :=
  m ∈ WoundLimit41 ε g ∧ ¬ FixedGap41 silver40 (1/2) m ε g ∧
  ∃ δ ∈ labelInterval, TrackedMass41 silver40 δ m ε g ∧ GapIndependent41 silver40 δ ∧
    ∀ τ : ℝ, FixedGap41 silver40 τ m ε g ↔
      ∃ k : Mode 2, τ = δ + 2*mode k silver40 ∨ τ = -δ + 2*mode k silver40

theorem Wiener40.free_mass_cantor {h B : ℝ} {g : Frequency 2 → ℝ}
    (hf : Wiener40 (2*h) g B) (hh : 0 < h) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < |ε| → |ε| ≤ η →
      ∃ K : Set ℝ, K ⊆ physicalInterval ∧ IsCompact K ∧ Perfect K ∧
        interior K = ∅ ∧ 0 < volume K ∧
        volume (physicalInterval \ K) ≤ ENNReal.ofReal (C * Real.sqrt |ε|) ∧
        ∀ m ∈ K, FreeMass41 m ε g := by
  obtain ⟨C,η,hC,hη,he⟩ := hf.mass_cantor hh
  refine ⟨C,η,hC,hη,?_⟩
  intro ε hp hb
  obtain ⟨K,hK,hc,ht,hi,hv,hb'⟩ := he ε hp hb _ (labelRelations_countable silver40)
  refine ⟨K,fun _ h => (hK h).1,hc,ht,hi,hv,hb',?_⟩
  intro m hm
  have ha := (hK hm).2
  obtain ⟨δ,hd,H⟩ := ha.1
  have hδ := silver40_label_independent (δ := δ)
    (fun he' => ha.2.2 _ (Set.mem_insert_of_mem _ he') H.fixed)
  exact ⟨ha.2.1,ha.2.2 _ (Set.mem_insert _ _),δ,hd,H,hδ,fun _ => H.fixed.independent_class hδ⟩

end KAMDrift.MatrixNF
