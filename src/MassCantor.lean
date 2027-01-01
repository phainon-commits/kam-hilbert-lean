import PhysicalMeasure
import Mathlib.Topology.Perfect
import Mathlib.MeasureTheory.Measure.Regular

/-! The good physical masses contain a compact perfect nowhere dense set
of positive measure. It can avoid a prescribed countable set of gaps. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Set
open scoped ENNReal

variable {h B ε : ℝ} {f : Frequency 2 → ℝ} {D K : Set ℝ}

theorem physicalInterval_length :
    volume physicalInterval = ENNReal.ofReal (1/(2 * Real.sqrt 2)) := by
  unfold physicalInterval windingCenter
  rw [Real.volume_Icc]
  congr 1
  ring

theorem typical_empty_interior (hK : K ⊆ TypicalMass41 ε f D)
    (hD : (1/2 : ℝ) ∈ D) : interior K = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm)
  obtain ⟨n,hn,_,hnr⟩ := (hK (interior_subset hm)).2.1 r hr
  have hnm : n ∈ Metric.ball m r := by rwa [Metric.mem_ball,Real.dist_eq]
  exact (hK (hr' hnm)).2.2 _ hD hn.2

theorem typical_compact {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hD : (1/2 : ℝ) ∈ D) (he : volume (physicalInterval \ TypicalMass41 ε f D) ≤
      ENNReal.ofReal a) :
    ∃ K : Set ℝ, K ⊆ physicalInterval ∩ TypicalMass41 ε f D ∧
      IsCompact K ∧ Perfect K ∧ interior K = ∅ ∧
      volume (physicalInterval \ K) ≤ ENNReal.ofReal (a+b) := by
  obtain ⟨U,hsub,ho,hu⟩ := (physicalInterval \ TypicalMass41 ε f D).exists_isOpen_le_add
    volume (ENNReal.ofReal_pos.mpr hb).ne'
  have hk : IsCompact (physicalInterval \ U) := isCompact_Icc.diff ho
  obtain ⟨V,K,hV,hK,heq⟩ := exists_countable_union_perfect_of_isClosed hk.isClosed
  have hsmall : K ⊆ physicalInterval \ U := by rw [heq]; exact subset_union_right
  have hgood : K ⊆ TypicalMass41 ε f D := by
    intro x hx
    by_contra hn
    exact (hsmall hx).2 (hsub ⟨(hsmall hx).1,hn⟩)
  refine ⟨K,fun _ hx => ⟨(hsmall hx).1,hgood hx⟩,hk.of_isClosed_subset hK.closed hsmall,
    hK,typical_empty_interior hgood hD,?_⟩
  have hcov : physicalInterval \ K ⊆ U ∪ V := by
    rintro x ⟨hx,hxK⟩
    by_cases hxu : x ∈ U
    · exact Or.inl hxu
    · have hv : x ∈ physicalInterval \ U := ⟨hx,hxu⟩
      rw [heq] at hv
      exact Or.inr (hv.resolve_right hxK)
  apply (measure_mono hcov).trans
  apply (measure_union_le _ _).trans
  rw [hV.measure_zero volume,add_zero,ENNReal.ofReal_add ha hb.le]
  exact hu.trans (add_le_add he le_rfl)

theorem physical_positive {a : ℝ} (ha : a < 1 / (2 * Real.sqrt 2))
    (he : volume (physicalInterval \ K) ≤ ENNReal.ofReal a) : 0 < volume K := by
  have hi : volume (physicalInterval \ K) < volume physicalInterval := by
    rw [physicalInterval_length]
    exact lt_of_le_of_lt he ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ha)
  by_contra! h
  have hcov : physicalInterval ⊆ (physicalInterval \ K) ∪ K := by
    intro x hx
    by_cases h' : x ∈ K
    · exact Or.inr h'
    · exact Or.inl ⟨hx,h'⟩
  have hu := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
  rw [le_antisymm h (zero_le _),add_zero] at hu
  exact hi.not_ge hu

/-- The constant and threshold are independent of the prescribed countable
list of forbidden exact gaps. The approximating shells all realize gap 1/2. -/
theorem Wiener40.mass_cantor (hf : Wiener40 (2*h) f B) (hh : 0 < h) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < |ε| → |ε| ≤ η →
      ∀ D : Set ℝ, D.Countable →
        ∃ K : Set ℝ, K ⊆ physicalInterval ∩ TypicalMass41 ε f (insert (1/2) D) ∧
          IsCompact K ∧ Perfect K ∧ interior K = ∅ ∧ 0 < volume K ∧
          volume (physicalInterval \ K) ≤ ENNReal.ofReal (C * Real.sqrt |ε|) := by
  obtain ⟨C,η,hC,hη,he⟩ := hf.typical_mass hh
  let A := C + 1
  let r := (1/8 : ℝ) / A
  have ha : 0 < A := by dsimp [A]; positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨A,min η (r^2),ha,by positivity,?_⟩
  intro ε hp hb D hD
  have hE := he ε hp (le_min_iff.mp hb).1 _ (hD.insert (1/2))
  have hs := Real.sqrt_pos.mpr hp
  obtain ⟨K,hK,hc,ht,hi,hv⟩ := typical_compact (by positivity) hs
    (Set.mem_insert _ _) hE
  have he' : volume (physicalInterval \ K) ≤ ENNReal.ofReal (A * Real.sqrt |ε|) := by
    simpa only [A,add_mul,one_mul] using hv
  refine ⟨K,hK,hc,ht,hi,physical_positive ?_ he',he'⟩
  have hs' : Real.sqrt |ε| ≤ r := (Real.sqrt_le_iff).mpr ⟨hr.le,(le_min_iff.mp hb).2⟩
  have hu : A * Real.sqrt |ε| ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp hs'
  apply lt_of_le_of_lt hu
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end KAMDrift.MatrixNF
