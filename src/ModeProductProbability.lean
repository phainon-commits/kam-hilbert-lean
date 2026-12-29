import ModeBadProbability

/-! Product probability of the nonresonance parameter set. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace KAMModeSums

def unitParameterLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => unitIntervalLaw)

instance : IsProbabilityMeasure unitParameterLaw := by
  unfold unitParameterLaw
  infer_instance

theorem unitParameterLaw_marginal (i : ℕ) :
    unitParameterLaw.map (fun ξ => ξ i) = unitIntervalLaw :=
  Measure.infinitePi_map_eval (fun _ : ℕ => unitIntervalLaw) i

def parameterCube : Set (ℕ → ℝ) := univ.pi (fun _ => Icc 0 1)

theorem measurable_parameterCube : MeasurableSet parameterCube :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)

theorem unitParameterLaw_cube : unitParameterLaw parameterCube = 1 := by
  unfold unitParameterLaw parameterCube
  rw [Measure.infinitePi_pi_univ _ (fun _ => measurableSet_Icc)]
  have h : unitIntervalLaw (Icc (0:ℝ) 1) = 1 := by
    rw [unitIntervalLaw, Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
    norm_num
  simp only [h, tprod_one]

private def extendSupport (s : Finset ℕ) (x : s → ℝ) (j : ℕ) : ℝ :=
  if h : j ∈ s then x ⟨j,h⟩ else 0

private theorem measurable_extendSupport (s : Finset ℕ) : Measurable (extendSupport s) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j ∈ s
  · simpa only [extendSupport, dif_pos hj] using
      (measurable_pi_apply (⟨j,hj⟩ : s) : Measurable (fun x : s → ℝ => x ⟨j,hj⟩))
  · simp only [extendSupport, dif_neg hj]
    exact measurable_const

private theorem modeFrequency_restrict_extend (s : Finset ℕ) (k : ℕ → ℤ) (ξ : ℕ → ℝ) :
    modeFrequency s k (extendSupport s (s.restrict ξ)) = modeFrequency s k ξ := by
  unfold modeFrequency
  apply Finset.sum_congr rfl
  intro j hj
  simp only [extendSupport,dif_pos hj,Finset.restrict]

private theorem unitParameterLaw_resonanceEvent_eq (γ : ℝ) (k : ℕ →₀ ℤ) :
    unitParameterLaw (resonanceEvent γ k) =
      (Measure.pi fun _ : k.support => unitIntervalLaw)
        (extendSupport k.support ⁻¹' resonanceEvent γ k) := by
  have hS : MeasurableSet (extendSupport k.support ⁻¹' resonanceEvent γ k) :=
    (measurable_resonanceEvent γ k).preimage (measurable_extendSupport _)
  have he : cylinder k.support (extendSupport k.support ⁻¹' resonanceEvent γ k) =
      resonanceEvent γ k := by
    ext ξ
    simp only [cylinder,Set.mem_preimage,resonanceEvent,Set.mem_ofPred_eq,
      modeFrequency_restrict_extend]
  calc
    _ = unitParameterLaw (cylinder k.support (extendSupport k.support ⁻¹' resonanceEvent γ k)) :=
      congrArg unitParameterLaw he.symm
    _ = _ := Measure.infinitePi_cylinder (fun _ : ℕ => unitIntervalLaw) hS

private def insertSupport {n : ℕ} {s : Finset ℕ} (e : Fin (n+1) ≃ s) (p : Fin (n+1)) :
    ℝ × (Fin n → ℝ) ≃ᵐ (s → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) p).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) e)

private theorem insertSupport_measurePreserving {n : ℕ} {s : Finset ℕ}
    (e : Fin (n+1) ≃ s) (p : Fin (n+1)) :
    MeasurePreserving (insertSupport e p)
      (unitIntervalLaw.prod (Measure.pi fun _ : Fin n => unitIntervalLaw))
      (Measure.pi fun _ : s => unitIntervalLaw) :=
  (measurePreserving_piCongrLeft (fun _ : s => unitIntervalLaw) e).comp
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitIntervalLaw) p).symm _)

private theorem insertSupport_apply {n : ℕ} {s : Finset ℕ}
    (e : Fin (n+1) ≃ s) (p : Fin (n+1)) (u : ℝ) (r : Fin n → ℝ) (j : s) :
    insertSupport e p (u,r) j = Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) p u r (e.symm j) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : s => ℝ)
    (Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) p u r) (e.symm j)
  rw [e.apply_symm_apply] at h
  exact h

private theorem insertSupport_update {n : ℕ} {s : Finset ℕ} (e : Fin (n+1) ≃ s)
    (p : Fin (n+1)) (u : ℝ) (r : Fin n → ℝ) :
    extendSupport s (insertSupport e p (u,r)) =
      Function.update (extendSupport s (insertSupport e p (0,r))) (e p).1 u := by
  funext j
  by_cases hji : j = (e p).1
  · subst j
    rw [Function.update_self]
    rw [extendSupport,dif_pos (e p).property]
    change insertSupport e p (u,r) (e p) = u
    rw [insertSupport_apply,e.symm_apply_apply,Fin.insertNth_apply_same]
  · rw [Function.update_of_ne hji]
    by_cases hj : j ∈ s
    · simp only [extendSupport,dif_pos hj,insertSupport_apply]
      have hne : e.symm (⟨j,hj⟩ : s) ≠ p := by
        intro he
        apply hji
        have he' := congrArg e he
        rw [e.apply_symm_apply] at he'
        exact congrArg Subtype.val he'
      obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq hne
      rw [← hq,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
    · simp only [extendSupport,dif_neg hj]

theorem unitParameterLaw_resonance_coordinate (γ : ℝ) (k : ℕ →₀ ℤ)
    {i : ℕ} (hi : i ∈ k.support) :
    unitParameterLaw (resonanceEvent γ k) ≤
      ENNReal.ofReal (2*γ * ((index i)^8/(modeDivisor k.support k * |(k i:ℝ)|))) := by
  let n := k.support.card-1
  have hcard : 0 < k.support.card := Finset.card_pos.mpr ⟨i,hi⟩
  have hn : k.support.card = n+1 := by omega
  let e : Fin (n+1) ≃ k.support := (Finset.equivFinOfCardEq hn).symm
  let p := e.symm ⟨i,hi⟩
  have hp : (e p).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
  rw [unitParameterLaw_resonanceEvent_eq]
  apply measure_preimage_le_of_uniform_sections _ _
    (insertSupport_measurePreserving e p)
    ((measurable_resonanceEvent γ k).preimage (measurable_extendSupport _))
  intro r
  have hset : ((fun u => insertSupport e p (u,r)) ⁻¹'
        (extendSupport k.support ⁻¹' resonanceEvent γ k)) =
      (fun u => Function.update (extendSupport k.support (insertSupport e p (0,r))) i u) ⁻¹'
        resonanceEvent γ k := by
    ext u
    change extendSupport k.support (insertSupport e p (u,r)) ∈ resonanceEvent γ k ↔
      Function.update (extendSupport k.support (insertSupport e p (0,r))) i u ∈ resonanceEvent γ k
    rw [insertSupport_update e p u r,hp]
  rw [hset]
  exact resonance_section_measure γ k _ hi

theorem unitParameterLaw_resonanceEvent {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ →₀ ℤ) :
    unitParameterLaw (resonanceEvent γ k) ≤ ENNReal.ofReal (2*γ*latticeWeight k) := by
  by_cases hk : k = 0
  · simp [resonanceEvent,hk]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hk
  have hw : (index i)^8/(modeDivisor k.support k * |(k i:ℝ)|) ≤ latticeWeight k := by
    rw [← marked_term_eq_cutoff k.support k hi]
    exact Finset.single_le_sum (f := fun j => ∏ l ∈ k.support, rowWeight j l (k l))
      (fun j _ => Finset.prod_nonneg fun l _ => rowWeight_nonneg j l (k l)) hi
  exact (unitParameterLaw_resonance_coordinate γ k hi).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) hγ)))

theorem unitParameterLaw_bad_bound {γ : ℝ} (hγ : 0 ≤ γ) :
    unitParameterLaw (badResonanceParameters γ) ≤
      ENNReal.ofReal ((8*Real.exp (48/11))*γ) :=
  resonance_union_measure_bound unitParameterLaw hγ (unitParameterLaw_resonanceEvent hγ)

theorem unitParameterLaw_good_cube_bound {γ : ℝ} (hγ : 0 ≤ γ) :
    1 - ENNReal.ofReal ((8*Real.exp (48/11))*γ) ≤
      unitParameterLaw (parameterCube ∩ goodResonanceParameters γ) := by
  have hcube : unitParameterLaw parameterCubeᶜ = 0 := by
    rw [measure_compl measurable_parameterCube (measure_ne_top _ _), measure_univ,
      unitParameterLaw_cube, tsub_self]
  rw [inter_comm, measure_inter_conull hcube]
  unfold goodResonanceParameters
  rw [measure_compl (measurable_badResonanceParameters γ) (measure_ne_top _ _), measure_univ]
  exact tsub_le_tsub_left (unitParameterLaw_bad_bound hγ) _

theorem unitParameterLaw_good_cube_pos {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall : (8*Real.exp (48/11))*γ < 1) :
    0 < unitParameterLaw (parameterCube ∩ goodResonanceParameters γ) :=
  (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hsmall)).trans_le
    (unitParameterLaw_good_cube_bound hγ)

end KAMModeSums
