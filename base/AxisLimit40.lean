import AxisShell40

/-! For fixed input x all components of the pullback remain in the complex
span of the two initial components. The common spatial generator has a
continuous representative on this finite-dimensional space, even when
it has no bounded extension to the full Hilbert space. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {d : ℕ} {L : Lin25 d} {b : Frequency d} {x u y : Pair25}

/-- The complex common domain contains the whole span of each admissible pair. -/
theorem Common39.span_rep (hL : Common39 L) (hu : Rep37 L b x u)
    {z : Space25} (hz : z ∈ Submodule.span ℂ (Set.range x)) :
    ∃ w : Space25, ∀ k, w k = L b 0 z k := by
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    refine ⟨u j,fun k => ?_⟩
    rw [hu]
    fin_cases j
    · rfl
    · exact (hL.2 _ _ _).symm
  | zero =>
    refine ⟨0,fun k => ?_⟩
    simpa using (hL.1.scale37 b 0 0 0 k).symm
  | add v w _ _ hv hw =>
    obtain ⟨a,ha⟩ := hv
    obtain ⟨d,hd⟩ := hw
    refine ⟨a+d,fun k => ?_⟩
    simp only [lp.coeFn_add,Pi.add_apply,ha,hd]
    simpa using (hL.1 b 0 v w 1 k).symm
  | smul c v _ hv =>
    obtain ⟨a,ha⟩ := hv
    refine ⟨c • a,fun k => ?_⟩
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ha,hL.1.scale37]

/-- The restriction is continuous, with no claim about a uniform bound
as the input span varies. -/
theorem Common39.span_operator (hL : Common39 L) (hu : Rep37 L b x u) :
    let S := Submodule.span ℂ (Set.range x)
    ∃ A : S →L[ℂ] Space25, ∀ z : S, ∀ j k, A z k = L b j z k := by
  let S := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  have h (v : S) : ∃ w : Space25, ∀ k, w k = L b 0 v k := hL.span_rep hu v.property
  choose a ha using h
  let A : S →ₗ[ℂ] Space25 :=
    { toFun := a
      map_add' := by
        intro v w
        apply lp.ext
        funext k
        simp only [lp.coeFn_add,Pi.add_apply,ha,Submodule.coe_add]
        simpa using hL.1 b 0 v w 1 k
      map_smul' := by
        intro c v
        apply lp.ext
        funext k
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ha,Submodule.coe_smul,
          RingHom.id_apply,hL.1.scale37] }
  refine ⟨⟨A,A.continuous_of_finiteDimensional⟩,fun v j k => ?_⟩
  change a v k = _
  rw [ha]
  fin_cases j
  · rfl
  · exact hL.2 _ _ _

section
variable {S : Submodule ℂ Space25}

private theorem had_mem40 (hx : ∀ j, x j ∈ S) : ∀ j, had40 x j ∈ S := by
  intro j
  fin_cases j
  · exact S.smul_mem _ (S.add_mem (hx 0) (hx 1))
  · exact S.smul_mem _ (S.sub_mem (hx 0) (hx 1))

private theorem basis_mem40 (hx : ∀ j, x j ∈ S) : ∀ j, basis39 x j ∈ S := by
  intro j
  fin_cases j
  · exact S.smul_mem _ (S.add_mem (hx 0) (S.smul_mem _ (hx 1)))
  · exact S.smul_mem _ (S.sub_mem (S.smul_mem _ (hx 0)) (hx 1))

private theorem twist_mem40 (r : ℝ) (hx : ∀ j, x j ∈ S) : ∀ j, twist39 r x j ∈ S := by
  intro j
  rw [twist39_apply]
  exact S.smul_mem _ (hx j)

theorem tripleFlow40_mem (r s t : ℝ) (hx : ∀ j, x j ∈ S) :
    ∀ j, tripleFlow40 r s t x j ∈ S :=
  basis_mem40 (twist_mem40 s (basis_mem40 (twist_mem40 r
    (had_mem40 (twist_mem40 t (had_mem40 hx))))))

end

namespace Chain40
variable {Ω : Frequency d} {δ γ γ₀ h e μ : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

theorem physical_mem {S : Submodule ℂ Space25} (μ : ℝ) (b : Frequency d)
    (hx : ∀ j, x j ∈ S) (n : ℕ) : ∀ j, c.physical μ b n x j ∈ S := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [physical,Function.comp_apply]
    exact ih (tripleFlow40_mem _ _ _ hx)

theorem physical_limit_common (hL : Common39 L) (hu : Rep37 L b x u)
    (hc : Tendsto (fun n => c.physical μ b n x) atTop (𝓝 y)) :
    ∃ v, Rep37 L b y v ∧ pairing21 ((-Complex.I) • v) y =
      pairing21 ((-Complex.I) • u) x := by
  let S := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  have hx (j : Fin 2) : x j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  have ht (j : Fin 2) : Tendsto (fun n => c.physical μ b n x j) atTop (𝓝 (y j)) :=
    tendsto_pi_nhds.mp hc j
  have hy (j : Fin 2) : y j ∈ S :=
    S.closed_of_finiteDimensional.mem_of_tendsto (ht j)
      (Eventually.of_forall fun n => c.physical_mem μ b hx n j)
  obtain ⟨A,hA⟩ := hL.span_operator hu
  let v : Pair25 := fun j => A ⟨y j,hy j⟩
  let w : ℕ → Pair25 := fun n j => A ⟨c.physical μ b n x j,c.physical_mem μ b hx n j⟩
  have hw : Tendsto w atTop (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hz : Tendsto (fun n => (⟨c.physical μ b n x j,c.physical_mem μ b hx n j⟩ : S))
        atTop (𝓝 (⟨y j,hy j⟩ : S)) := tendsto_subtype_rng.mpr (ht j)
    exact (A.continuous.tendsto _).comp hz
  refine ⟨v,fun j k => hA _ j k,?_⟩
  have hq (n : ℕ) : pairing21 ((-Complex.I) • w n) (c.physical μ b n x) =
      pairing21 ((-Complex.I) • u) x := by
    obtain ⟨z,hz,he⟩ := c.physical_common (μ:=μ) hL hu n
    have he' : w n = z := by
      funext j
      apply lp.ext
      funext k
      rw [hz]
      exact hA _ j k
    rw [he',he]
  have hp : Continuous (fun p : Pair25 × Pair25 =>
      pairing21 ((-Complex.I) • p.1) p.2) := by
    simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply]
    fun_prop
  have hh := (hp.tendsto _).comp (hw.prodMk_nhds hc)
  simp only [Function.comp_def,hq] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

end Chain40
end KAMDrift.MatrixNF
