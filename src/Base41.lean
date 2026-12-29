import Uniform41

/-! Joint continuity and periodic descent in the angular variable.
The chosen lift of a torus point does not affect the answer. -/
noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

theorem physical_continuous41 (μ : ℝ) (n : ℕ) :
    Continuous (fun z : Point40 d => c.physical μ z.1 n z.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih => exact ih.comp ((c.solve n).move_diff μ).continuous

theorem limit41_continuous (hh : 0 < h) (μ : ℝ) :
    Continuous (fun z : Point40 d => c.limit41 μ z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have ht := (c.uniform41 hh μ (total37 z.2+1)).continuousOn
    (Eventually.of_forall (fun n => (c.physical_continuous41 μ n).continuousOn)).frequently
  exact ht.continuousAt ((total37_continuous.comp continuous_snd).tendsto z |>.eventually
    (ge_mem_nhds (show total37 z.2 < total37 z.2 + 1 by linarith)))

theorem physical_periodic41 (μ : ℝ) {b u : Frequency d} (hb : base25 b = base25 u) (n : ℕ) :
    c.physical μ b n = c.physical μ u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux {ρ E : ℝ} {f : Frequency d → ℝ} (hf : Wiener40 ρ f E) :
        scale40 μ f b = scale40 μ f u := by
      obtain ⟨S,_,hS,_⟩ := hf
      unfold scale40
      rw [← hS b,← hS u,hb]
    rw [physical,physical,ih,aux (c.g n).p,aux (c.g n).q,aux (c.g n).t]

theorem limit41_periodic (μ : ℝ) {b u : Frequency d} (hb : base25 b = base25 u) :
    c.limit41 μ b = c.limit41 μ u := by
  funext y
  simp only [limit41,c.physical_periodic41 μ hb]

def torus41 (μ : ℝ) (q : Ang25 d) :=
  c.limit41 μ (Function.surjInv (baseCircle19_surj d) q)

theorem torus41_base (μ : ℝ) (b : Frequency d) :
    c.torus41 μ (base25 b) = c.limit41 μ b :=
  c.limit41_periodic μ (Function.surjInv_eq (baseCircle19_surj d) (base25 b))

theorem torus41_continuous (hh : 0 < h) (μ : ℝ) :
    Continuous (fun z : Ang25 d × Pair25 => c.torus41 μ z.1 z.2) := by
  have hq : IsOpenQuotientMap (Prod.map (@base25 d) (id : Pair25 → Pair25)) :=
    (baseCircle19_quotient d).prodMap IsOpenQuotientMap.id
  apply hq.continuous_comp_iff.mp
  change Continuous (fun z : Point40 d => c.torus41 μ (base25 z.1) z.2)
  simp_rw [torus41_base]
  exact c.limit41_continuous hh μ

end KAMDrift.MatrixNF.Chain40
