import PureLimit
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Sequences

/-! Closed relations for derivatives of actual time curves. -/

noncomputable section

open Filter
open scoped Topology
open KAMBruno

namespace KAMPure

variable {X Y E ι : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The relation that every labeled time curve has the specified derivative. -/
def orbitDerivativeRelation (orbit : X → ι → ℝ → E)
    (rhs : X × Y → ι → ℝ → E) : Set (X × Y) :=
  {p | ∀ i t, HasDerivAt (orbit p.1 i) (rhs p i t) t}

/-- Pointwise continuity of the curves and local uniform convergence of their
specified derivatives suffice for closedness. -/
theorem isClosed_orbitDerivativeRelation_of_local
    (orbit : X → ι → ℝ → E) (rhs : X × Y → ι → ℝ → E)
    (horbit : ∀ i t, Continuous fun x => orbit x i t)
    (hrhs : ∀ (u : ℕ → X × Y) (z : X × Y), Tendsto u atTop (𝓝 z) →
      ∀ i t, TendstoUniformlyOnFilter (fun n => rhs (u n) i) (rhs z i) atTop (𝓝 t)) :
    IsClosed (orbitDerivativeRelation orbit rhs) := by
  refine IsSeqClosed.isClosed ?_
  intro u z hu hz
  change ∀ i t, HasDerivAt (orbit z.1 i) (rhs z i t) t
  intro i t
  have hfirst : Tendsto (fun n => (u n).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hz
  have hfinite (n : ℕ) (s : ℝ) :
      HasDerivAt (orbit (u n).1 i) (rhs (u n) i s) s := by
    have hn := hu n
    change ∀ j a, HasDerivAt (orbit (u n).1 j) (rhs (u n) j a) a at hn
    exact hn i s
  exact hasDerivAt_of_tendstoUniformlyOnFilter (hrhs u z hz i t)
    (Eventually.of_forall fun p => hfinite p.1 p.2)
    (Eventually.of_forall fun s => ((horbit i s).tendsto z.1).comp hfirst)

/-- Joint continuity of the specified velocity in the parameters and time gives
the required local uniform convergence on the product filter. -/
theorem isClosed_orbitDerivativeRelation
    (orbit : X → ι → ℝ → E) (rhs : X × Y → ι → ℝ → E)
    (horbit : ∀ i t, Continuous fun x => orbit x i t)
    (hrhs : ∀ i, Continuous fun q : (X × Y) × ℝ => rhs q.1 i q.2) :
    IsClosed (orbitDerivativeRelation orbit rhs) := by
  apply isClosed_orbitDerivativeRelation_of_local orbit rhs horbit
  intro u z hz i t
  have hvar : Tendsto (fun p : ℕ × ℝ => (u p.1, p.2))
      (atTop ×ˢ 𝓝 t) (𝓝 (z, t)) :=
    (hz.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hfix : Tendsto (fun p : ℕ × ℝ => (z, p.2))
      (atTop ×ˢ 𝓝 t) (𝓝 (z, t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  have hvar' : Tendsto (fun p : ℕ × ℝ => rhs (u p.1) i p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (rhs z i t)) :=
    ((hrhs i).tendsto (z, t)).comp hvar
  have hfix' : Tendsto (fun p : ℕ × ℝ => rhs z i p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (rhs z i t)) :=
    ((hrhs i).tendsto (z, t)).comp hfix
  have hdist : Tendsto (fun p : ℕ × ℝ => dist (rhs z i p.2) (rhs (u p.1) i p.2))
      (atTop ×ˢ 𝓝 t) (𝓝 0) := by
    simpa only [dist_self] using hfix'.dist hvar'
  exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => (tendsto_order.mp hdist).2 ε hε

/-- The correction field supplies the residual in the actual derivative equation. -/
def orbitResidualRelation (orbit velocity : X → ι → ℝ → E)
    (correction : Y → ι → ℝ → E) : Set (X × Y) :=
  orbitDerivativeRelation orbit (fun p i t => velocity p.1 i t + correction p.2 i t)

theorem isClosed_orbitResidualRelation
    (orbit velocity : X → ι → ℝ → E) (correction : Y → ι → ℝ → E)
    (horbit : ∀ i t, Continuous fun x => orbit x i t)
    (hvelocity : ∀ i, Continuous fun q : X × ℝ => velocity q.1 i q.2)
    (hcorrection : ∀ i, Continuous fun q : Y × ℝ => correction q.1 i q.2) :
    IsClosed (orbitResidualRelation orbit velocity correction) := by
  unfold orbitResidualRelation
  apply isClosed_orbitDerivativeRelation _ _ horbit
  intro i
  have hx : Continuous (fun q : (X × Y) × ℝ => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hy : Continuous (fun q : (X × Y) × ℝ => q.1.2) :=
    continuous_snd.comp continuous_fst
  exact ((hvelocity i).comp (hx.prodMk continuous_snd)).add
    ((hcorrection i).comp (hy.prodMk continuous_snd))

/-- A separate velocity field can be constrained to be the value of an operator
whose graph is closed, including operators with a proper domain. -/
def orbitGraphStates (graph : Set (E × E)) (orbit principal : X → ι → ℝ → E) : Set X :=
  {x | ∀ i t, (orbit x i t, principal x i t) ∈ graph}

omit [NormedSpace ℝ E] in
theorem isClosed_orbitGraphStates
    (graph : Set (E × E)) (hgraph : IsClosed graph) (orbit principal : X → ι → ℝ → E)
    (horbit : ∀ i t, Continuous fun x => orbit x i t)
    (hprincipal : ∀ i t, Continuous fun x => principal x i t) :
    IsClosed (orbitGraphStates graph orbit principal) := by
  have heq : orbitGraphStates graph orbit principal =
      ⋂ i : ι, ⋂ t : ℝ, (fun x : X => (orbit x i t, principal x i t)) ⁻¹' graph := by
    ext x
    simp only [orbitGraphStates, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    hgraph.preimage ((horbit i t).prodMk (hprincipal i t))

/-- An a posteriori Newton iteration produces a limit whose labeled curves all
solve the exact derivative equation. A closed state constraint may retain the
values of a separately tracked principal part. -/
theorem relative_newton_closed_orbit [CompleteSpace X]
    {U : ℝ} (hU : 4 ≤ U) (x₀ : X) (target : Y)
    (states : Set X) (hstates : IsClosed states)
    (orbit velocity : X → ι → ℝ → E) (correction : Y → ι → ℝ → E)
    (horbit : ∀ i t, Continuous fun x => orbit x i t)
    (hvelocity : ∀ i, Continuous fun q : X × ℝ => velocity q.1 i q.2)
    (hcorrection : ∀ i, Continuous fun q : Y × ℝ => correction q.1 i q.2)
    (hzero : ∀ i t, correction target i t = 0)
    (P : ℕ → X → Prop) (err : ℕ → X → ℝ)
    (hP : P 0 x₀) (hstart : err 0 x₀ ≤ residualCap U 0)
    (hcert : ∀ n x, P n x → x ∈ states ∧ ∃ y : Y,
      (∀ i t, HasDerivAt (orbit x i) (velocity x i t + correction y i t) t) ∧
        dist y target ≤ err n x)
    (hstep : ∀ n x, P n x → dist x₀ x ≤ 2 * stepCap U 0 →
      err n x ≤ residualCap U n → ∃ x' : X, P (n + 1) x' ∧
        dist x x' ≤ Real.exp (newtonSchedule U n / 4) * err n x ∧
        err (n + 1) x' ≤ Real.exp (newtonSchedule U n / 4) *
          ((err n x)^2 + residualCap U n * err n x)) :
    ∃ (z : X) (x : ℕ → X), z ∈ states ∧
      (∀ i t, HasDerivAt (orbit z i) (velocity z i t) t) ∧
      x 0 = x₀ ∧ Tendsto x atTop (𝓝 z) ∧
      ∀ n, P n (x n) ∧ err n (x n) ≤ residualCap U n ∧ dist (x n) z ≤ 2 * stepCap U n := by
  let G : Set (X × Y) := Prod.fst ⁻¹' states ∩ orbitResidualRelation orbit velocity correction
  have hG : IsClosed G := (hstates.preimage continuous_fst).inter
    (isClosed_orbitResidualRelation orbit velocity correction horbit hvelocity hcorrection)
  have hcert' (n : ℕ) (x : X) (hx : P n x) : ∃ y : Y, (x, y) ∈ G ∧
      dist y target ≤ err n x := by
    obtain ⟨hs, y, hy, hd⟩ := hcert n x hx
    exact ⟨y, ⟨hs, hy⟩, hd⟩
  obtain ⟨z, x, hz, hx, hlim, htail⟩ :=
    relative_newton_closed_equation hU x₀ target G hG P err hP hstart hcert' hstep
  change z ∈ states ∧
    (∀ i t, HasDerivAt (orbit z i) (velocity z i t + correction target i t) t) at hz
  refine ⟨z, x, hz.1, ?_, hx, hlim, htail⟩
  intro i t
  simpa only [hzero i t, add_zero] using hz.2 i t

end KAMPure
