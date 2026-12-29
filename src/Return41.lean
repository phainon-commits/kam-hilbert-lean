import FlowPlus41
import Evolution41
import Torus41

/-! One choice of mass and one change of variables for the equation,
its real-time evolution, the compact angle quotient and the spatial flows. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Topology

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
variable {c : Chain40 Ω δ γ γ₀ h e}

/-- All assertions share a single chain and the same positive shell. -/
structure Return41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h) (μ m ε : ℝ)
    (f : Frequency d → ℝ) : Prop where
  original : Original40 c μ m ε f
  reduced : ReducedFlow41 c hh m ε f
  joint : Continuous (fun p : ℝ × Point40 d => c.perturbed41 hh m p.1 p.2)
  unique : ∀ {z : Point40 d}, Shell40 m z → ∀ {y : ℝ → Point40 d}, y 0 = z →
    (∀ t, HasDerivAt y (Ω,target41 m ε f (y t).1 (y t).2) t) →
    y = fun t => c.perturbed41 hh m t z
  graph : ∀ {b : Frequency d} {x : Pair25}, Shell40 m (b,x) → ∀ s : ℝ,
    let a := angle41 Ω b s
    deriv (fun t => c.limit41 m (angle41 Ω b t) x) s +
      fderiv ℝ (c.limit41 m a) x (rowField41 δ 0 0 0 x) =
        target41 m ε f a (c.limit41 m a x)
  torus : ∀ {z : Point40 d}, Shell40 m z →
    ∃ E : TorusAngles41 d → State25 d,
      IsClosedEmbedding E ∧ IsCompact (Set.range E) ∧ E (base25 z.1,1) = projectPoint41 z ∧
      (∀ p, Shell40 m (z.1,(E p).2)) ∧
      (∀ t p, c.torusFlow41 hh m t (E p) = E (rotateTorus41 Ω δ t p)) ∧
      ∀ t, c.torusFlow41 hh m t '' Set.range E = Set.range E
  spatial : ∀ (a : ℕ → ℝ) (w : ℝ), FullSpatialFlows41 c hh a w m ε f

theorem Original40.return41 (o : Original40 c μ m ε f) {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) {B : ℝ} (hf : Wiener40 (2*h) f B) :
    Return41 c hh μ m ε f := by
  have hp : 0 < 2*h := by positivity
  have hd : Differentiable ℝ f := (hf.smooth hp).differentiable (by simp)
  exact ⟨o,r,c.perturbed41_continuous hh m,
    by
      intro z hz y hy₀ hy
      exact o.perturbed41_unique hh hd (hf.bound hp) hz hy₀ hy,
    by
      intro b x hz s
      exact o.graph_equation41 hh hd hz s,
    by
      intro z hz
      exact c.invariantTorus41_through hh o.pos hz,
    fun a w => r.fullSpatialFlows41 a w hd.continuous (hf.bound hp)⟩

/-- The mass is selected before any common diagonal frequencies are specified. -/
theorem Wiener40.kam41 {B : ℝ} (hf : Wiener40 (2*h) f B)
    (hm : 0 < μ) (hδ : speed39 μ 0 = δ) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg₀ : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*(16*(|4*μ*ε| * B)) ≤ 1)
    (heδ : 16*(|4*μ*ε| * B) ≤ 2*δ) :
    ∃ (c : Chain40 Ω δ γ γ₀ h (16*(|4*μ*ε| * B))) (m : ℝ), Return41 c hh μ m ε f := by
  obtain ⟨c,m,ho,r⟩ := hf.original_flow41 hm hδ hh hs hg h0 hg₀ ht heδ
  exact ⟨c,m,ho.return41 r hf⟩

/-- The two-frequency example uses the original sufficient smallness bound. -/
theorem double40_kam41 (hh : 0 < h) (hε : |ε| ≤ silver40_radius h) :
    ∃ (c : Chain40 silver40 (1/2) (1/24) (1/6) h (silver40_scale h * |ε|)) (m : ℝ),
      Return41 c hh silver40_mass m ε double40_wave := by
  obtain ⟨c,m,ho,r⟩ := double40_original_flow41 hh hε
  exact ⟨c,m,ho.return41 r (double40_wiener hh)⟩

end KAMDrift.MatrixNF

