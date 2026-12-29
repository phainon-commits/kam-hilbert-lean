import ShellInv41
import Transport41

/-! The genuine reduced Hamiltonian flow at the selected mass, with the
angular translation retained. The common invariant energy was removed in
`seedEnergy40`. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}

def normalFlow41 (Ω : Frequency d) (m δ s : ℝ) (z : Point40 d) : Point40 d :=
  (angle41 Ω z.1 s,free41 m δ z.2 s)

theorem normalFlow41_zero (Ω : Frequency d) (m δ : ℝ) (z : Point40 d) :
    normalFlow41 Ω m δ 0 z = z := by
  cases z
  simp [normalFlow41,angle41,free41_zero]

theorem normalFlow41_add (Ω : Frequency d) (m δ s t : ℝ) (z : Point40 d) :
    normalFlow41 Ω m δ (s+t) z = normalFlow41 Ω m δ s (normalFlow41 Ω m δ t z) := by
  apply Prod.ext
  · change z.1 + (s+t) • Ω = (z.1 + t • Ω) + s • Ω
    rw [add_smul]
    abel
  · exact free41_add m δ z.2 s t

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

/-- The limit of `Chain40.physical`, retaining its original angular coordinate. -/
def chart41 (m : ℝ) (z : Point40 d) : Point40 d := (z.1,c.limit41 m z.1 z.2)

def unchart41 (hh : 0 < h) (m : ℝ) (z : Point40 d) : Point40 d :=
  (z.1,c.undo41 hh m z.1 z.2)

theorem chart41_unchart41 (hh : 0 < h) (m : ℝ) (z : Point40 d) :
    c.chart41 m (c.unchart41 hh m z) = z := by
  cases z
  simp only [chart41,unchart41,c.limit41_undo]

theorem unchart41_chart41 (hh : 0 < h) (m : ℝ) (z : Point40 d) :
    c.unchart41 hh m (c.chart41 m z) = z := by
  cases z
  simp only [chart41,unchart41,c.undo41_limit]

theorem chart41_shell (hh : 0 < h) {z : Point40 d} :
    Shell40 m (c.chart41 m z) ↔ Shell40 m z :=
  c.limit41_shell_iff hh

theorem chart41_continuous (hh : 0 < h) (m : ℝ) : Continuous (c.chart41 m) :=
  continuous_fst.prodMk (c.limit41_continuous hh m)

/-- Time evolution of the reduced Hamiltonian, from an arbitrary point of
the selected shell. Its group law holds for the underlying conjugated maps. -/
def perturbed41 (hh : 0 < h) (m s : ℝ) (z : Point40 d) : Point40 d :=
  c.chart41 m (normalFlow41 Ω m δ s (c.unchart41 hh m z))

theorem perturbed41_conjugacy (hh : 0 < h) (m s : ℝ) (z : Point40 d) :
    c.perturbed41 hh m s (c.chart41 m z) = c.chart41 m (normalFlow41 Ω m δ s z) := by
  rw [perturbed41,c.unchart41_chart41]

theorem perturbed41_zero (hh : 0 < h) (m : ℝ) (z : Point40 d) :
    c.perturbed41 hh m 0 z = z := by
  rw [perturbed41,normalFlow41_zero,c.chart41_unchart41]

theorem perturbed41_add (hh : 0 < h) (m s t : ℝ) (z : Point40 d) :
    c.perturbed41 hh m (s+t) z = c.perturbed41 hh m s (c.perturbed41 hh m t z) := by
  simp only [perturbed41,c.unchart41_chart41,normalFlow41_add]

theorem perturbed41_inverse (hh : 0 < h) (m s : ℝ) :
    Function.LeftInverse (c.perturbed41 hh m (-s)) (c.perturbed41 hh m s) := by
  intro z
  rw [← c.perturbed41_add,neg_add_cancel,c.perturbed41_zero]

theorem perturbed41_shell (hh : 0 < h) {z : Point40 d} (hz : Shell40 m z) (s : ℝ) :
    Shell40 m (c.perturbed41 hh m s z) := by
  have hu : Shell40 m (c.unchart41 hh m z) := (c.chart41_shell hh).mp (by
    simpa only [c.chart41_unchart41] using hz)
  exact (c.chart41_shell hh).mpr (hu.free41_mem δ s (angle41 Ω z.1 s))

end Chain40

variable {c : Chain40 Ω δ γ γ₀ h e}

theorem Original40.perturbed41_deriv (o : Original40 c μ m ε f) (hh : 0 < h) (he : 0 ≤ e)
    (hf : Differentiable ℝ f) {B : ℝ} (hB : ∀ b, |f b| ≤ B)
    {z : Point40 d} (hz : Shell40 m z) (s : ℝ) :
    HasDerivAt (fun t => c.perturbed41 hh m t z)
      (Ω,target41 m ε f (c.perturbed41 hh m s z).1 (c.perturbed41 hh m s z).2) s := by
  let x := c.undo41 hh m z.1 z.2
  have hx : Shell40 m (z.1,x) := (c.limit41_shell_iff hh).mp (by
    simpa only [x,c.limit41_undo] using hz)
  have hd := o.orbit41 hh he hf hB hx s
  exact (angle41_deriv Ω z.1 s).prodMk hd

/-- All-time flow with a two-sided normalizing chart on the balanced shell.
The chart and flow are defined by the actual chain and its inverse. -/
structure ReducedFlow41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h) (m ε : ℝ)
    (f : Frequency d → ℝ) : Prop where
  chart_shell : ∀ z, Shell40 m (c.chart41 m z) ↔ Shell40 m z
  left_inv : Function.LeftInverse (c.unchart41 hh m) (c.chart41 m)
  right_inv : Function.RightInverse (c.unchart41 hh m) (c.chart41 m)
  chart_continuous : Continuous (c.chart41 m)
  shell : ∀ {z}, Shell40 m z → ∀ s, Shell40 m (c.perturbed41 hh m s z)
  velocity : ∀ {z}, Shell40 m z → ∀ s, HasDerivAt (fun t => c.perturbed41 hh m t z)
    (Ω,target41 m ε f (c.perturbed41 hh m s z).1 (c.perturbed41 hh m s z).2) s
  hamiltonian : ∀ {b x}, Shell40 m (b,x) → HasFDerivAt (fun y => seedEnergy40 ε f (b,y)/4)
    (pairing21 ((-Complex.I) • target41 m ε f b x)) x
  conjugacy : ∀ s z, c.perturbed41 hh m s (c.chart41 m z) =
    c.chart41 m (normalFlow41 Ω m δ s z)
  time_zero : ∀ z, c.perturbed41 hh m 0 z = z
  time_add : ∀ s t z, c.perturbed41 hh m (s+t) z =
    c.perturbed41 hh m s (c.perturbed41 hh m t z)

theorem Original40.reducedFlow41 (o : Original40 c μ m ε f) (hh : 0 < h)
    {B : ℝ} (hf : Wiener40 (2*h) f B) : ReducedFlow41 c hh m ε f := by
  have hp : 0 < 2*h := by positivity
  have hd := (hf.smooth hp).differentiable (by simp)
  have he : 0 ≤ e := by simpa only [budget40_zero] using (o.sizes 0).p.nn
  exact {
    chart_shell := fun _ => c.chart41_shell hh
    left_inv := c.unchart41_chart41 hh m
    right_inv := c.chart41_unchart41 hh m
    chart_continuous := c.chart41_continuous hh m
    shell := fun hz s => c.perturbed41_shell hh hz s
    velocity := fun hz s => o.perturbed41_deriv hh he hd (hf.bound hp) hz s
    hamiltonian := fun hz => target41_hamiltonian hd hz
    conjugacy := c.perturbed41_conjugacy hh m
    time_zero := c.perturbed41_zero hh m
    time_add := c.perturbed41_add hh m }

theorem Wiener40.original_flow41 {B : ℝ} (hf : Wiener40 (2*h) f B)
    (hm : 0 < μ) (hδ : speed39 μ 0 = δ) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg₀ : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*(16*(|4*μ*ε| * B)) ≤ 1)
    (heδ : 16*(|4*μ*ε| * B) ≤ 2*δ) :
    ∃ (c : Chain40 Ω δ γ γ₀ h (16*(|4*μ*ε| * B))) (m : ℝ),
      Original40 c μ m ε f ∧ ReducedFlow41 c hh m ε f := by
  obtain ⟨c,m,ho⟩ := hf.original hm hδ hh hs hg h0 hg₀ ht heδ
  exact ⟨c,m,ho,ho.reducedFlow41 hh hf⟩

theorem double40_original_flow41 (hh : 0 < h) (hε : |ε| ≤ silver40_radius h) :
    ∃ (c : Chain40 silver40 (1/2) (1/24) (1/6) h (silver40_scale h * |ε|)) (m : ℝ),
      Original40 c silver40_mass m ε double40_wave ∧ ReducedFlow41 c hh m ε double40_wave := by
  obtain ⟨c,m,ho⟩ := double40_original hh hε
  exact ⟨c,m,ho,ho.reducedFlow41 hh (double40_wiener hh)⟩

end KAMDrift.MatrixNF
