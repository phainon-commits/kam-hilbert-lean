import Return40

/-! Pull back the original Hamiltonian without adding a counterterm.
The only compatibility condition for the model iteration is that the
initial corrected row already matches its jet at the chosen mass. -/
noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {d : ℕ} {Ω : Frequency d} {μ δ γ γ₀ h e : ℝ}
  {H : Point40 d → ℝ} (c : Chain40 Ω δ γ γ₀ h e)

def bare (μ : ℝ) (H : Point40 d → ℝ) : ℕ → Point40 d → ℝ
  | 0 => H
  | n+1 => pull40 μ Ω (c.G n) (bare μ H n)

theorem bare_model (hμ : 0 < μ) (hh : 0 < h)
    (hH : Model40 μ δ (c.corrected 0) H) (n : ℕ) :
    Model40 μ δ (c.corrected n) (c.bare μ H n) := by
  induction n with
  | zero => exact hH
  | succ n ih => exact c.advance hμ hh n ih

theorem bare_jet_limit (hμ : 0 < μ) (hh : 0 < h) (he : 0 ≤ e)
    (hH : Model40 μ δ (c.corrected 0) H) {z : Point40 d} (hz : Shell40 μ z) :
    Tendsto (fun n => fderiv ℝ (c.bare μ H n) z) atTop
      (𝓝 ((-δ) • fderiv ℝ (fun w : Point40 d => axis39 w.2) z)) :=
  c.jet_limit hh he (c.bare_model hμ hh hH) hz

private theorem run_untuned (μ : ℝ) (H : Point40 d → ℝ) (n : ℕ) :
    c.run μ (fun z => H z - c.correction * axis39 z.2) n = c.bare μ H n := by
  induction n with
  | zero =>
    rw [run,bare]
    funext z
    rw [tune40,sub_add_cancel]
  | succ n ih => rw [run,bare,ih]

theorem bare_energy (μ : ℝ) (H : Point40 d → ℝ) (n : ℕ)
    (b : Frequency d) (x : Pair25) (A : Frequency d →L[ℝ] ℝ) :
    -(c.bundle μ n (b,x,A)).2.2 Ω + H (b,c.physical μ b n x)/4 =
      -A Ω + c.bare μ H n (b,x)/4 := by
  have he := c.energy μ (fun z => H z - c.correction * axis39 z.2) n b x A
  rw [c.run_untuned,tune40,sub_add_cancel] at he
  exact he

theorem bare_full {L : Lin25 d} (hL : Common39 L) {b : Frequency d} {x u : Pair25}
    (hu : Rep37 L b x u) (μ ε r : ℝ) (f : Frequency d → ℝ)
    (n : ℕ) (A : Frequency d →L[ℝ] ℝ) :
    let y := c.physical μ b n x
    let B := (c.bundle μ n (b,x,A)).2.2
    ∃ v, Rep37 L b y v ∧
      -B Ω + form37 y v + quartic37 r y + ε*f b*contrastEnergy38 y =
      -A Ω + pairing21 ((-Complex.I) • u) x / 2 + pot39 (total37 x) 0 +
        quartic37 r x + c.bare μ (seedEnergy40 ε f) n (b,x)/4 := by
  obtain ⟨v,hv,he⟩ := c.physical_common (μ:=μ) hL hu n
  refine ⟨v,hv,?_⟩
  have h := c.bare_energy μ (seedEnergy40 ε f) n b x A
  simp only [seedEnergy40,form37,he,quartic37,c.physical_total] at h ⊢
  linear_combination h

end KAMDrift.MatrixNF.Chain40
