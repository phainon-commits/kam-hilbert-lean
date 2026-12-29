import Energy40
import Differential40
import QuadraticTail40
import Double40
import AxialJet40
import Shell40

/-! A single real counterterm for the original input. Each member of the
sequence is an actual pullback of the same tuned Hamiltonian. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ ε : ℝ} {f : Frequency d → ℝ}
open Filter Topology

theorem Chain40.bundle_shell (c : Chain40 Ω δ γ γ₀ h e) {b : Frequency d} {x : Pair25}
    (hz : Shell40 μ (b,x)) (n : ℕ) (A : Frequency d →L[ℝ] ℝ) :
    c.bundle μ n (b,x,A) = (b,c.physical μ b n x,A) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let F := scale40 μ (c.G n).p
    let B := scale40 μ (c.G n).q
    let C := scale40 μ (c.G n).t
    have he : tripleAction40 F B C b x A = A := by
      simp only [tripleAction40,action39,axisAction40,axisEnergy40,shadow39,basis39_contrast]
      simp only [
        axisMap40,im39_twist,turnI39,contrastEnergy38,axisFlow40_axis,axisFlow40_im,axisFlow40_re,
        hz.2.1,hz.2.2.1,hz.2.2.2,mul_zero,sub_zero,add_zero,zero_smul]
    change c.bundle μ n (b,tripleMap40 F B C (b,x),tripleAction40 F B C b x A) = _
    rw [he]
    exact ih (hz.move (c.G n))

def Normal40 (c : Chain40 Ω δ γ γ₀ h e) (μ ε : ℝ) (f : Frequency d → ℝ) : Prop :=
  c.P 0 = sourceRow40 μ ε f ∧ c.Q 0 = unit40 d ∧ c.ζ 0 = 0 ∧
  |c.correction| ≤ 256*(1+|δ|)*(toll40 γ γ₀ (h/2)*e)^2 ∧
  (∀ n, Model40 μ δ (c.corrected n) (c.run μ (seedEnergy40 ε f) n)) ∧
  (∀ n, Size40 (width40 h n) (c.corrected n) (budget40 e n)) ∧
  ∀ z : Point40 d, Shell40 μ z →
    Tendsto (fun n => fderiv ℝ (c.run μ (seedEnergy40 ε f) n) z) atTop
      (𝓝 ((-δ) • fderiv ℝ (fun w : Point40 d => axis39 w.2) z))

theorem return40 (hm : 0 < μ) (hδ : speed39 μ 0 = δ) (hf : Differentiable ℝ f)
    (hp : Size40 (2*h) (sourceRow40 μ ε f) (e/16)) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg₀ : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1) :
    ∃ c : Chain40 Ω δ γ γ₀ h e, Normal40 c μ ε f := by
  have he : 0 ≤ e := by linarith [hp.p.nn]
  obtain ⟨c,hp₀,hq₀⟩ := hp.chain hh hs hg h0 hg₀ ht
  have ha : (c.P 0).p = fun _ => 0 := by rw [hp₀]; rfl
  have hH : Model40 μ δ (c.P 0) (seedEnergy40 ε f) := by
    rw [hp₀,← hδ]
    exact seedEnergy40_model hf μ ε
  have hm' := c.model hm hh hq₀ hH
  exact ⟨c,hp₀,hq₀,c.scalar_zero hh ha,c.correction_quadratic hh hg hg₀ he ht ha,
    hm',c.corrected_le hh he,fun _ hz => c.jet_limit hh he hm' hz⟩

theorem Wiener40.normal {B : ℝ} (hf : Wiener40 (2*h) f B)
    (hm : 0 < μ) (hδ : speed39 μ 0 = δ) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg₀ : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*(16*(|4*μ*ε| * B)) ≤ 1) :
    ∃ c : Chain40 Ω δ γ γ₀ h (16*(|4*μ*ε| * B)), Normal40 c μ ε f := by
  apply return40 hm hδ ((hf.smooth (by positivity)).differentiable (by simp)) _ hh hs hg h0 hg₀ ht
  exact (hf.sourceRow μ ε).relax le_rfl (by linarith)

theorem double40_normal (hh : 0 < h) (hε : |ε| ≤ silver40_radius h) :
    ∃ c : Chain40 silver40 (1/2) (1/24) (1/6) h (silver40_scale h * |ε|),
      Normal40 c silver40_mass ε double40_wave :=
  return40 silver40_mass_pos silver40_gap
    (((double40_wiener hh).smooth (by positivity)).differentiable (by simp))
    (double40_size ε hh) hh silver40_safe (by norm_num) silver40_free (by norm_num)
    (silver40_small hh hε)

end KAMDrift.MatrixNF
