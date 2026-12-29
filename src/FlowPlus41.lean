import GraphEquation41
import FlowUnique41

/-! The reduced group action is jointly continuous in real time and the
initial state. Its directional graph equation is in GraphEquation41. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ}

theorem normalFlow41_continuous (Ω : Frequency d) (m δ : ℝ) :
    Continuous (fun p : ℝ × Point40 d => normalFlow41 Ω m δ p.1 p.2) := by
  have ha : Continuous (fun p : ℝ × Point40 d => angle41 Ω p.2.1 p.1) :=
    (continuous_fst.comp continuous_snd).add (continuous_fst.smul continuous_const)
  have ht : Continuous (fun p : ℝ × Point40 d => -δ/(4*m)*p.1) :=
    continuous_const.mul continuous_fst
  have hx : Continuous (fun p : ℝ × Point40 d => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hb : Continuous (fun p : ℝ × Point40 d => free41 m δ p.2.2 p.1) := by
    have hcomp := axisFlow40_smooth.continuous.comp (ht.prodMk hx)
    simpa only [Function.comp_def,free41] using! hcomp
  exact ha.prodMk hb

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

theorem unchart41_continuous (hh : 0 < h) (m : ℝ) : Continuous (c.unchart41 hh m) :=
  continuous_fst.prodMk (c.front_limit_continuous41 hh m)

theorem perturbed41_continuous (hh : 0 < h) (m : ℝ) :
    Continuous (fun p : ℝ × Point40 d => c.perturbed41 hh m p.1 p.2) :=
  (c.chart41_continuous hh m).comp ((normalFlow41_continuous Ω m δ).comp
    (continuous_fst.prodMk ((c.unchart41_continuous hh m).comp continuous_snd)))

end Chain40
end KAMDrift.MatrixNF
