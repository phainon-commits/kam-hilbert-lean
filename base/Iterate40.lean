import Action40
import Tail40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {μ δ γ γ₀ h e : ℝ} {P Q : Row40 d}
  {H J : Point40 d → ℝ}

theorem model40_row (μ δ : ℝ) (Q : Row40 d) :
    Model40 μ δ Q (rowValue40 δ Q) := by
  unfold Model40
  simp only [sub_self]
  exact fun z _ => ⟨rfl,hasFDerivAt_const 0 z⟩

theorem Model40.axpy (hH : Model40 μ δ P H) (hJ : Model40 μ 0 Q J) (a : ℝ) :
    Model40 μ δ (axpy40 P a Q) (fun z => H z + a*J z) := by
  have hx : Flat40 μ (fun z => a*(J z - rowValue40 0 Q z)) := by
    intro z hz
    obtain ⟨hv,hd⟩ := hJ z hz
    exact ⟨by dsimp only at hv ⊢; rw [hv,mul_zero],by simpa using! hd.const_mul a⟩
  have hy : Flat40 μ (fun z => H z - rowValue40 δ P z) := hH
  unfold Model40
  convert hy.add hx using 1
  funext z
  simp only [rowValue40,val40,axpy40]
  ring

def tune40 (H : Point40 d → ℝ) (a : ℝ) (z : Point40 d) := H z + a*axis39 z.2

theorem Model40.tune (hH : Model40 μ δ P H) (a : ℝ) :
    Model40 μ δ (axpy40 P a (unit40 d)) (tune40 H a) := by
  have he : rowValue40 0 (unit40 d) = fun z => axis39 z.2 := by
    funext z
    simp [rowValue40,unit40,val40]
  have hj := model40_row μ 0 (unit40 d)
  rw [he] at hj
  exact hH.axpy hj a

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

def run (μ : ℝ) (H : Point40 d → ℝ) : ℕ → Point40 d → ℝ
  | 0 => tune40 H c.correction
  | n+1 => pull40 μ Ω (c.G n) (run μ H n)

theorem advance (hμ : 0 < μ) (hh : 0 < h) (n : ℕ)
    (hH : Model40 μ δ (c.corrected n) H) :
    Model40 μ δ (c.corrected (n+1)) (pull40 μ Ω (c.G n) H) := by
  let a := c.residue (n+1)
  let Q := c.Q n
  let B := axpy40 (c.P n) (c.ζ n) Q
  have hB : axpy40 (c.corrected n) (-a) Q = B := by
    simp only [corrected,axpy40,B,Q,c.residue_step n,a]
    congr 1 <;> funext u <;> ring
  have hJ := model40_row μ 0 Q
  have hK := hH.axpy hJ (-a)
  rw [hB] at hK
  have ht := hh.trans (width40_lt hh n)
  have hQ := (c.q n).uncenter ht
  have hd : Diff40 B := ((c.p n).axpy hQ ht (c.ζ n)).diff ht
  have hm := hK.pull hμ hd (c.solve n)
  rw [sub_zero] at hm
  have hn := hJ.rotate hμ (hQ.diff ht) (c.solve n)
  rw [corrected,c.stepP,c.stepQ]
  convert hm.axpy hn a using 1
  funext z
  simp only [pull40]
  ring

theorem model (hμ : 0 < μ) (hh : 0 < h) (hq : c.Q 0 = unit40 d)
    (hH : Model40 μ δ (c.P 0) H) (n : ℕ) :
    Model40 μ δ (c.corrected n) (c.run μ H n) := by
  induction n with
  | zero =>
    rw [run,corrected,hq,c.residue_zero]
    exact hH.tune _
  | succ n ih => exact c.advance hμ hh n ih

end Chain40
end KAMDrift.MatrixNF
