import Control40
import AxisForm40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {μ ρ E : ℝ}
open scoped ContDiff

abbrev Point40 (d : ℕ) := Frequency d × Pair25

def Shell40 (μ : ℝ) (z : Point40 d) : Prop :=
  total37 z.2 = μ ∧ axis39 z.2 = 0 ∧ (beat38 z.2).re = 0 ∧ (beat38 z.2).im = 0

def Flat40 (μ : ℝ) (H : Point40 d → ℝ) : Prop :=
  ∀ z, Shell40 μ z → H z = 0 ∧ HasFDerivAt H (0 : Point40 d →L[ℝ] ℝ) z

def rowValue40 (δ : ℝ) (P : Row40 d) (z : Point40 d) :=
  val40 δ (P.p z.1) (P.q z.1) (P.t z.1) (axis39 z.2) (beat38 z.2).re (beat38 z.2).im

def Model40 (μ δ : ℝ) (P : Row40 d) (H : Point40 d → ℝ) : Prop :=
  Flat40 μ (fun z => H z - rowValue40 δ P z)

variable {H J : Point40 d → ℝ}

theorem Flat40.add (h : Flat40 μ H) (g : Flat40 μ J) : Flat40 μ (fun z => H z + J z) := by
  intro z hz
  obtain ⟨ha,hb⟩ := h z hz
  obtain ⟨hc,hd⟩ := g z hz
  exact ⟨by simp [ha,hc],by simpa using! hb.add hd⟩

theorem flat40_mul (h : Differentiable ℝ H) (g : Differentiable ℝ J)
    (ha : ∀ z, Shell40 μ z → H z = 0) (hb : ∀ z, Shell40 μ z → J z = 0) :
    Flat40 μ (fun z => H z * J z) := by
  intro z hz
  refine ⟨by simp [ha z hz],?_⟩
  simpa only [ha z hz,hb z hz,zero_smul,add_zero] using!
    (h z).hasFDerivAt.mul (g z).hasFDerivAt

theorem Flat40.comp {U : Point40 d → Point40 d} (h : Flat40 μ H)
    (hu : Differentiable ℝ U) (hs : ∀ z, Shell40 μ z → Shell40 μ (U z)) :
    Flat40 μ (fun z => H (U z)) := by
  intro z hz
  obtain ⟨ha,hb⟩ := h _ (hs z hz)
  exact ⟨ha,by simpa using! hb.comp z (hu z).hasFDerivAt⟩

theorem Wiener40.smooth {f : Frequency d → ℝ} (h : Wiener40 ρ f E) (hr : 0 < ρ) :
    ContDiff ℝ ∞ f := by
  obtain ⟨S,hs,he,_⟩ := h
  rw [← funext he]
  exact hs.val39_smooth hr

theorem obs40_diff (d : ℕ) :
    Differentiable ℝ (fun z : Point40 d => total37 z.2) ∧
    Differentiable ℝ (fun z : Point40 d => axis39 z.2) ∧
    Differentiable ℝ (fun z : Point40 d => (beat38 z.2).re) ∧
    Differentiable ℝ (fun z : Point40 d => (beat38 z.2).im) := by
  have h : Differentiable ℝ (fun z : Point40 d => obs39 z.2) :=
    (obs39_smooth.differentiable (by simp)).comp differentiable_snd
  exact ⟨h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd⟩

end KAMDrift.MatrixNF
