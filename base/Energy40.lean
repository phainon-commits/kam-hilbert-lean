import Initial40
import AxisShell40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ}
open scoped ContDiff

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

def bundle (μ : ℝ) : ℕ → (Bundle39 (Frequency d) ≃ Bundle39 (Frequency d))
  | 0 => Equiv.refl _
  | n+1 => (tripleLift40 (scale40 μ (c.G n).p) (scale40 μ (c.G n).q)
      (scale40 μ (c.G n).t)).trans (bundle μ n)

private theorem compose_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : E ≃ E} (hu : ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ U.symm)
    (hv : ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ V.symm) :
    ContDiff ℝ ∞ (U.trans V) ∧ ContDiff ℝ ∞ (U.trans V).symm :=
  ⟨hv.1.comp hu.1,hu.2.comp hv.2⟩

theorem bundle_smooth (hh : 0 < h) (μ : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (c.bundle μ n) ∧ ContDiff ℝ ∞ (c.bundle μ n).symm := by
  induction n with
  | zero => exact ⟨contDiff_id,contDiff_id⟩
  | succ n ih =>
    have hs := hh.trans (width40_lt hh (n+1))
    have hs' {f : Frequency d → ℝ} {B : ℝ} (hf : Wiener40 (width40 h (n+1)) f B) :
        ContDiff ℝ ∞ (scale40 μ f) := (hf.scale (4*μ)⁻¹).smooth hs
    have hl := tripleLift40_smooth (hs' (c.g n).p) (hs' (c.g n).q) (hs' (c.g n).t)
    rw [bundle]
    exact compose_smooth hl ih

theorem bundle_apply (μ : ℝ) (n : ℕ) (b : Frequency d) (x : Pair25) (A : Frequency d →L[ℝ] ℝ) :
    let v := c.bundle μ n (b,x,A)
    v.1 = b ∧ v.2.1 = c.physical μ b n x := by
  induction n generalizing x A with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [bundle,Equiv.trans_apply,tripleLift40_apply,physical,Function.comp_apply]
    exact ih _ _

theorem energy (μ : ℝ) (H : Point40 d → ℝ) (n : ℕ)
    (b : Frequency d) (x : Pair25) (A : Frequency d →L[ℝ] ℝ) :
    -(c.bundle μ n (b,x,A)).2.2 Ω + tune40 H c.correction (b,c.physical μ b n x)/4 =
      -A Ω + c.run μ H n (b,x)/4 := by
  induction n generalizing x A with
  | zero => rfl
  | succ n ih =>
    let F := scale40 μ (c.G n).p
    let B := scale40 μ (c.G n).q
    let C := scale40 μ (c.G n).t
    let y := tripleMap40 F B C (b,x)
    let Z := tripleAction40 F B C b x A
    have he : Z Ω = A Ω + pay40 μ Ω (c.G n) (b,x)/4 := by
      simp only [Z,F,B,C,pay40,tripleAction40,action39,axisAction40,add_apply,zero_apply]
      ring
    change -(c.bundle μ n (b,y,Z)).2.2 Ω + tune40 H c.correction (b,c.physical μ b n y)/4 =
      -A Ω + (c.run μ H n (b,y) - pay40 μ Ω (c.G n) (b,x))/4
    rw [ih y Z,he]
    ring

theorem full_energy {L : Lin25 d} (hL : Common39 L) {b : Frequency d} {x u : Pair25}
    (hu : Rep37 L b x u) (μ ε r : ℝ) (f : Frequency d → ℝ)
    (n : ℕ) (A : Frequency d →L[ℝ] ℝ) :
    let y := c.physical μ b n x
    let B := (c.bundle μ n (b,x,A)).2.2
    ∃ v, Rep37 L b y v ∧
      -B Ω + form37 y v + quartic37 r y + ε*f b*contrastEnergy38 y + c.correction/4*axis39 y =
      -A Ω + pairing21 ((-Complex.I) • u) x / 2 + pot39 (total37 x) 0 +
        quartic37 r x + c.run μ (seedEnergy40 ε f) n (b,x)/4 := by
  obtain ⟨v,hv,he⟩ := c.physical_common (μ:=μ) hL hu n
  refine ⟨v,hv,?_⟩
  have h := c.energy μ (seedEnergy40 ε f) n b x A
  simp only [tune40,seedEnergy40,form37,he,quartic37,c.physical_total] at h ⊢
  linear_combination h

end Chain40
end KAMDrift.MatrixNF
