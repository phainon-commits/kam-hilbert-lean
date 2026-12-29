import Equivalence39
import Cost39

/-! Smoothness also in the conjugate actions. This makes the lifted
two-sided inverse and the primitive valid for the Fourier coefficients. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℝ}

theorem contrast39_family {X : E → Pair25} (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p => contrastEnergy38 (X p)) := by
  have hc : ContDiff ℝ ω contrastEnergy38 :=
    total37_analytic.mul (Complex.reCLM.contDiff.comp beat38_smooth)
  exact (hc.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp hx

theorem twist39_family_inf {X : E → Pair25} (hf : ContDiff ℝ ∞ F) (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p => twist39 (F p) (X p)) := by
  have ht := (twist39_smooth.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp (hf.prodMk hx)
  simp only [Function.comp_def] at ht
  exact ht

theorem mix39_family_inf {X : E → Pair25} (hf : ContDiff ℝ ∞ F) (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p => mix39 (F p) (X p)) := by
  have ht := (mix39_smooth.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp (hf.prodMk hx)
  simp only [Function.comp_def] at ht
  exact ht

theorem shadow39_family {X : E → Pair25} (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p => shadow39 (X p)) :=
  contrast39_family ((basis39_smooth.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp hx)

theorem primitive39_smooth (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (primitive39 F G) := by
  have h : ContDiff ℝ ∞ (fun p : E × Pair25 => F p.1) := hf.comp contDiff_fst
  have ht := twist39_family_inf h contDiff_snd
  unfold primitive39
  exact (h.mul (contrast39_family contDiff_snd)).add
    ((hg.comp contDiff_fst).mul (shadow39_family ht))

abbrev Bundle39 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × Pair25 × (E →L[ℝ] ℝ)

theorem lifted39_smooth (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (lifted39 F G) ∧ ContDiff ℝ ∞ (lifted39 F G).symm := by
  have ha : ContDiff ℝ ∞ (fun p : Bundle39 E => F p.1) := hf.comp contDiff_fst
  have hb : ContDiff ℝ ∞ (fun p : Bundle39 E => G p.1) := hg.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : Bundle39 E => fderiv ℝ F p.1) :=
    (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : Bundle39 E => fderiv ℝ G p.1) :=
    (hg.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_fst
  have hx : ContDiff ℝ ∞ (fun p : Bundle39 E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ ∞ (fun p : Bundle39 E => p.2.2) := contDiff_snd.comp contDiff_snd
  have ht := twist39_family_inf ha hx
  have hm := mix39_family_inf hb.neg hx
  have hq := (hp.add ((contrast39_family hx).smul hu)).add ((shadow39_family ht).smul hv)
  have hr := (hp.sub ((shadow39_family hx).smul hv)).sub ((contrast39_family hm).smul hu)
  change ContDiff ℝ ∞ (fun p : Bundle39 E =>
    (p.1, mix39 (G p.1) (twist39 (F p.1) p.2.1),action39 F G p.1 p.2.1 p.2.2)) ∧
    ContDiff ℝ ∞ (fun p : Bundle39 E =>
    (p.1, twist39 (-F p.1) (mix39 (-G p.1) p.2.1),undoAction39 F G p.1 p.2.1 p.2.2))
  exact ⟨contDiff_fst.prodMk ((mix39_family_inf hb ht).prodMk hq),
    contDiff_fst.prodMk ((twist39_family_inf ha.neg hm).prodMk hr)⟩

theorem fourierLift39_smooth {d : ℕ} {γ ρ δ : ℝ} {Ω : Frequency d} {S : Signal32 d}
    (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ) (ε : ℝ) :
    let F := fun b => ε * alpha39 S Ω δ b
    let G := fun b => ε * beta39 S Ω δ b
    ContDiff ℝ ∞ (primitive39 F G) ∧
      ContDiff ℝ ∞ (lifted39 F G) ∧ ContDiff ℝ ∞ (lifted39 F G).symm := by
  obtain ⟨ha,hb⟩ := coeff39_smooth hS hr h hg
  have hu := (contDiff_const (c:=ε)).mul ha
  have hv := (contDiff_const (c:=ε)).mul hb
  exact ⟨primitive39_smooth hu hv,lifted39_smooth hu hv⟩

end KAMDrift.MatrixNF
