import Effect39
import LiftSmooth39
import Domain39

/-! The pulled-back Hamiltonian. The unbounded quadratic form is evaluated
only at states possessing a Hilbert representative. The bounded difference
extends to the entire Hilbert pair, independently of this representative. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff

variable {d : ℕ} {S : Signal32 d} {Ω : Frequency d} {ρ γ δ : ℝ}

def inputs39 (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (b : Frequency d) : Quad39 :=
  (alpha39 S Ω δ b,beta39 S Ω δ b,S.val (base25 b),δ)

def rem39 (S : Signal32 d) (Ω : Frequency d) (δ ε : ℝ) (b : Frequency d) (x : Pair25) : ℝ :=
  error39 (ε,inputs39 S Ω δ b,obs39 x)

def defect39 (S : Signal32 d) (Ω : Frequency d) (δ ε : ℝ) (b : Frequency d) (x : Pair25) : ℝ :=
  ε * residual38 S Ω δ 1 (base25 b) x + rem39 S Ω δ ε b x

theorem scalar39 (t a b s δ m d r i A B : ℝ) (ha : A + δ*b = s) (hb : B = δ*a) :
    let d' := turnD39 (t*a) m d i
    let i' := turnI39 (t*a) m d i
    let d'' := -turnD39 (t*b) m (-d') r
    let r'' := turnI39 (t*b) m (-d') r;
    -(m*r*(t*A) + m*i'*(t*B)) + pot39 m d'' + t*(s*(m*r'')) =
    pot39 m d + (t*((speed39 m d - δ)*(a*(m*i)-b*(m*r))) + effect39 t a b s δ m d r i) := by
  dsimp only
  rw [effect39,work39,moved39,← ha,hb]
  ring

theorem action39_eval (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (ε : ℝ) (b : Frequency d) (x : Pair25) (A : Frequency d →L[ℝ] ℝ) :
    let F := fun p => ε * alpha39 S Ω δ p
    let G := fun p => ε * beta39 S Ω δ p
    action39 F G b x A Ω = A Ω + contrastEnergy38 x * (ε * fderiv ℝ (alpha39 S Ω δ) b Ω) +
      shadow39 (twist39 (F b) x) * (ε * fderiv ℝ (beta39 S Ω δ) b Ω) := by
  obtain ⟨ha,hb⟩ := coeff39_diff hS hr h hg
  simp only [action39,((ha b).hasFDerivAt.const_mul ε).fderiv,
    ((hb b).hasFDerivAt.const_mul ε).fderiv,add_apply,smul_apply,smul_eq_mul]

theorem bounded39 (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (ε : ℝ) (b : Frequency d) (x : Pair25) (A : Frequency d →L[ℝ] ℝ) :
    let F := fun p => ε * alpha39 S Ω δ p
    let G := fun p => ε * beta39 S Ω δ p
    let y := map39 F G (b,x);
    -action39 F G b x A Ω + rootEnergy21 y + ε * source38 S (base25 b) y =
    -A Ω + rootEnergy21 x + defect39 S Ω δ ε b x := by
  obtain ⟨ha,hb⟩ := coeff39_rates hS hr h hg b
  have hs := scalar39 ε _ _ _ _ (total37 x) (axis39 x) (beat38 x).re (beat38 x).im _ _ ha hb
  dsimp only [map39]
  have he := action39_eval hS hr h hg ε b x A
  dsimp only at he hs
  rw [he,source38,shadow39,basis39_contrast,twist39_total,im39_twist,
      pot39_eq,pot39_eq,defect39,residual39_eq,gap39_eq]
  simp only [contrastEnergy38,step39_total,axis39_step,re39_step,rem39,error39,inputs39,obs39]
  linear_combination hs

theorem normal39 {L : Lin25 d} (hL : Common39 L) (hS : S.Good ρ) (hr : 0 < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (ε c : ℝ) {b : Frequency d} {x u : Pair25}
    (hu : Rep37 L b x u) (A : Frequency d →L[ℝ] ℝ) :
    let F := fun p => ε * alpha39 S Ω δ p
    let G := fun p => ε * beta39 S Ω δ p
    let y := map39 F G (b,x)
    let B := action39 F G b x A
    ∃ v, Rep37 L b y v ∧
      -B Ω + form37 y v + quartic37 c y + ε * source38 S (base25 b) y =
      -A Ω + form37 x u + quartic37 c x + defect39 S Ω δ ε b x := by
  obtain ⟨v,hv,he⟩ := hL.step hu (ε*alpha39 S Ω δ b) (ε*beta39 S Ω δ b)
  refine ⟨v,hv,?_⟩
  have hn := bounded39 hS hr h hg ε b x A
  dsimp only [map39] at hn
  simp only [form37,map39,he,quartic37,step39_total]
  linear_combination hn

end KAMDrift.MatrixNF
