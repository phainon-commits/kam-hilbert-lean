import Flat40
import AxisTriple40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {μ δ k : ℝ} {P G : Row40 d} {Ω : Frequency d}

def scale40 (μ : ℝ) (f : Frequency d → ℝ) := fun u => (4*μ)⁻¹ * f u

def move40 (μ : ℝ) (G : Row40 d) (z : Point40 d) : Point40 d :=
  (z.1,tripleMap40 (scale40 μ G.p) (scale40 μ G.q) (scale40 μ G.t) z)

def pay40 (μ : ℝ) (Ω : Frequency d) (G : Row40 d) (z : Point40 d) :=
  4 * tripleAction40 (scale40 μ G.p) (scale40 μ G.q) (scale40 μ G.t) z.1 z.2 0 Ω

def pull40 (μ : ℝ) (Ω : Frequency d) (G : Row40 d) (H : Point40 d → ℝ) (z : Point40 d) :=
  H (move40 μ G z) - pay40 μ Ω G z

theorem im40_step (r s : ℝ) (x : Pair25) :
    (beat38 (step39 r s x)).im = (beat38 (twist39 r x)).im := by
  rw [step39,mix39,(beat39_basis _).2,re39_twist,(beat39_basis _).1]

theorem Shell40.move {z : Point40 d} (h : Shell40 μ z) (G : Row40 d) :
    Shell40 μ (move40 μ G z) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  simp [Shell40,move40,tripleMap40,tripleFlow40,step39_total,axis39_step,
    re39_step,im40_step,im39_twist,axisFlow40_total,axisFlow40_axis,axisFlow40_re,
    axisFlow40_im,turnI39,turnD39,ha,hb,hc,hd]

theorem Solve40.move_diff (h : Solve40 Ω δ P G k) (μ : ℝ) :
    Differentiable ℝ (move40 μ G) := by
  intro z
  have hf : DifferentiableAt ℝ (fun p : Point40 d => p.1) z := differentiableAt_fst
  have hx : DifferentiableAt ℝ (fun p : Point40 d => p.2) z := differentiableAt_snd
  have ha := ((h.da z.1).const_mul (4*μ)⁻¹).comp z hf
  have hb := ((h.db z.1).const_mul (4*μ)⁻¹).comp z hf
  have hc := ((h.dc z.1).const_mul (4*μ)⁻¹).comp z hf
  have hy := had40_comp (twist39_comp hc (had40_comp hx))
  exact hf.prodMk (basis39_comp (twist39_comp hb (basis39_comp (twist39_comp ha hy))))

def ratio40 (μ : ℝ) (z : Point40 d) := 4 * (4*μ)⁻¹ * total37 z.2

theorem Shell40.ratio {z : Point40 d} (hz : Shell40 μ z) (hm : 0 < μ) :
    ratio40 μ z = 1 := by
  rw [ratio40,hz.1]
  field_simp

theorem Solve40.pay (h : Solve40 Ω δ P G k) (μ : ℝ) (z : Point40 d) :
    let x := axisFlow40 (scale40 μ G.t z.1) z.2
    pay40 μ Ω G z = ratio40 μ z * ((P.p z.1-k)*axis39 z.2 +
      (P.q z.1-δ*G.q z.1)*(beat38 x).re +
      (P.t z.1+δ*G.p z.1)*(beat38 (twist39 (scale40 μ G.p z.1) x)).im) := by
  have aux (f : Frequency d → ℝ) (hf : Differentiable ℝ f) :
      fderiv ℝ (scale40 μ f) z.1 Ω = (4*μ)⁻¹ * fderiv ℝ f z.1 Ω := by
    unfold scale40
    rw [((hf z.1).hasFDerivAt.const_mul (4*μ)⁻¹).fderiv]
    rfl
  simp only [pay40,tripleAction40,action39,axisAction40,axisEnergy40,axisMap40,
    shadow39,basis39_contrast,twist39_total,axisFlow40_total,
    add_apply,smul_apply,smul_eq_mul,zero_apply,aux _ h.da,aux _ h.db,aux _ h.dc,
    h.ha,h.hb,h.hc,ratio40]
  simp only [contrastEnergy38,axisFlow40_total]
  ring

end KAMDrift.MatrixNF
