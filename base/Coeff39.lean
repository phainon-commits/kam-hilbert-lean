import Seed39

/-! The one-step frozen inverse is a sum of two signed quartics with
scalar angle coefficients. The two coefficient equations are coupled,
even though the corresponding subflows can be evaluated separately. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {γ ρ σ δ : ℝ} {Ω : Frequency d} {S : Signal32 d}

def alpha39 (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (b : Frequency d) :=
  ((S.div38 Ω δ 1 1).quad38.val (base25 b) +
    (S.div38 Ω δ (-1) 1).quad38.val (base25 b)) / 2

def beta39 (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (b : Frequency d) :=
  ((S.div38 Ω δ 1 1).val (base25 b) -
    (S.div38 Ω δ (-1) 1).val (base25 b)) / 2

theorem pair39_eq (S : Signal32 d) (Ω : Frequency d) (δ g : ℝ) (b : Frequency d) (w : ℂ) :
    S.pair38 Ω δ g 1 (base25 b) w =
      alpha39 S Ω δ b * w.re + beta39 S Ω δ b * w.im := by
  simp only [Signal32.pair38,Signal32.poly38,Finset.sum_range_one,pow_zero,one_mul,
    zero_add,Signal32.anti38,alpha39,beta39]
  ring

theorem generator39_eq (S : Signal32 d) (Ω : Frequency d) (δ : ℝ)
    (b : Frequency d) (x : Pair25) :
    generator38 S Ω δ 1 (base25 b) x =
      alpha39 S Ω δ b * contrastEnergy38 x + beta39 S Ω δ b * (total37 x * (beat38 x).im) := by
  rw [generator38,pair39_eq,contrastEnergy38]
  ring

theorem residual39_eq (S : Signal32 d) (Ω : Frequency d) (δ : ℝ)
    (b : Frequency d) (x : Pair25) :
    residual38 S Ω δ 1 (base25 b) x = (gap38 x - δ) *
      (alpha39 S Ω δ b * (total37 x * (beat38 x).im) - beta39 S Ω δ b * contrastEnergy38 x) := by
  simp only [residual38,Signal32.error38,Signal32.tail38,Signal32.probe38,
    alpha39,beta39,contrastEnergy38,pow_one]
  ring

theorem Signal32.Good.val39_diff (hS : S.Good ρ) (hr : 0 < ρ) :
    Differentiable ℝ (fun b : Frequency d => S.val (base25 b)) := by
  simpa only [one_mul] using hS.trace37_diff hr 1

theorem coeff39_diff (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ) :
    Differentiable ℝ (alpha39 S Ω δ) ∧ Differentiable ℝ (beta39 S Ω δ) := by
  have hp := (hS.div38 h hg (j:=1) (by norm_num) (half_lt_self hr) 1).1
  have hm := (hS.div38 h hg (j:=-1) (by norm_num) (half_lt_self hr) 1).1
  have h1 := hp.quad38.val39_diff (half_pos hr)
  have h2 := hm.quad38.val39_diff (half_pos hr)
  have h3 := hp.val39_diff (half_pos hr)
  have h4 := hm.val39_diff (half_pos hr)
  unfold alpha39 beta39
  constructor <;> fun_prop

theorem coeff39_bound (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (b : Frequency d) :
    |alpha39 S Ω δ b| ≤ loss38 γ (ρ-σ) 1 * S.cost ρ ∧
    |beta39 S Ω δ b| ≤ loss38 γ (ρ-σ) 1 * S.cost ρ := by
  have hp := hS.div38 h hg (j:=1) (by norm_num) ht 1
  have hm := hS.div38 h hg (j:=-1) (by norm_num) ht 1
  constructor
  · rw [alpha39,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (abs_add_le _ _).trans ((add_le_add ((hp.1.quad38.val_le hs _).trans hp.2)
      ((hm.1.quad38.val_le hs _).trans hm.2)).trans_eq (by ring))
  · rw [beta39,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (abs_sub _ _).trans ((add_le_add ((hp.1.val_le hs _).trans hp.2)
      ((hm.1.val_le hs _).trans hm.2)).trans_eq (by ring))

theorem coeff39_transport (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (b : Frequency d) (w : ℂ) (g : ℝ) :
    fderiv ℝ (alpha39 S Ω δ) b Ω * w.re + fderiv ℝ (beta39 S Ω δ) b Ω * w.im -
      alpha39 S Ω δ b * g * w.im + beta39 S Ω δ b * g * w.re =
      S.val (base25 b) * w.re - S.error38 Ω δ g 1 (base25 b) w := by
  let W : ℝ → ℂ := fun s => w + s • (symbol g * w)
  have hw : W 0 = w := by simp [W]
  have hw' : HasDerivAt W (symbol g * W 0) 0 := by
    rw [hw]
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (symbol g * w)).const_add w)
  have he := Signal32.pair38_deriv hS h hg hr b 0 hw' 1
  simp only [pair39_eq,hw,zero_smul,add_zero] at he
  have hl : HasDerivAt (fun t : ℝ => b+t • Ω) Ω 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const Ω).const_add b)
  have hdiff := coeff39_diff hS hr h hg
  have ha := (hdiff.1 b).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hb := (hdiff.2 b).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hwr : HasDerivAt (fun s => (W s).re) (-g * w.im) 0 := by
    convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hw' using 1
    simp [symbol,hw]
  have hwi : HasDerivAt (fun s => (W s).im) (g * w.re) 0 := by
    convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hw' using 1
    simp [symbol,hw]
  have hder := (ha.mul hwr).add (hb.mul hwi)
  rw [← hder.unique he]
  simp only [Function.comp_apply,zero_smul,add_zero,hw]
  ring

theorem coeff39_rates (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (b : Frequency d) :
    fderiv ℝ (alpha39 S Ω δ) b Ω + δ * beta39 S Ω δ b = S.val (base25 b) ∧
    fderiv ℝ (beta39 S Ω δ) b Ω = δ * alpha39 S Ω δ b := by
  have ha := coeff39_transport hS hr h hg b 1 δ
  have hb := coeff39_transport hS hr h hg b Complex.I δ
  simp [Signal32.error38,Signal32.tail38] at ha hb
  constructor <;> linarith

theorem homological39 (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (b : Frequency d) (x : Pair25) :
    fderiv ℝ (alpha39 S Ω δ) b Ω * contrastEnergy38 x +
    fderiv ℝ (beta39 S Ω δ) b Ω * (total37 x * (beat38 x).im) -
    alpha39 S Ω δ b * gap38 x * (total37 x * (beat38 x).im) +
    beta39 S Ω δ b * gap38 x * contrastEnergy38 x =
      source38 S (base25 b) x - residual38 S Ω δ 1 (base25 b) x := by
  rw [source38,contrastEnergy38,residual38]
  linear_combination total37 x * coeff39_transport hS hr h hg b (beat38 x) (gap38 x)

end KAMDrift.MatrixNF
