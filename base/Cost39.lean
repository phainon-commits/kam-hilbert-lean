import Coeff39

/-! Bounds for the lifted scalar coefficients and their actual angular
Fréchet derivatives. No lower bound on the moving divisor is required. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff
variable {d : ℕ} {γ ρ σ δ : ℝ} {Ω : Frequency d} {S : Signal32 d}

theorem Signal32.Good.val39_smooth (hS : S.Good ρ) (hr : 0 < ρ) :
    ContDiff ℝ ∞ (fun b : Frequency d => S.val (base25 b)) := by
  have hl : ContDiff ℝ ∞ (@lift d) := by
    exact contDiff_pi.mpr fun j => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)
  have he : (fun b : Frequency d => S.val (base25 b)) = Complex.reCLM ∘ S.ext ∘ lift := by
    funext b
    simp only [Function.comp_apply,Complex.reCLM_apply,Signal32.ext_lift,Complex.ofReal_re]
  rw [he]
  refine contDiff_iff_contDiffAt.mpr fun b => ?_
  have hz := hS.ext_smooth.contDiffAt ((strip_open d ρ).mem_nhds ((real_lift b).mem hr))
  exact Complex.reCLM.contDiff.contDiffAt.comp b ((hz.restrict_scalars ℝ).comp b (hl.contDiffAt))

theorem coeff39_smooth (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ) :
    ContDiff ℝ ∞ (alpha39 S Ω δ) ∧ ContDiff ℝ ∞ (beta39 S Ω δ) := by
  have hp := (hS.div38 h hg (j:=1) (by norm_num) (half_lt_self hr) 1).1
  have hm := (hS.div38 h hg (j:=-1) (by norm_num) (half_lt_self hr) 1).1
  have h1 := hp.quad38.val39_smooth (half_pos hr)
  have h2 := hm.quad38.val39_smooth (half_pos hr)
  have h3 := hp.val39_smooth (half_pos hr)
  have h4 := hm.val39_smooth (half_pos hr)
  unfold alpha39 beta39
  constructor <;> fun_prop

theorem Signal32.Good.val39_op (hS : S.Good ρ) (hr : 0 < ρ) (b : Frequency d) :
    ‖fderiv ℝ (fun y => S.val (base25 y)) b‖ ≤ S.cost ρ / ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (S.cost_nonneg _) hr.le) fun v => ?_
  have ht := hS.trace37_rate hr 1 b v
  simp only [one_mul] at ht
  rw [ht,Real.norm_eq_abs,div_mul_eq_mul_div]
  exact hS.rate_le hr v _

private theorem average39_op {F G : Frequency d → ℝ} {B : ℝ} (b : Frequency d)
    (hf : Differentiable ℝ F) (hg : Differentiable ℝ G)
    (hF : ‖fderiv ℝ F b‖ ≤ B) (hG : ‖fderiv ℝ G b‖ ≤ B) :
    ‖fderiv ℝ (fun y => (F y + G y)/2) b‖ ≤ B ∧
    ‖fderiv ℝ (fun y => (F y - G y)/2) b‖ ≤ B := by
  have ht (L : Frequency d →L[ℝ] ℝ) (hL : ‖L‖ ≤ B + B) :
      ‖(2:ℝ)⁻¹ • L‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith
  have hu := (hf b).hasFDerivAt
  have hv := (hg b).hasFDerivAt
  simp only [div_eq_mul_inv]
  rw [((hu.fun_add hv).mul_const ((2:ℝ)⁻¹)).fderiv,((hu.fun_sub hv).mul_const ((2:ℝ)⁻¹)).fderiv]
  exact ⟨ht _ ((norm_add_le _ _).trans (add_le_add hF hG)),
    ht _ ((norm_sub_le _ _).trans (add_le_add hF hG))⟩

theorem coeff39_op (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (b : Frequency d) :
    ‖fderiv ℝ (alpha39 S Ω δ) b‖ ≤ loss38 γ (ρ-σ) 1 * S.cost ρ / σ ∧
    ‖fderiv ℝ (beta39 S Ω δ) b‖ ≤ loss38 γ (ρ-σ) 1 * S.cost ρ / σ := by
  have hp := hS.div38 h hg (j:=1) (by norm_num) ht 1
  have hm := hS.div38 h hg (j:=-1) (by norm_num) ht 1
  have h1 := div_le_div_of_nonneg_right hp.2 hs.le
  have h2 := div_le_div_of_nonneg_right hm.2 hs.le
  exact ⟨(average39_op b (hp.1.quad38.val39_diff hs) (hm.1.quad38.val39_diff hs)
    ((hp.1.quad38.val39_op hs b).trans h1) ((hm.1.quad38.val39_op hs b).trans h2)).1,
    (average39_op b (hp.1.val39_diff hs) (hm.1.val39_diff hs)
    ((hp.1.val39_op hs b).trans h1) ((hm.1.val39_op hs b).trans h2)).2⟩

def alphaExt39 (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (z : Point d) :=
  ((S.div38 Ω δ 1 1).quad38.ext z + (S.div38 Ω δ (-1) 1).quad38.ext z) / 2

def betaExt39 (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (z : Point d) :=
  ((S.div38 Ω δ 1 1).ext z - (S.div38 Ω δ (-1) 1).ext z) / 2

theorem coeff39_trace (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (b : Frequency d) :
    alphaExt39 S Ω δ (lift b) = alpha39 S Ω δ b ∧
    betaExt39 S Ω δ (lift b) = beta39 S Ω δ b := by
  simp [alphaExt39,betaExt39,alpha39,beta39,Signal32.ext_lift]

theorem coeff39_strip (hS : S.Good ρ) (ht : σ < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ) :
    ContDiffOn ℂ ∞ (alphaExt39 S Ω δ) (strip d σ) ∧
    ContDiffOn ℂ ∞ (betaExt39 S Ω δ) (strip d σ) ∧
    ∀ z ∈ strip d σ, ‖alphaExt39 S Ω δ z‖ ≤ loss38 γ (ρ-σ) 1 * S.cost ρ ∧
      ‖betaExt39 S Ω δ z‖ ≤ loss38 γ (ρ-σ) 1 * S.cost ρ := by
  have hp := hS.div38 h hg (j:=1) (by norm_num) ht 1
  have hm := hS.div38 h hg (j:=-1) (by norm_num) ht 1
  refine ⟨?_,?_,?_⟩
  · unfold alphaExt39
    simp only [div_eq_mul_inv]
    exact (hp.1.quad38.ext_smooth.add hm.1.quad38.ext_smooth).mul contDiffOn_const
  · unfold betaExt39
    simp only [div_eq_mul_inv]
    exact (hp.1.ext_smooth.sub hm.1.ext_smooth).mul contDiffOn_const
  intro z hz
  constructor
  · rw [alphaExt39,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (norm_add_le _ _).trans ((add_le_add ((hp.1.quad38.ext_le hz).trans hp.2)
      ((hm.1.quad38.ext_le hz).trans hm.2)).trans_eq (by ring))
  · rw [betaExt39,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (norm_sub_le _ _).trans ((add_le_add ((hp.1.ext_le hz).trans hp.2)
      ((hm.1.ext_le hz).trans hm.2)).trans_eq (by ring))

end KAMDrift.MatrixNF
