import Transport39
import Bound39
import Mathlib.Analysis.Normed.Operator.Prod

/-! Uniform estimates in angles, state and admissible external frequencies.
The compactness argument applies only after passage to scalar data. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff

variable {d : ℕ} {S : Signal32 d} {Ω : Frequency d} {ρ σ γ δ D : ℝ}

def budget39 (S : Signal32 d) (ρ σ γ D : ℝ) : ℝ :=
  let L := loss38 γ (ρ-σ) 1 * S.cost ρ
  max (max L (max (S.cost ρ) D)) (max (L/σ) (max (S.cost ρ/ρ) 0))

theorem inputs39_diff (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ) :
    Differentiable ℝ (inputs39 S Ω δ) := by
  obtain ⟨ha,hb⟩ := coeff39_diff hS hr h hg
  exact ha.prodMk (hb.prodMk ((hS.val39_diff hr).prodMk (differentiable_const δ)))

theorem inputs39_bounds (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (hd : |δ| ≤ D) (b : Frequency d) :
    ‖inputs39 S Ω δ b‖ ≤ budget39 S ρ σ γ D ∧
    ‖fderiv ℝ (inputs39 S Ω δ) b‖ ≤ budget39 S ρ σ γ D := by
  have hr := hs.trans ht
  obtain ⟨ha,hb⟩ := coeff39_diff hS hr h hg
  obtain ⟨h₁,h₂⟩ := coeff39_bound hS hs ht h hg b
  obtain ⟨h₃,h₄⟩ := coeff39_op hS hs ht h hg b
  have hp := (ha b).hasFDerivAt.prodMk ((hb b).hasFDerivAt.prodMk
    (((hS.val39_diff hr) b).hasFDerivAt.prodMk (hasFDerivAt_const (𝕜:=ℝ) δ b)))
  unfold budget39
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    simp only [inputs39,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (h₁.trans (le_max_left _ _)) (max_le_max h₂ (max_le_max (hS.val_le hr _) hd))
  refine le_trans ?_ (le_max_right _ _)
  unfold inputs39
  rw [hp.fderiv]
  simp only [ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero]
  exact max_le (h₃.trans (le_max_left _ _)) (max_le_max h₄ (max_le_max (hS.val39_op hr b) le_rfl))

def coords39 (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (p : Frequency d × Pair25) :
    Params39 := (inputs39 S Ω δ p.1,obs39 p.2)

theorem coords39_diff (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ) :
    Differentiable ℝ (coords39 S Ω δ) :=
  ((inputs39_diff hS hr h hg).comp differentiable_fst).prodMk
    ((obs39_smooth.differentiable (by simp)).comp differentiable_snd)

theorem coords39_bounds (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (hd : |δ| ≤ D) (b : Frequency d) {x : Pair25}
    {R : ℝ} (hx : ‖x‖ ≤ R) :
    let B := max (budget39 S ρ σ γ D) (max (4*R^2) (8*R))
    ‖coords39 S Ω δ (b,x)‖ ≤ B ∧ ‖fderiv ℝ (coords39 S Ω δ) (b,x)‖ ≤ B := by
  obtain ⟨h₀,h₁⟩ := inputs39_bounds hS hs ht h hg hd b
  obtain ⟨h₂,h₃⟩ := obs39_bounds x
  have hz : 0 ≤ R := (norm_nonneg _).trans hx
  have hf := ((inputs39_diff hS (hs.trans ht) h hg b).hasFDerivAt.comp (b,x)
    (hasFDerivAt_fst (𝕜:=ℝ))).prodMk
      (((obs39_smooth.differentiable (by simp) x).hasFDerivAt).comp (b,x)
        (hasFDerivAt_snd (𝕜:=ℝ)))
  constructor
  · rw [coords39,Prod.norm_def]
    exact max_le_max h₀ ((h₂.trans (by gcongr : 4*‖x‖^2 ≤ 4*R^2)).trans (le_max_left _ _))
  unfold coords39
  simp only [Function.comp_def] at hf
  rw [hf.fderiv,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  refine max_le_max ?_ (le_trans ?_ (le_max_right _ _))
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans h₁
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
    (h₃.trans (by gcongr))

theorem uniform39 (hS : S.Good ρ) (hr : 0 < ρ) (hg : 0 < γ) (D R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Frequency d) (δ : ℝ), Safe38 Ω δ γ → |δ| ≤ D →
      ∀ (ε : ℝ) (b : Frequency d) (x : Pair25), |ε| ≤ 1 → ‖x‖ ≤ R →
        |rem39 S Ω δ ε b x| ≤ C*ε^2 ∧
        ‖fderiv ℝ (fun p : Frequency d × Pair25 => rem39 S Ω δ ε p.1 p.2) (b,x)‖ ≤ C*ε^2 := by
  obtain ⟨C,hC,hb⟩ := bound_comp39 (E:=Frequency d × Pair25)
    (max (budget39 S ρ (ρ/2) γ D) (max (4*R^2) (8*R)))
  refine ⟨C,hC,fun Ω δ h hd ε b x he hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := coords39_bounds hS (half_pos hr) (half_lt_self hr) h hg hd b hx
  exact hb ε (coords39 S Ω δ) (b,x) he (coords39_diff hS hr h hg _) h₁ h₂

end KAMDrift.MatrixNF
