import Transport39

/-! The first-order remainder vanishes together with its *joint*
angular and state derivative on the target shell. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {S : Signal32 d} {Ω : Frequency d} {ρ γ δ : ℝ}
  {x : Pair25}

theorem shell39 (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (b : Frequency d) (hx : gap38 x = δ) (hw : beat38 x = 0) :
    HasFDerivAt (fun p : Frequency d × Pair25 => residual38 S Ω δ 1 (base25 p.1) p.2)
      (0 : (Frequency d × Pair25) →L[ℝ] ℝ) (b,x) := by
  obtain ⟨ha,hb⟩ := coeff39_diff hS hr h hg
  have hm := total37_analytic.differentiable (by simp)
  have hi := (Complex.imCLM.contDiff.comp beat38_smooth).differentiable (by simp)
  have hu : Differentiable ℝ contrastEnergy38 := fun x => (contrastHamilton38 x).differentiableAt
  have hA : Differentiable ℝ (fun p : Frequency d × Pair25 => gap38 p.2 - δ) :=
    ((gap38_smooth.differentiable (by simp)).comp differentiable_snd).sub_const _
  have hB : Differentiable ℝ (fun p : Frequency d × Pair25 =>
      alpha39 S Ω δ p.1 * (total37 p.2 * (beat38 p.2).im) -
      beta39 S Ω δ p.1 * contrastEnergy38 p.2) :=
    ((ha.comp differentiable_fst).mul ((hm.mul hi).comp differentiable_snd)).sub
      ((hb.comp differentiable_fst).mul (hu.comp differentiable_snd))
  have hh := (hA (b,x)).hasFDerivAt.fun_mul (hB (b,x)).hasFDerivAt
  simp only [residual39_eq]
  simpa only [hx,sub_self,contrastEnergy38,hw,Complex.zero_im,Complex.zero_re,
    mul_zero,zero_smul,add_zero] using! hh

theorem rem39_diff (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (ε : ℝ) :
    Differentiable ℝ (fun p : Frequency d × Pair25 => rem39 S Ω δ ε p.1 p.2) := by
  obtain ⟨ha,hb⟩ := coeff39_diff hS hr h hg
  have ht : Differentiable ℝ (inputs39 S Ω δ) :=
    ha.prodMk (hb.prodMk ((hS.val39_diff hr).prodMk (differentiable_const δ)))
  exact (error39_smooth.differentiable (by simp)).comp ((differentiable_const ε).prodMk
    ((ht.comp differentiable_fst).prodMk ((obs39_smooth.differentiable (by simp)).comp
      differentiable_snd)))

theorem cancelled39 (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ)
    (ε : ℝ) (b : Frequency d) (hx : gap38 x = δ) (hw : beat38 x = 0) :
    defect39 S Ω δ ε b x = rem39 S Ω δ ε b x ∧
    fderiv ℝ (fun p : Frequency d × Pair25 => defect39 S Ω δ ε p.1 p.2) (b,x) =
      fderiv ℝ (fun p : Frequency d × Pair25 => rem39 S Ω δ ε p.1 p.2) (b,x) := by
  constructor
  · rw [defect39,residual39_eq,hx,sub_self,zero_mul,mul_zero,zero_add]
  have hd := ((shell39 hS hr h hg b hx hw).const_mul ε).fun_add
    (rem39_diff hS hr h hg ε (b,x)).hasFDerivAt
  rw [smul_zero,zero_add] at hd
  exact hd.fderiv

end KAMDrift.MatrixNF
