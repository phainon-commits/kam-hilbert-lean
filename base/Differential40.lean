import Tail40
import Orbit40

/-! On the balanced shell the three observables vanish.  Thus, in the
differential of each product, only the observable derivative survives. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {d : ℕ} {Ω : Frequency d} {μ δ γ γ₀ h e : ℝ} {z : Point40 d}

theorem Model40.jet {P : Row40 d} {H : Point40 d → ℝ} (hH : Model40 μ δ P H)
    (hp : Diff40 P) (hz : Shell40 μ z) :
    HasFDerivAt H
      (((P.p z.1 - δ) • fderiv ℝ (fun w : Point40 d => axis39 w.2) z
      + P.q z.1 • fderiv ℝ (fun w : Point40 d => (beat38 w.2).re) z)
      + P.t z.1 • fderiv ℝ (fun w : Point40 d => (beat38 w.2).im) z) z := by
  obtain ⟨_,hd,hr,hi⟩ := obs40_diff d
  have hp₁ : Differentiable ℝ (fun w : Point40 d => P.p w.1 - δ) :=
    (hp.1.comp differentiable_fst).sub_const δ
  have hp₂ : Differentiable ℝ (fun w : Point40 d => P.q w.1) :=
    hp.2.1.comp differentiable_fst
  have hp₃ : Differentiable ℝ (fun w : Point40 d => P.t w.1) :=
    hp.2.2.comp differentiable_fst
  have hd' := (hp₁ z).hasFDerivAt.mul (hd z).hasFDerivAt
  have hr' := (hp₂ z).hasFDerivAt.mul (hr z).hasFDerivAt
  have hi' := (hp₃ z).hasFDerivAt.mul (hi z).hasFDerivAt
  have hrow := (hd'.add hr').add hi'
  simp only [hz.2.1,hz.2.2.1,hz.2.2.2,zero_smul,add_zero] at hrow
  change HasFDerivAt (rowValue40 δ P) _ z at hrow
  simpa only [Pi.add_def,sub_add_cancel,zero_add] using! (hH z hz).2.add hrow

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

theorem jet_limit (hh : 0 < h) (he : 0 ≤ e)
    {H : ℕ → Point40 d → ℝ} (hH : ∀ n, Model40 μ δ (c.corrected n) (H n))
    {z : Point40 d} (hz : Shell40 μ z) :
    Tendsto (fun n => fderiv ℝ (H n) z) atTop
      (𝓝 ((-δ) • fderiv ℝ (fun w : Point40 d => axis39 w.2) z)) := by
  obtain ⟨hp,hq,ht⟩ := c.corrected_tendsto hh he z.1
  have hD := (hp.sub_const δ).smul
    (tendsto_const_nhds (x := fderiv ℝ (fun w : Point40 d => axis39 w.2) z))
  have hR := hq.smul
    (tendsto_const_nhds (x := fderiv ℝ (fun w : Point40 d => (beat38 w.2).re) z))
  have hI := ht.smul
    (tendsto_const_nhds (x := fderiv ℝ (fun w : Point40 d => (beat38 w.2).im) z))
  have hlim := (hD.add hR).add hI
  simp only [zero_sub,zero_smul,add_zero] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun n =>
    ((hH n).jet ((c.corrected_le hh he n).diff (hh.trans (width40_lt hh n))) hz).fderiv.symm

private theorem jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D R I : E) {a b t B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (ht : |t| ≤ B) :
    ‖((a-δ) • D + b • R + t • I) - (-δ) • D‖ ≤ B * (‖D‖ + ‖R‖ + ‖I‖) := by
  rw [show ((a-δ) • D + b • R + t • I) - (-δ) • D = a • D + b • R + t • I by
    rw [sub_smul,neg_smul]
    abel]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem jet_le (hh : 0 < h) (he : 0 ≤ e)
    {H : ℕ → Point40 d → ℝ} (hH : ∀ n, Model40 μ δ (c.corrected n) (H n))
    {z : Point40 d} (hz : Shell40 μ z) (n : ℕ) :
    ‖fderiv ℝ (H n) z - (-δ) • fderiv ℝ (fun w : Point40 d => axis39 w.2) z‖ ≤
      budget40 e n * (‖fderiv ℝ (fun w : Point40 d => axis39 w.2) z‖ +
        ‖fderiv ℝ (fun w : Point40 d => (beat38 w.2).re) z‖ +
        ‖fderiv ℝ (fun w : Point40 d => (beat38 w.2).im) z‖) := by
  have hC := c.corrected_le hh he n
  have hr := hh.trans (width40_lt hh n)
  rw [((hH n).jet (hC.diff hr) hz).fderiv]
  exact jet_bound _ _ _ (hC.p.bound hr z.1) (hC.q.bound hr z.1) (hC.t.bound hr z.1)

end Chain40
end KAMDrift.MatrixNF
