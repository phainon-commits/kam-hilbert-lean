import RotorHamiltonian
import RotorMean

/-! One cohomological solve supplies the scalar generating function. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

/-- Center the pulled-back Lagrangian and integrate it in the base direction. -/
theorem Solution.generate {ω ν : Frequency d} {F u p V : Fn d} {γ τ N : ℝ}
    (h : Solution (lift ω) (lift ν) F u p) (hω : Diophantine γ τ ω)
    (hγ : 0 < γ) (hτ : 0 < τ) (he : ‖lift ν‖ ≤ 1)
    (hV : RF 2 V) (hb : Bnd 2 V N) :
    ∃ (S : Fn d) (k : ℂ) (M : ℝ), Generating (lift ω) (lift ν) u p V S k M := by
  have hu : Bnd (1 / 2) u (1 / 8) := h.ub.mono (by norm_num)
  have hPull : RF (1 / 2) (pull (lift ν) u V) :=
    rf_pull he (real_lift ν) (by norm_num) h.upr hu hV
  have hkin : RF (1 / 2) (fun z : Point d => (p z)^2 / 2) := by
    have hc : RF (1 / 2) (fun _ : Point d => (2 : ℂ)⁻¹) := RF.const (by simp)
    have hp := (h.ppr.mul h.ppr).mul hc
    change RF (1 / 2) (fun z : Point d => (p z * p z) * (2 : ℂ)⁻¹) at hp
    simpa only [pow_two, div_eq_mul_inv] using hp
  let L := lagrangian (lift ν) u p V
  have hL : RF (1 / 2) L := hPull.add hkin
  have bL : Bnd (1 / 2) L (N + 1) := by
    intro z hz
    have hPullz : ‖pull (lift ν) u V z‖ ≤ N :=
      hb _ (pull_mem he (by norm_num) hu hz)
    have hkinz : ‖(p z)^2 / (2 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_pow, Complex.norm_two]
      exact (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (h.pb z hz) 2) (by norm_num)).trans (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add hPullz hkinz)
  obtain ⟨hreg, hzero, breset⟩ := hL.reg.reset_all (by norm_num) bL
  have hS := hreg.solve (σ := (1 / 12 : ℝ)) (by norm_num) breset hzero
    hω hγ hτ (by norm_num) (by norm_num)
  have hquarter : (1 / 2 : ℝ) - 1 / 12 - 1 / 12 - 1 / 12 = 1 / 4 := by norm_num
  rw [hquarter] at hS
  refine ⟨inverse ω (reset L), modes L 0, costValue d γ τ (1 / 12) (2 * (N + 1)), ?_⟩
  exact ⟨⟨hS.regular, hL.real.reset.inverse ω⟩, hS.value, hL.real.zeroMode,
    fun z hz => hS.equation z hz⟩

end KAMRotor
