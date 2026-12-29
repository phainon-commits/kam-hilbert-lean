import CountableEstimates
import Mathlib.Analysis.Real.Sqrt

/-! Scalar estimates for the weighted nonzero Fourier modes. -/
noncomputable section

namespace KAMCountable

theorem inverse_amplitude {γ D u : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hu : γ/D ≤ |u|) :
    |u⁻¹| ≤ D/γ := by
  rw [abs_inv]
  exact (inv_anti₀ (div_pos hγ hD) hu).trans_eq (by rw [inv_div])

/-- Lipschitz estimate using only the two good parameter endpoints. -/
theorem inverse_difference {γ D u v M d : ℝ} (hγ : 0 < γ) (hD : 0 < D)
    (hu : γ/D ≤ |u|) (hv : γ/D ≤ |v|) (h : |u-v| ≤ M*d) :
    |u⁻¹-v⁻¹| ≤ M*d*D^2/γ^2 := by
  have hδ : 0 < γ/D := div_pos hγ hD
  have hu₀ : u ≠ 0 := abs_pos.mp (hδ.trans_le hu)
  have hv₀ : v ≠ 0 := abs_pos.mp (hδ.trans_le hv)
  have hpos : 0 ≤ M*d := (abs_nonneg _).trans h
  have hden : (γ/D)^2 ≤ |u| * |v| := by
    rw [pow_two]
    exact mul_le_mul hu hv hδ.le (abs_nonneg _)
  have he : u⁻¹-v⁻¹ = (v-u)/(u*v) := by
    field_simp [hu₀,hv₀]
    all_goals ring
  rw [he,abs_div,abs_mul,abs_sub_comm v u]
  calc
    _ ≤ M*d/(|u| * |v|) := div_le_div_of_nonneg_right h (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ M*d/(γ/D)^2 := div_le_div_of_nonneg_left hpos (pow_pos hδ _) hden
    _ = _ := by
      field_simp [hγ.ne',hD.ne']
      all_goals ring

theorem inverse_weighted_endpoint {γ D u v M d : ℝ} (hγ : 0 < γ) (hD : 0 < D) (hd : 0 < d)
    (hu : γ/D ≤ |u|) (hv : γ/D ≤ |v|) (h : |u-v| ≤ M*d) :
    |u⁻¹| + γ * |u⁻¹-v⁻¹| / d ≤ (D+M*D^2)/γ := by
  have hs : γ * |u⁻¹-v⁻¹| / d ≤ M*D^2/γ := by
    calc
      _ ≤ γ*(M*d*D^2/γ^2)/d := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inverse_difference hγ hD hu hv h) hγ.le) hd.le
      _ = _ := by
        field_simp [hγ.ne',hd.ne']
        all_goals ring
  exact (add_le_add (inverse_amplitude hγ hD hu) hs).trans_eq (by ring)

/-- Complete the square against the exponential Fourier weight. -/
theorem cutoff_absorption {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) :
    Real.exp (20*Real.sqrt M)*Real.exp (-α*M) ≤ inverseCost α := by
  unfold inverseCost
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ hα).mpr
  have hs := sq_nonneg (α*Real.sqrt M-10)
  rw [sub_sq,mul_pow,Real.sq_sqrt hM] at hs
  nlinarith only [hs]

/-- Convert the divisor growth estimate from the mode-counting argument
into the strip-loss estimate used by the iteration. -/
theorem weighted_inverse_loss {α M D γ : ℝ} (hα : 0 < α) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hgrowth : D+M*D^2 ≤ Real.exp (20*Real.sqrt M)) :
    ((D+M*D^2)/γ)*Real.exp (-α*M) ≤ inverseCost α/γ := by
  calc
    _ = ((D+M*D^2)*Real.exp (-α*M))/γ := by ring
    _ ≤ (Real.exp (20*Real.sqrt M)*Real.exp (-α*M))/γ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hgrowth (Real.exp_pos _).le) hγ.le
    _ ≤ _ := div_le_div_of_nonneg_right (cutoff_absorption hα hM) hγ.le

end KAMCountable
