import PositiveIndexSum

/-! Scalar envelopes for the normalized physical action after angular inversion. -/
noncomputable section
open scoped BigOperators

namespace KAMModeSums

def displacementEnvelope (γ c : ℝ) (j : ℕ) : ℝ := γ*c/(index j)^2

def parameterEnvelope (c : ℝ) (j : ℕ) : ℝ := (c/(1-c))/(index j)^2

theorem angle_parameter_bound {γ c d w : ℝ} (hγ : 0 < γ) (hc : c < 1)
    (hw : w ≤ c*w+c*d/γ) :
    w ≤ (c/(γ*(1-c))) * d := by
  have hc' : 0 < 1-c := sub_pos.mpr hc
  have he : (c/(γ*(1-c))) * d = (c*d/γ)/(1-c) := by
    field_simp [hγ.ne',hc'.ne']
  rw [he]
  apply (le_div_iff₀ hc').2
  linarith only [hw]

theorem physical_displacement_bound {γ c v : ℝ} (hγ : 0 ≤ γ) (j : ℕ)
    (hv : |v| ≤ c/(index j)^10) :
    |γ * (index j)^8 * v| ≤ displacementEnvelope γ c j := by
  have hj := index_pos j
  have hmul : 0 ≤ γ * (index j)^8 := mul_nonneg hγ (pow_nonneg hj.le _)
  rw [abs_mul, abs_of_nonneg hmul]
  calc
    _ ≤ (γ * (index j)^8) * (c/(index j)^10) := mul_le_mul_of_nonneg_left hv hmul
    _ = _ := by
      unfold displacementEnvelope
      field_simp [hj.ne']

theorem physical_parameter_bound {γ c d w v v' : ℝ} (hγ : 0 < γ) (hc₀ : 0 ≤ c) (hc : c < 1)
    (j : ℕ) (hw : w ≤ c*w+c*d/γ) (hv : |v-v'| ≤ (c/(index j)^10)*(d/γ+w)) :
    |γ * (index j)^8 * v - γ * (index j)^8 * v'| ≤ parameterEnvelope c j * d := by
  have hj := index_pos j
  have hc' : 0 < 1-c := sub_pos.mpr hc
  have hmul : 0 ≤ γ * (index j)^8 := mul_nonneg hγ.le (pow_nonneg hj.le _)
  rw [← mul_sub, abs_mul, abs_of_nonneg hmul]
  calc
    _ ≤ (γ * (index j)^8) * ((c/(index j)^10)*(d/γ+w)) :=
      mul_le_mul_of_nonneg_left hv hmul
    _ ≤ (γ * (index j)^8) * ((c/(index j)^10)*(d/γ+(c/(γ*(1-c)))*d)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (angle_parameter_bound hγ hc hw))
          (div_nonneg hc₀ (pow_nonneg hj.le _))) hmul
    _ = _ := by
      unfold parameterEnvelope
      field_simp [hγ.ne',hc'.ne',hj.ne']
      all_goals ring

theorem displacement_envelope_summable (γ c : ℝ) : Summable (displacementEnvelope γ c) := by
  change Summable (fun j => γ*c/(index j)^2)
  refine ((index_power_sum 1 (by decide)).1.mul_left (γ*c)).congr ?_
  intro j
  exact mul_one_div _ _

theorem parameter_envelope_summable (c : ℝ) : Summable (parameterEnvelope c) := by
  change Summable (fun j => (c/(1-c))/(index j)^2)
  refine ((index_power_sum 1 (by decide)).1.mul_left (c/(1-c))).congr ?_
  intro j
  exact mul_one_div _ _

theorem weighted_parameter_envelope_summable (c : ℝ) :
    Summable (fun j => (1/(index j)^2) * parameterEnvelope c j) := by
  refine ((index_power_sum 3 (by decide)).1.mul_left (c/(1-c))).congr ?_
  intro j
  unfold parameterEnvelope
  field_simp [(index_pos j).ne']

end KAMModeSums
