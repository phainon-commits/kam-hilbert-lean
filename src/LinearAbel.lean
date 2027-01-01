import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Abel summation and logarithmic means of Cesaro-convergent sequences. -/

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace KAMPure

/-- The first `n` terms of a zero-indexed real sequence. -/
def abelPrefix (d : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, d j

/-- The first `n` terms with weights `1 / (j + 1)`. -/
def abelReciprocalSum (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, d j / ((j : ℝ) + 1)

private theorem abelPrefix_succ (d : ℕ → ℝ) (n : ℕ) :
    abelPrefix d (n + 1) = abelPrefix d n + d n := by
  simp only [abelPrefix, sum_range_succ]

private theorem abelReciprocalSum_succ (d : ℕ → ℝ) (n : ℕ) :
    abelReciprocalSum d (n + 1) = abelReciprocalSum d n + d n / ((n : ℝ) + 1) := by
  simp only [abelReciprocalSum, sum_range_succ]

/-- Finite Abel summation with reciprocal weights. -/
theorem abel_reciprocal_sum_succ (d : ℕ → ℝ) (n : ℕ) :
    abelReciprocalSum d (n + 1) = abelPrefix d (n + 1) / ((n : ℝ) + 1) +
      ∑ j ∈ range n, abelPrefix d (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  induction n with
  | zero => simp [abelPrefix, abelReciprocalSum]
  | succ n ih =>
      rw [abelReciprocalSum_succ d (n + 1), ih, sum_range_succ, abelPrefix_succ d (n + 1)]
      simp [Nat.cast_succ]
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      have h₃ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h₁, h₂, h₃]
      ring

/-- An equivalent formula expressing the interior sum as a weighted mean of
the prefix averages. The zero-indexed term vanishes. -/
theorem abel_reciprocal_sum_eq_prefix_mean (d : ℕ → ℝ) (n : ℕ) :
    abelReciprocalSum d n = abelPrefix d n / (n : ℝ) +
      ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ * (abelPrefix d j / (j : ℝ)) := by
  cases n with
  | zero => simp [abelReciprocalSum]
  | succ n =>
      rw [abel_reciprocal_sum_succ d n, sum_range_succ']
      simp [Nat.cast_succ]
      rw [add_right_inj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring, ← div_div]
      exact div_eq_inv_mul _ _

/-- The real form of the harmonic weights used in the finite sums. -/
theorem abel_harmonic_eq_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  simp only [Nat.cast_succ]

private theorem abel_log_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem abel_harmonic_atTop :
    Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  exact tendsto_atTop_mono log_add_one_le_harmonic (abel_log_atTop.comp (tendsto_add_atTop_nat 1))

private theorem tendsto_nonneg_weighted_prefix_mean (w u : ℕ → ℝ) {τ : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hmass : Tendsto (abelPrefix w) atTop atTop)
    (hu : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => (∑ j ∈ range n, w j * u j) / abelPrefix w n) atTop (𝓝 τ) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu (ε / 2) (half_pos hε)
  let C := ∑ j ∈ range N, w j * |u j - τ|
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hmass.eventually_ge_atTop (max 1 (C / (ε / 2) + 1)))
  refine ⟨max N K, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnK : K ≤ n := (le_max_right _ _).trans hn
  have hmass_lower := hK n hnK
  have hpos : 0 < abelPrefix w n := lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans hmass_lower)
  have hhead : C < abelPrefix w n * (ε / 2) := by
    apply (div_lt_iff₀ (half_pos hε)).mp
    exact (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hmass_lower)
  have hbound : (∑ j ∈ range n, w j * |u j - τ|) ≤ C + (ε / 2) * abelPrefix w n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnN
    have htail : (∑ j ∈ range m, w (N + j) * |u (N + j) - τ|) ≤
        (ε / 2) * ∑ j ∈ range m, w (N + j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hj : |u (N + j) - τ| < ε / 2 := by
        simpa only [Real.dist_eq] using hN (N + j) (Nat.le_add_right N j)
      rw [mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left hj.le (hw (N + j))
    have htail_mass : (∑ j ∈ range m, w (N + j)) ≤ abelPrefix w (N + m) := by
      rw [abelPrefix, sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => hw j)
    rw [sum_range_add]
    exact add_le_add le_rfl
      (htail.trans (mul_le_mul_of_nonneg_left htail_mass (half_pos hε).le))
  have hsubtract : (∑ j ∈ range n, w j * u j) / abelPrefix w n - τ =
      (∑ j ∈ range n, w j * (u j - τ)) / abelPrefix w n := by
    rw [show (∑ j ∈ range n, w j * (u j - τ)) =
        (∑ j ∈ range n, w j * u j) - abelPrefix w n * τ by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, abelPrefix]]
    field_simp [ne_of_gt hpos] <;> ring
  rw [Real.dist_eq, hsubtract, abs_div, abs_of_pos hpos]
  apply (div_lt_iff₀ hpos).2
  calc
    |∑ j ∈ range n, w j * (u j - τ)| ≤ ∑ j ∈ range n, |w j * (u j - τ)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range n, w j * |u j - τ| := by
      exact sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hw j)]
    _ ≤ C + (ε / 2) * abelPrefix w n := hbound
    _ < abelPrefix w n * (ε / 2) + (ε / 2) * abelPrefix w n :=
      add_lt_add_left hhead _
    _ = ε * abelPrefix w n := by ring

/-- Reciprocal weighting preserves a Cesaro limit after harmonic normalization. -/
theorem tendsto_abel_reciprocal_mean {d : ℕ → ℝ} {τ : ℝ}
    (h : Tendsto (fun n => abelPrefix d n / (n : ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n => abelReciprocalSum d n / (harmonic n : ℝ)) atTop (𝓝 τ) := by
  let w : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hw (n : ℕ) : abelPrefix w n = (harmonic n : ℝ) := (abel_harmonic_eq_sum n).symm
  have hmass : Tendsto (abelPrefix w) atTop atTop :=
    abel_harmonic_atTop.congr' (Eventually.of_forall fun n => (hw n).symm)
  have hmean := tendsto_nonneg_weighted_prefix_mean w (fun n => abelPrefix d n / (n : ℝ))
    (fun j => by dsimp [w]; positivity) hmass h
  simp only [hw] at hmean
  have hboundary := h.div_atTop abel_harmonic_atTop
  have hsum := hboundary.add hmean
  simpa only [w, zero_add, ← add_div, ← abel_reciprocal_sum_eq_prefix_mean] using hsum

/-- The harmonic numbers are asymptotic to the logarithm. -/
theorem tendsto_abel_harmonic_div_log :
    Tendsto (fun n : ℕ => (harmonic n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hdiff := Real.tendsto_harmonic_sub_log.div_atTop abel_log_atTop
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add hdiff
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [abel_log_atTop.eventually_ge_atTop (1 : ℝ)] with n hn
  have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  field_simp [hne]
  ring

/-- Reciprocal weighting preserves the Cesaro limit with logarithmic normalization. -/
theorem tendsto_abel_reciprocal_log {d : ℕ → ℝ} {τ : ℝ}
    (h : Tendsto (fun n => abelPrefix d n / (n : ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n => abelReciprocalSum d n / Real.log (n : ℝ)) atTop (𝓝 τ) := by
  have ht := (tendsto_abel_reciprocal_mean h).mul tendsto_abel_harmonic_div_log
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [abel_harmonic_atTop.eventually_ge_atTop (1 : ℝ),
    abel_log_atTop.eventually_ge_atTop (1 : ℝ)] with n hh hl
  have hne : (harmonic n : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hh)
  have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hl)
  field_simp [hne, hlog]

end KAMPure
