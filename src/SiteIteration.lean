import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Infinite convergence and a coordinate tail bound for the two-site averaging recurrence. -/

open Filter
open scoped Topology

namespace KAMSite

def AveragingRecurrence (C G : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ n, η (n + 1) ≤ C * (4 : ℝ)^n * (η n)^2 / G

def weightedError (η : ℕ → ℝ) (n : ℕ) : ℝ := (4 : ℝ)^n * η n

noncomputable def normalizedError (C G : ℝ) (η : ℕ → ℝ) (n : ℕ) : ℝ :=
  (4 * C / G) * weightedError η n

private theorem weighted_nonneg {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (n : ℕ) :
    0 ≤ weightedError η n :=
  mul_nonneg (pow_nonneg (by norm_num) _) (hη n)

private theorem normalized_nonneg {C G : ℝ} {η : ℕ → ℝ}
    (hC : 0 < C) (hG : 0 < G) (hη : ∀ n, 0 ≤ η n) (n : ℕ) :
    0 ≤ normalizedError C G η n :=
  mul_nonneg (by positivity) (weighted_nonneg hη n)

private theorem weighted_step {C G : ℝ} {η : ℕ → ℝ}
    (hstep : AveragingRecurrence C G η) (n : ℕ) :
    weightedError η (n + 1) ≤ (4 * C / G) * (weightedError η n)^2 := by
  unfold weightedError
  calc
    _ ≤ (4 : ℝ)^(n + 1) * (C * (4 : ℝ)^n * (η n)^2 / G) :=
      mul_le_mul_of_nonneg_left (hstep n) (by positivity)
    _ = _ := by rw [pow_succ]; ring

private theorem normalized_step {C G : ℝ} {η : ℕ → ℝ}
    (hC : 0 < C) (hG : 0 < G) (hstep : AveragingRecurrence C G η) (n : ℕ) :
    normalizedError C G η (n + 1) ≤ (normalizedError C G η n)^2 := by
  unfold normalizedError
  calc
    _ ≤ (4 * C / G) * ((4 * C / G) * (weightedError η n)^2) :=
      mul_le_mul_of_nonneg_left (weighted_step hstep n) (by positivity)
    _ = _ := by ring

/-- The normalized recurrence has a double exponential bound from every starting index. -/
theorem normalized_error_le {C G : ℝ} {η : ℕ → ℝ}
    (hC : 0 < C) (hG : 0 < G) (hη : ∀ n, 0 ≤ η n)
    (hstep : AveragingRecurrence C G η) (m n : ℕ) :
    normalizedError C G η (m + n) ≤ (normalizedError C G η m) ^ (2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ]
    calc
      _ ≤ (normalizedError C G η (m + n))^2 := normalized_step hC hG hstep (m + n)
      _ ≤ ((normalizedError C G η m) ^ (2^n))^2 :=
        pow_le_pow_left₀ (normalized_nonneg hC hG hη (m + n)) ih 2
      _ = _ := by rw [← pow_mul, pow_succ (2 : ℕ) n]

private theorem normalized_le_half {C G : ℝ} {η : ℕ → ℝ}
    (hC : 0 < C) (hG : 0 < G) (hη : ∀ n, 0 ≤ η n)
    (hinit : η 0 ≤ G / (8 * C)) (hstep : AveragingRecurrence C G η) (n : ℕ) :
    normalizedError C G η n ≤ 1 / 2 := by
  induction n with
  | zero =>
    calc
      _ = (4 * C / G) * η 0 := by simp [normalizedError, weightedError]
      _ ≤ (4 * C / G) * (G / (8 * C)) := mul_le_mul_of_nonneg_left hinit (by positivity)
      _ = _ := by
        field_simp [hC.ne', hG.ne']
        ring
  | succ n ih =>
    calc
      _ ≤ (normalizedError C G η n)^2 := normalized_step hC hG hstep n
      _ ≤ (1 / 2 : ℝ)^2 := pow_le_pow_left₀ (normalized_nonneg hC hG hη n) ih 2
      _ ≤ _ := by norm_num

/-- A small initial error gives the normalized bound `(1/2)^(2^n)`. -/
theorem normalized_error_le_half_pow {C G : ℝ} {η : ℕ → ℝ}
    (hC : 0 < C) (hG : 0 < G) (hη : ∀ n, 0 ≤ η n)
    (hinit : η 0 ≤ G / (8 * C)) (hstep : AveragingRecurrence C G η) (n : ℕ) :
    normalizedError C G η n ≤ (1 / 2 : ℝ) ^ (2^n) := by
  have h := normalized_error_le hC hG hη hstep 0 n
  simp only [zero_add] at h
  exact h.trans (pow_le_pow_left₀ (normalized_nonneg hC hG hη 0)
    (normalized_le_half hC hG hη hinit hstep 0) _)

private theorem weighted_step_half {C G : ℝ} {η : ℕ → ℝ}
    (hC : 0 < C) (hG : 0 < G) (hη : ∀ n, 0 ≤ η n)
    (hinit : η 0 ≤ G / (8 * C)) (hstep : AveragingRecurrence C G η) (n : ℕ) :
    weightedError η (n + 1) ≤ weightedError η n * (1 / 2) := by
  calc
    _ ≤ (4 * C / G) * (weightedError η n)^2 := weighted_step hstep n
    _ = weightedError η n * normalizedError C G η n := by unfold normalizedError; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalized_le_half hC hG hη hinit hstep n)
      (weighted_nonneg hη n)

/-- The weighted errors are summable, with a bound controlled by the current error. -/
theorem weighted_error_tail {C G : ℝ} {η : ℕ → ℝ}
    (hC : 0 < C) (hG : 0 < G) (hη : ∀ n, 0 ≤ η n)
    (hinit : η 0 ≤ G / (8 * C)) (hstep : AveragingRecurrence C G η) (n : ℕ) :
    Summable (fun m => weightedError η (n + m)) ∧
      (∑' m, weightedError η (n + m)) ≤ 2 * weightedError η n := by
  have hdom (m : ℕ) : weightedError η (n + m) ≤ weightedError η n * (1 / 2 : ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ]
      calc
        _ ≤ weightedError η (n + m) * (1 / 2) := weighted_step_half hC hG hη hinit hstep (n + m)
        _ ≤ (weightedError η n * (1 / 2 : ℝ)^m) * (1 / 2) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ, mul_assoc]
  have hg := hasSum_geometric_two.mul_left (weightedError η n)
  have hs := Summable.of_nonneg_of_le (fun m => weighted_nonneg hη (n + m)) hdom hg.summable
  refine ⟨hs, (hs.tsum_le_tsum hdom hg.summable).trans ?_⟩
  exact hg.tsum_eq.le.trans_eq (mul_comm _ _)

/-- Coordinate changes with the averaging step bound converge in a complete metric space. -/
theorem coordinates_converge {X : Type*} [MetricSpace X] [CompleteSpace X]
    {C G K : ℝ} {η : ℕ → ℝ} {y : ℕ → X}
    (hC : 0 < C) (hG : 0 < G) (hK : 0 ≤ K) (hη : ∀ n, 0 ≤ η n)
    (hinit : η 0 ≤ G / (8 * C)) (hstep : AveragingRecurrence C G η)
    (hmove : ∀ n, dist (y n) (y (n + 1)) ≤ K * weightedError η n) :
    ∃ z, Tendsto y atTop (𝓝 z) ∧ ∀ n, dist (y n) z ≤ 2 * K * weightedError η n := by
  have hs : Summable (weightedError η) := by
    simpa only [zero_add] using (weighted_error_tail hC hG hη hinit hstep 0).1
  let d := fun n => K * weightedError η n
  have hds : Summable d := hs.mul_left K
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hmove hds)
  refine ⟨z, hz, ?_⟩
  intro n
  calc
    _ ≤ ∑' m, d (n + m) := dist_le_tsum_of_dist_le_of_tendsto d hmove hds hz n
    _ = K * ∑' m, weightedError η (n + m) := by
      change (∑' m, K * weightedError η (n + m)) = _
      rw [tsum_mul_left]
    _ ≤ K * (2 * weightedError η n) :=
      mul_le_mul_of_nonneg_left (weighted_error_tail hC hG hη hinit hstep n).2 hK
    _ = _ := by ring

/-- An additive residual controlled by the averaging error vanishes at the coordinate limit. -/
theorem exact_averaging_limit {X E : Type*} [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup E]
    {C G K : ℝ} {η : ℕ → ℝ} {y : ℕ → X} {F H : X → E}
    (hC : 0 < C) (hG : 0 < G) (hK : 0 ≤ K) (hη : ∀ n, 0 ≤ η n)
    (hinit : η 0 ≤ G / (8 * C)) (hstep : AveragingRecurrence C G η)
    (hmove : ∀ n, dist (y n) (y (n + 1)) ≤ K * weightedError η n)
    (hF : Continuous F) (hH : Continuous H) (hres : ∀ n, ‖F (y n) - H (y n)‖ ≤ η n) :
    ∃ z, Tendsto y atTop (𝓝 z) ∧ (∀ n, dist (y n) z ≤ 2 * K * weightedError η n) ∧ F z = H z := by
  obtain ⟨z, hz, htail⟩ := coordinates_converge hC hG hK hη hinit hstep hmove
  have hw : Summable (weightedError η) := by
    simpa only [zero_add] using (weighted_error_tail hC hG hη hinit hstep 0).1
  have hle (n : ℕ) : η n ≤ weightedError η n := by
    unfold weightedError
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)) (hη n)
  have hsη := Summable.of_nonneg_of_le hη hle hw
  have hdist : Tendsto (fun n => dist (F (y n)) (H (y n))) atTop (𝓝 (dist (F z) (H z))) :=
    ((hF.tendsto z).comp hz).dist ((hH.tendsto z).comp hz)
  have hzero : Tendsto (fun n => dist (F (y n)) (H (y n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm _ _).le.trans (hres n))
      hsη.tendsto_atTop_zero
  exact ⟨z, hz, htail, dist_eq_zero.mp (tendsto_nhds_unique hdist hzero)⟩

end KAMSite
