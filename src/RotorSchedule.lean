import RotorCore

/-! Strip widths, fee bounds, and a geometric majorant for the rotor iteration. -/

noncomputable section

open Filter KAMGeneral.Band KAMGeneral.Divisor
open scoped Topology

namespace KAMRotor

private theorem half_pow_le_one (n : ℕ) : (1/2 : ℝ)^n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem width_succ (n : ℕ) : width (n + 1) = width n - 16 * slice n := by
  simp only [width, slice, pow_succ]
  ring

theorem width_bounds (n : ℕ) : 1/2 < width n ∧ width n ≤ 1 := by
  have hpos : 0 < (1/2 : ℝ)^n := by positivity
  unfold width
  exact ⟨by linarith only [hpos], by linarith only [half_pow_le_one n]⟩

theorem slice_bounds (n : ℕ) : 0 < slice n ∧ slice n ≤ 1 := by
  unfold slice
  exact ⟨by positivity, by linarith only [half_pow_le_one n]⟩

theorem bank_bounds (n : ℕ) : 0 ≤ bank n ∧ bank n ≤ 1/64 := by
  have hpow : 0 ≤ (1/2 : ℝ)^n := by positivity
  unfold bank
  exact ⟨by linarith only [half_pow_le_one n], by linarith only [hpow]⟩

theorem bank_succ (n : ℕ) : bank n + allowance n = bank (n + 1) := by
  simp only [bank, allowance, pow_succ]
  ring

theorem summable_allowance : Summable allowance := by
  unfold allowance
  exact (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).summable.mul_left _

private theorem div_slice (a : ℝ) (n : ℕ) :
    a / slice n = (a / slice 0) * (2 : ℝ)^n := by
  have hs : slice n * (2 : ℝ)^n = slice 0 := by
    unfold slice
    rw [mul_assoc, ← mul_pow]
    norm_num
  apply (div_eq_iff (slice_bounds n).1.ne').2
  calc
    _ = (a / slice 0) * slice 0 := (div_mul_cancel₀ _ (slice_bounds 0).1.ne').symm
    _ = (a / slice 0) * (slice n * (2 : ℝ)^n) :=
      congrArg (fun x : ℝ => (a / slice 0) * x) hs.symm
    _ = _ := by ring

private theorem loss_slice (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    loss a (slice n) = loss a (slice 0) * ((2 : ℝ)^a)^n := by
  have hpow : ((2 : ℝ)^n)^a = ((2 : ℝ)^a)^n := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  unfold loss
  rw [div_slice a n, Real.mul_rpow (div_nonneg ha (slice_bounds 0).1.le) (by positivity), hpow]
  ring

private theorem three_div_slice_pow (d n : ℕ) :
    (3 / slice n)^d = (3 / slice 0)^d * ((2 : ℝ)^d)^n := by
  rw [div_slice 3 n, mul_pow, pow_right_comm (2 : ℝ) n d]

private theorem grad_cost_slice (d n : ℕ) :
    gradCost d (slice n) = gradCost d (slice 0) * (2 * (2 : ℝ)^d)^n := by
  unfold gradCost
  rw [loss_slice 1 zero_le_one n, Real.rpow_one, three_div_slice_pow d n, mul_pow]
  ring

private theorem solve_cost_slice (d n : ℕ) (γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    costValue d γ τ (slice n) 1 =
      costValue d γ τ (slice 0) 1 * ((2 : ℝ)^τ * (2 : ℝ)^d)^n := by
  unfold costValue
  rw [loss_slice τ hτ n, three_div_slice_pow d n, mul_pow]
  ring

/-- Both rotor fees fit one geometric envelope. A faster geometric error
majorant pays the allocated displacement and the quadratic error estimate. -/
theorem rotor_schedule (d : ℕ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    {b : ℝ} (hb : 0 < b) :
    ∃ W η : ℕ → ℝ, η 0 ≤ b ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ n, 0 < η n ∧ Fees d γ τ (slice n) (W n) ∧
        stepPrice (W n) * η n ≤ allowance n ∧
        stepPrice (W n) * (η n)^2 ≤ η (n + 1) := by
  let A : ℝ := max 1 (max (gradCost d (slice 0)) (costValue d γ τ (slice 0) 1))
  let B : ℝ := max (2 * (2 : ℝ)^d) ((2 : ℝ)^τ * (2 : ℝ)^d)
  let W (n : ℕ) := A * B^n
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hB : 1 ≤ B := by
    have hpow : 1 ≤ (2 : ℝ)^d := one_le_pow₀ (by norm_num)
    exact (show (1 : ℝ) ≤ 2 * (2 : ℝ)^d by linarith only [hpow]).trans (le_max_left _ _)
  have hfees (n : ℕ) : Fees d γ τ (slice n) (W n) := by
    have hgrad : gradCost d (slice 0) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    have hsolve : costValue d γ τ (slice 0) 1 ≤ A :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hsolve_nonneg : 0 ≤ costValue d γ τ (slice 0) 1 := by
      have hσ := (slice_bounds 0).1
      unfold costValue
      exact mul_nonneg (div_nonneg (loss_pos hτ hσ).le hγ.le)
        (mul_nonneg zero_le_one (pow_nonneg (div_nonneg (by norm_num) hσ.le) _))
    refine ⟨hA.trans (le_mul_of_one_le_right hApos.le (one_le_pow₀ hB)), ?_, ?_⟩
    · rw [grad_cost_slice]
      calc
        _ ≤ A * (2 * (2 : ℝ)^d)^n := mul_le_mul_of_nonneg_right hgrad (by positivity)
        _ ≤ W n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n) hApos.le
    · rw [solve_cost_slice d n γ hτ.le]
      calc
        _ ≤ costValue d γ τ (slice 0) 1 * B^n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n) hsolve_nonneg
        _ ≤ W n := mul_le_mul_of_nonneg_right hsolve (pow_nonneg (zero_le_one.trans hB) _)
  let C : ℝ := 65536 * A^4
  let D : ℝ := B^4
  let q : ℝ := (1/2) / D
  let a : ℝ := min b (min ((1/128) / C) (q / C))
  let η (n : ℕ) := a * q^n
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 1 ≤ D := one_le_pow₀ hB
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hq : 0 < q := div_pos (by norm_num) hDpos
  have hqhalf : q ≤ 1/2 := div_le_self (by norm_num) hD
  have ha : 0 < a := lt_min hb (lt_min (div_pos (by norm_num) hC) (div_pos hq hC))
  have hη (n : ℕ) : 0 < η n := mul_pos ha (pow_pos hq n)
  have hcap : C * a ≤ 1/128 := by
    have ha' : a ≤ (1/128) / C := (min_le_right _ _).trans (min_le_left _ _)
    rw [mul_comm C a]
    exact (le_div_iff₀ hC).mp ha'
  have hcontract : C * a ≤ q := by
    have ha' : a ≤ q / C := (min_le_right _ _).trans (min_le_right _ _)
    rw [mul_comm C a]
    exact (le_div_iff₀ hC).mp ha'
  have hprice (n : ℕ) : stepPrice (W n) = C * D^n := by
    change 65536 * (A * B^n)^4 = (65536 * A^4) * (B^4)^n
    rw [mul_pow, pow_right_comm B n 4]
    ring
  have hDq : D * q = 1/2 := by
    change D * ((1/2) / D) = 1/2
    rw [mul_comm, div_mul_cancel₀ _ hDpos.ne']
  have hmove (n : ℕ) : stepPrice (W n) * η n = (C * a) * (1/2 : ℝ)^n := by
    change stepPrice (W n) * (a * q^n) = _
    rw [hprice]
    calc
      _ = (C * a) * (D^n * q^n) := by ring
      _ = _ := by rw [← mul_pow, hDq]
  have hlimit : Tendsto η atTop (𝓝 0) := by
    have hq' : q < 1 := hqhalf.trans_lt (by norm_num)
    simpa only [η, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul a
  refine ⟨W, η, ?_, hlimit, fun n => ⟨hη n, hfees n, ?_, ?_⟩⟩
  · simpa only [η, pow_zero, mul_one] using (show a ≤ b from min_le_left _ _)
  · rw [hmove, allowance]
    exact mul_le_mul_of_nonneg_right hcap (by positivity)
  · have hmove_le : stepPrice (W n) * η n ≤ q := by
      rw [hmove]
      exact (mul_le_of_le_one_right (mul_nonneg hC.le ha.le) (half_pow_le_one n)).trans hcontract
    calc
      _ = (stepPrice (W n) * η n) * η n := by ring
      _ ≤ q * η n := mul_le_mul_of_nonneg_right hmove_le (hη n).le
      _ = η (n + 1) := by simp only [η, pow_succ]; ring

end KAMRotor
