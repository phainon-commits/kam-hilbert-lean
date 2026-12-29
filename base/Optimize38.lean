import Equation38
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

/-- A finite-order stopping rule. It does not assert convergence at
fixed nonzero gap error as the number of terms goes to infinity. -/
theorem stop38 {γ r e : ℝ} (hg : 0 < γ) (hr : 0 < r) (n : ℕ)
    (he : 2 * |e| * (6*(n:ℝ))^6 ≤ (3*γ) * r^6) :
    |e|^n * loss38 γ r n ≤ Real.exp r * (1/2:ℝ)^n := by
  have hf : ((6*n).factorial : ℝ) ≤ (6*(n:ℝ))^(6*n) := by
    exact_mod_cast Nat.factorial_le_pow (6*n)
  have hb : |e| * (6*(n:ℝ))^6 / (3*γ*r^6) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [he]
  calc
    _ ≤ |e|^n * (Real.exp r * (6*(n:ℝ))^(6*n) / r^(6*n) / (3*γ)^n) := by
      unfold loss38
      gcongr
    _ = Real.exp r * (|e| * (6*(n:ℝ))^6 / (3*γ*r^6))^n := by
      rw [div_pow,mul_pow (3*γ),mul_pow |e|,pow_mul,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n)
      (Real.exp_pos _).le

theorem stopped38 {d : ℕ} {ω : Frequency d} {δ γ ρ σ : ℝ} {S : Signal32 d}
    (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 ω δ γ) (hg : 0 < γ) (n : ℕ) (p : Ang25 d) (x : Pair25)
    (he : 2 * |gap38 x-δ| * (6*(n:ℝ))^6 ≤ (3*γ) * (ρ-σ)^6) :
    |residual38 S ω δ n p x| ≤ Real.exp (ρ-σ) * (1/2:ℝ)^n *
      (total37 x * S.cost ρ * (|(beat38 x).re|+|(beat38 x).im|)) :=
  (residual38_bound hS hs ht h hg n p x).trans
    (mul_le_mul_of_nonneg_right (stop38 hg (sub_pos.mpr ht) n he)
      (mul_nonneg (mul_nonneg (total37_nn _) (S.cost_nonneg _)) (by positivity)))

end KAMDrift.MatrixNF
