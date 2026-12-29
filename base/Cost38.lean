import Shift38
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ} {γ ρ σ δ j : ℝ} {ω : Frequency d}
def loss38 (γ r : ℝ) (n : ℕ) : ℝ :=
  (Real.exp r * ((6*n).factorial : ℝ) / r^(6*n)) / (3*γ)^n
theorem weight38 (h : σ < ρ) (m : ℕ) (v : Mode d) :
    stripWeight σ v * (length₁ v + 1) ^ m ≤
      (Real.exp (ρ-σ) * (m.factorial : ℝ) / (ρ - σ) ^ m) * stripWeight ρ v := by
  have hg : 0 < ρ - σ := sub_pos.mpr h
  have he := Real.pow_div_factorial_le_exp _ (mul_nonneg hg.le (add_nonneg (length31_nonneg v) zero_le_one)) m
  rw [mul_pow,div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)] at he
  unfold stripWeight
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hg m)]
  calc
    _ = Real.exp (σ * length₁ v) * ((ρ-σ)^m * (length₁ v + 1)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,show σ * length₁ v +
                    (ρ-σ) * (length₁ v + 1) = (ρ-σ)+ρ * length₁ v by ring,Real.exp_add]
                ring

namespace Signal32
variable {S : Signal32 d}

theorem Good.div38 (hS : S.Good ρ) (h : Safe38 ω δ γ) (hg : 0 < γ)
    (hj : j^2 = 1) (hs : σ < ρ) (n : ℕ) :
    (S.div38 ω δ j n).Good σ ∧ (S.div38 ω δ j n).cost σ ≤ loss38 γ (ρ-σ) n * S.cost ρ := by
  have hp : 0 < (3*γ)^n := by positivity
  have he (i : ℕ) : |(S.div38 ω δ j n).u i| * stripWeight σ ((S.div38 ω δ j n).k i) ≤
      loss38 γ (ρ-σ) n * (|S.u i| * stripWeight ρ (S.k i)) := by
    have hl := mul_le_mul_of_nonneg_left (h.pow hg hj (S.k i) n)
      (Real.exp_pos (σ * length₁ (S.k i))).le
    rw [← mul_div_assoc,← mul_div_assoc] at hl
    have h' := hl.trans (div_le_div_of_nonneg_right (weight38 hs (6*n) (S.k i)) hp.le)
    have hh := mul_le_mul_of_nonneg_left h' (abs_nonneg (S.u i))
    simp only [stripWeight,Signal32.div38,abs_div,abs_pow,loss38] at hh ⊢
    convert! hh using 1 <;> ring
  have ht := hS.weighted.summable.mul_left (loss38 γ (ρ-σ) n)
  have hm := ht.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) he
  exact ⟨hm,(hm.tsum_le_tsum he ht).trans_eq tsum_mul_left⟩

theorem probe38_bound (hS : S.Good σ) (hs : 0 < σ) (hj : |j| = 1) (p : Ang25 d) (w : ℂ) :
    |S.probe38 j p w| ≤ S.cost σ * (|w.re| + |w.im|) := by
  rw [probe38,mul_add]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,hj,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hS.val_le hs p) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hS.quad38.val_le hs p) (abs_nonneg _))
end Signal32
end KAMDrift.MatrixNF
