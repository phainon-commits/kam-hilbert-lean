import Control40

/-! A strip schedule for the quadratic iteration.  The loss grows as 64ⁿ and
the error budget contracts as 8192⁻ⁿ, leaving a summable 128⁻ⁿ majorant. -/
noncomputable section
namespace KAMDrift.MatrixNF

def width40 (h : ℝ) (n : ℕ) := h + h / (2 : ℝ) ^ n
def budget40 (e : ℝ) (n : ℕ) := e / (8192 : ℝ) ^ n

variable {γ γ₀ h D δ e a : ℝ}

theorem width40_zero (h : ℝ) : width40 h 0 = 2*h := by
  simp [width40,two_mul]

theorem width40_lt (hh : 0 < h) (n : ℕ) : h < width40 h n := by
  unfold width40
  exact lt_add_of_pos_right _ (by positivity)

theorem width40_gap (h : ℝ) (n : ℕ) :
    width40 h n - width40 h (n+1) = h/2/(2:ℝ)^n := by
  unfold width40
  rw [pow_succ]
  field_simp
  ring

theorem width40_step (hh : 0 < h) (n : ℕ) : width40 h (n+1) < width40 h n := by
  rw [← sub_pos,width40_gap]
  positivity

theorem budget40_zero (e : ℝ) : budget40 e 0 = e := by simp [budget40]

theorem budget40_nn (he : 0 ≤ e) (n : ℕ) : 0 ≤ budget40 e n := by
  unfold budget40
  positivity

theorem toll40_one (hg : 0 < γ) (hg₀ : 0 < γ₀) (hh : 0 < h) :
    1 ≤ toll40 γ γ₀ h := by
  unfold toll40 loss38
  apply le_add_of_le_of_nonneg
  · exact le_add_of_nonneg_right (by positivity)
  · positivity

theorem toll40_le (hg : 0 < γ) (_hg₀ : 0 < γ₀) (hh : 0 < h) (n : ℕ) :
    toll40 γ γ₀ (width40 h n - width40 h (n+1)) ≤ toll40 γ γ₀ (h/2) * 64^n := by
  rw [width40_gap]
  have hpow : (h/2/(2:ℝ)^n)^6 = (h/2)^6 / (64:ℝ)^n := by
    rw [div_pow,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have hexp : Real.exp (h/2/(2:ℝ)^n) ≤ Real.exp (h/2) :=
    Real.exp_le_exp.mpr (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hscale (x y : ℝ) :
      x / (h/2/(2:ℝ)^n)^6 / y = x / (h/2)^6 / y * 64^n := by
    rw [hpow,div_div_eq_mul_div]
    ring
  unfold toll40
  rw [add_mul,add_mul,one_mul,mul_assoc 2]
  refine add_le_add (add_le_add (one_le_pow₀ (by norm_num)) ?_) (hscale _ _).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [loss38,Nat.mul_one,pow_one,hscale]
  gcongr

theorem toll40_budget (hg : 0 < γ) (hg₀ : 0 < γ₀) (hh : 0 < h) (he : 0 ≤ e) (n : ℕ) :
    toll40 γ γ₀ (width40 h n - width40 h (n+1)) * budget40 e n ≤
      toll40 γ γ₀ (h/2) * e / (128:ℝ)^n := by
  refine (mul_le_mul_of_nonneg_right (toll40_le hg hg₀ hh n) (budget40_nn he _)).trans ?_
  unfold budget40
  rw [show (8192:ℝ) = 64 * 128 by norm_num,mul_pow]
  exact le_of_eq (by field_simp)

theorem budget40_half (hg : 0 < γ) (hg₀ : 0 < γ₀) (hh : 0 < h) (he : 0 ≤ e)
    (hD : 0 ≤ D) (hs : 8192*64*(1+D)*toll40 γ γ₀ (h/2)^2*e ≤ 1) (n : ℕ) :
    toll40 γ γ₀ (h/2) * e / (128:ℝ)^n ≤ 1/2 := by
  have hL := toll40_one hg hg₀ (show 0 < h/2 by positivity)
  have hL' : 0 ≤ toll40 γ γ₀ (h/2) := zero_le_one.trans hL
  refine (div_le_self (mul_nonneg hL' he) (one_le_pow₀ (by norm_num))).trans ?_
  rw [le_div_iff₀ (by norm_num),mul_comm _ 2,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ he) hs
  calc
    _ ≤ 2 * toll40 γ γ₀ (h/2)^2 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem budget40_next (hg : 0 < γ) (hg₀ : 0 < γ₀) (hh : 0 < h) (he : 0 ≤ e)
    (hδ : |δ| ≤ D) (hs : 8192*64*(1+D)*toll40 γ γ₀ (h/2)^2*e ≤ 1) (n : ℕ) :
    64*(1+|δ|)*(toll40 γ γ₀ (width40 h n - width40 h (n+1)) * budget40 e n)^2 ≤
      budget40 e (n+1) := by
  have hD := (abs_nonneg _).trans hδ
  have hn := zero_le_one.trans (toll40_one hg hg₀ (sub_pos.mpr (width40_step hh n)))
  have hp := pow_le_pow_left₀ (mul_nonneg hn (budget40_nn he n)) (toll40_budget hg hg₀ hh he n) 2
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hδ 1) (by norm_num))
    hp (sq_nonneg _) (by positivity)).trans ?_
  have hcost : 64 * (1 + D) * (toll40 γ γ₀ (h/2) * e)^2 ≤ e / 8192 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ = 8192 * 64 * (1 + D) * toll40 γ γ₀ (h/2)^2 * e * e := by ring
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right hs he
      _ = e := one_mul _
  rw [div_pow,← mul_div_assoc,← pow_mul,Nat.mul_comm n 2,pow_mul,budget40,pow_succ (8192:ℝ),
    mul_comm _ (8192:ℝ),← div_div]
  refine (div_le_div_of_nonneg_right hcost (by positivity)).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

private theorem budget40_hasSum (e : ℝ) :
    HasSum (budget40 e) (e * (1 - (8192:ℝ)⁻¹)⁻¹) := by
  unfold budget40
  simpa only [div_eq_mul_inv,inv_pow] using
    (hasSum_geometric_of_lt_one (r := (8192:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left e

theorem budget40_sum (e : ℝ) : Summable (budget40 e) :=
  (budget40_hasSum e).summable

theorem budget40_le (he : 0 ≤ e) : ∑' n, budget40 e n ≤ 2*e := by
  rw [(budget40_hasSum e).tsum_eq,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ he
  norm_num

private theorem majorant40_hasSum (a : ℝ) :
    HasSum (fun n : ℕ => a/(128:ℝ)^n) (a * (1 - (128:ℝ)⁻¹)⁻¹) := by
  simpa only [div_eq_mul_inv,inv_pow] using
    (hasSum_geometric_of_lt_one (r := (128:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left a

theorem majorant40_sum (a : ℝ) : Summable (fun n : ℕ => a/(128:ℝ)^n) :=
  (majorant40_hasSum a).summable

theorem majorant40_le (ha : 0 ≤ a) : ∑' n : ℕ, a/(128:ℝ)^n ≤ 2*a := by
  rw [(majorant40_hasSum a).tsum_eq,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ ha
  norm_num

end KAMDrift.MatrixNF
