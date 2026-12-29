import CountableBudget
import Mathlib.Tactic.FieldSimp

/-! Numeric bounds in (10), the scheduled exponential coefficient, and
summable strip losses. -/
noncomputable section
open scoped BigOperators

namespace KAMCountable

theorem quadratic_total {α L e residual taylor : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hL : 1 ≤ L)
    (hR : residual ≤ 1098*L^3*e^2/α) (hT : taylor ≤ 4050*L^4*e^2) :
    residual+taylor ≤ 8192*L^4*e^2/α := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hpow : L^3 ≤ L^4 := by
    calc
      L^3 = L^3*1 := (mul_one _).symm
      _ ≤ L^3*L := mul_le_mul_of_nonneg_left hL (pow_nonneg hL₀ _)
      _ = L^4 := (pow_succ L 3).symm
  have hpow' : 1098*L^3*e^2 ≤ 1098*L^4*e^2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 1098)) (sq_nonneg _)
  have hR' := hR.trans (div_le_div_of_nonneg_right hpow' hα.le)
  have hT₀ : 0 ≤ 4050*L^4*e^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL₀ _)) (sq_nonneg _)
  have hT' : taylor ≤ 4050*L^4*e^2/α := hT.trans ((le_div_iff₀ hα).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hα₁ hT₀))
  have he : 0 ≤ L^4*e^2/α := div_nonneg (mul_nonneg (pow_nonneg hL₀ _) (sq_nonneg _)) hα.le
  calc
    _ ≤ 1098*L^4*e^2/α + 4050*L^4*e^2/α := add_le_add hR' hT'
    _ = 5148*(L^4*e^2/α) := by ring
    _ ≤ 8192*(L^4*e^2/α) := mul_le_mul_of_nonneg_right (by norm_num) he
    _ = _ := by ring

def inverseCost (α : ℝ) : ℝ := Real.exp (100/α)

theorem inverseCost_ge_one {α : ℝ} (hα : 0 < α) : 1 ≤ inverseCost α := by
  unfold inverseCost
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (div_nonneg (by norm_num) hα.le)

private theorem prefactor_le_exp {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    8192/α ≤ Real.exp (20/α) := by
  let u : ℝ := 1/α
  have hu : 1 ≤ u := (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hα₁)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hup : u ≤ u^5 := le_self_pow₀ hu (by norm_num : (5:ℕ) ≠ 0)
  have hexp := Real.pow_div_factorial_le_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) hu₀) 5
  calc
    _ = 8192*u := by unfold u; ring
    _ ≤ 8192*u^5 := mul_le_mul_of_nonneg_left hup (by norm_num)
    _ ≤ ((20:ℝ)^5/120)*u^5 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hu₀ _)
    _ = (20*u)^5/(Nat.factorial 5 : ℝ) := by
      have he : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [he]
      ring
    _ ≤ Real.exp (20*u) := hexp
    _ = _ := by unfold u; congr 1; ring

theorem exponential_coefficients {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    180*(inverseCost α)^2/α ≤ Real.exp (420/α) ∧
      8192*(inverseCost α)^4/α ≤ Real.exp (420/α) := by
  have hL := inverseCost_ge_one hα
  have hL₀ : 0 ≤ inverseCost α := zero_le_one.trans hL
  have hpow : (inverseCost α)^2 ≤ (inverseCost α)^4 :=
    pow_le_pow_right₀ hL (by norm_num)
  have hQ : 8192*(inverseCost α)^4/α ≤ Real.exp (420/α) := by
    calc
      _ = (8192/α)*Real.exp (400/α) := by
        unfold inverseCost
        rw [← Real.exp_nat_mul (100/α) 4]
        have he : ((4:ℕ):ℝ)*(100/α) = 400/α := by
          norm_num
          all_goals ring
        rw [he]
        ring
      _ ≤ Real.exp (20/α)*Real.exp (400/α) :=
        mul_le_mul_of_nonneg_right (prefactor_le_exp hα hα₁) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_,hQ⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (by norm_num : (180:ℝ) ≤ 8192) hpow (pow_nonneg hL₀ _) (by norm_num))
    hα.le).trans hQ

def initialLoss (h : ℝ) : ℝ := min 1 h/16
def stripLoss (h : ℝ) (n : ℕ) : ℝ := initialLoss h/lossSize n
def scheduleC (h : ℝ) : ℝ := 420/initialLoss h

theorem initialLoss_pos {h : ℝ} (hh : 0 < h) : 0 < initialLoss h :=
  div_pos (lt_min zero_lt_one hh) (by norm_num)

theorem lossSize_ge_one (n : ℕ) : 1 ≤ lossSize n := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  unfold lossSize
  nlinarith only [hn,sq_nonneg (n:ℝ)]

theorem scheduleC_large {h : ℝ} (hh : 0 < h) : 32 ≤ scheduleC h := by
  unfold scheduleC
  apply (le_div_iff₀ (initialLoss_pos hh)).mpr
  have hmin : min 1 h ≤ 1 := min_le_left _ _
  unfold initialLoss
  linarith only [hmin]

theorem stripLoss_pos {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 < stripLoss h n :=
  div_pos (initialLoss_pos hh) (zero_lt_one.trans_le (lossSize_ge_one n))

theorem scheduled_coefficients {h : ℝ} (hh : 0 < h) (n : ℕ) :
    180*(inverseCost (stripLoss h n))^2/stripLoss h n ≤ Real.exp (scheduleC h*lossSize n) ∧
      8192*(inverseCost (stripLoss h n))^4/stripLoss h n ≤ Real.exp (scheduleC h*lossSize n) := by
  have hinitial : initialLoss h ≤ 1 := by
    have hm : min 1 h ≤ 1 := min_le_left _ _
    unfold initialLoss
    linarith only [hm]
  have hn : 0 < lossSize n := zero_lt_one.trans_le (lossSize_ge_one n)
  have hloss : stripLoss h n ≤ 1 := (div_le_iff₀ hn).mpr
    (by simpa only [one_mul] using hinitial.trans (lossSize_ge_one n))
  have hscale : 420/stripLoss h n = scheduleC h*lossSize n := by
    unfold stripLoss scheduleC
    field_simp [(initialLoss_pos hh).ne',hn.ne']
    all_goals ring
  rw [← hscale]
  exact exponential_coefficients (stripLoss_pos hh n) hloss

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x-1/(x+1) := by
  have hp : 0 < x+1 := by linarith only [hx]
  calc
    _ ≤ 1/(x*(x+1)) := one_div_le_one_div_of_le (mul_pos hx hp) (by
      nlinarith only [hx])
    _ = _ := by
      field_simp [hx.ne',hp.ne']
      all_goals ring

private theorem reciprocal_prefix (n : ℕ) :
    partialTotal (fun i => 1/lossSize i) (n+1) ≤ 2-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [partialTotal,lossSize,Finset.sum_range_succ]
  | succ n ih =>
    have hx : 0 < (n:ℝ)+1 := by positivity
    calc
      _ = partialTotal (fun i => 1/lossSize i) (n+1) + 1/lossSize (n+1) := by
        simp only [partialTotal,Finset.sum_range_succ]
      _ ≤ (2-1/((n:ℝ)+1)) + (1/((n:ℝ)+1)-1/(((n:ℝ)+1)+1)) := by
        apply add_le_add ih
        simpa only [lossSize,Nat.cast_add,Nat.cast_one] using reciprocal_step hx
      _ = _ := by rw [Nat.cast_succ]; ring

theorem stripLoss_prefix_bound {h : ℝ} (hh : 0 < h) (n : ℕ) :
    partialTotal (stripLoss h) n ≤ 2*initialLoss h := by
  have hrec : partialTotal (fun i => 1/lossSize i) n ≤ 2 := by
    cases n with
    | zero => norm_num [partialTotal]
    | succ n =>
      exact (reciprocal_prefix n).trans (sub_le_self _ (by positivity))
  calc
    _ = initialLoss h * partialTotal (fun i => 1/lossSize i) n := by
      unfold partialTotal
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold stripLoss
      ring
    _ ≤ initialLoss h*2 := mul_le_mul_of_nonneg_left hrec (initialLoss_pos hh).le
    _ = _ := by ring

theorem stripLoss_summable {h : ℝ} (hh : 0 < h) :
    Summable (stripLoss h) ∧ h/2 < h-3*(∑' n, stripLoss h n) := by
  have hn : ∀ n, 0 ≤ stripLoss h n := fun n => (stripLoss_pos hh n).le
  have hp : ∀ n, ∑ i ∈ Finset.range n, stripLoss h i ≤ 2*initialLoss h :=
    stripLoss_prefix_bound hh
  refine ⟨summable_of_sum_range_le hn hp,?_⟩
  have ht := Real.tsum_le_of_sum_range_le hn hp
  have ha : initialLoss h ≤ h/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  linarith only [ht,ha,hh]

theorem stripLoss_step_domain {h : ℝ} (hh : 0 < h) (n : ℕ) :
    0 < 3*stripLoss h n ∧ 3*stripLoss h n < h-3*partialTotal (stripLoss h) n ∧
      stripLoss h n ≤ 1 := by
  have hinit := initialLoss_pos hh
  have hmin₁ : initialLoss h ≤ 1/16 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hminh : initialLoss h ≤ h/16 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hn : 0 < lossSize n := zero_lt_one.trans_le (lossSize_ge_one n)
  have hl : stripLoss h n ≤ initialLoss h := by
    apply (div_le_iff₀ hn).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (lossSize_ge_one n) hinit.le
  refine ⟨mul_pos (by norm_num) (stripLoss_pos hh n),?_,hl.trans (hmin₁.trans (by norm_num))⟩
  linarith only [stripLoss_prefix_bound hh n,hminh,hl,hh]

end KAMCountable
