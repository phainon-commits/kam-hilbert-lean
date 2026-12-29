import ScalarCoefficientBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-! Turning the absolute Taylor tail budget into real fold error estimates.
The differentiated terms are dominated on the open radius 0.406 by the weights
at radius 0.41. The second derivative retains the factor |u| before summation. -/
noncomputable section
open scoped BigOperators
open Set

namespace KAMFoldReal

def errSeries (e : ℕ → ℝ) (u : ℝ) : ℝ := ∑' n, e n * u^(n+3)

structure TailBudget (e : ℕ → ℝ) : Prop where
  summable : Summable (fun n => |e n| * (41/100:ℝ)^(n+3))
  bound : (∑' n, |e n| * (41/100:ℝ)^(n+3)) ≤ 3/10^8

private def tailRadius : ℝ := 41/100
private def openRadius : ℝ := 203/500
private def tailDecay : ℝ := 249/250

private def tailWeight (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  |e n| * tailRadius^(n+3)

private def errTerm (e : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ := e n * u^(n+3)

private def velTerm (e : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (e n * ((n:ℝ)+3)) * u^(n+2)

private def accTerm (e : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (e n * ((n:ℝ)+3) * ((n:ℝ)+2)) * u^(n+1)

private theorem tailRadius_nonneg : 0 ≤ tailRadius := by norm_num [tailRadius]
private theorem tailDecay_nonneg : 0 ≤ tailDecay := by norm_num [tailDecay]
private theorem tailDecay_lt_one : tailDecay < 1 := by norm_num [tailDecay]

private theorem tailWeight_nonneg (e : ℕ → ℝ) (n : ℕ) : 0 ≤ tailWeight e n :=
  mul_nonneg (abs_nonneg _) (pow_nonneg tailRadius_nonneg _)

private theorem uniform_decay_power (n : ℕ) : tailDecay^n ≤ 1 :=
  pow_le_one₀ tailDecay_nonneg tailDecay_lt_one.le

private theorem cubic_factor (n : ℕ) : ((n:ℝ)+3)*tailDecay^n ≤ 252 := by
  have h := KAMScalarCertificate.geometric_derivative_factor tailDecay_nonneg tailDecay_lt_one n
  have h₁ : ((n:ℝ)+1)*tailDecay^n ≤ 250 :=
    h.trans_eq (by norm_num [tailDecay])
  calc
    _ = ((n:ℝ)+1)*tailDecay^n+2*tailDecay^n := by ring
    _ ≤ 250+2*1 := add_le_add h₁
      (mul_le_mul_of_nonneg_left (uniform_decay_power n) (by norm_num))
    _ = _ := by norm_num

private theorem quadratic_factor (n : ℕ) : ((n:ℝ)+2)*tailDecay^n ≤ 252 :=
  (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)+2 ≤ (n:ℝ)+3)
    (pow_nonneg tailDecay_nonneg n)).trans (cubic_factor n)

private theorem power_on_open_radius {u : ℝ} (hu : |u| ≤ openRadius) (n : ℕ) :
    |u|^n ≤ tailRadius^n*(tailDecay^n)^2 := by
  have hr : |u| ≤ tailRadius*tailDecay^2 := hu.trans (by norm_num [openRadius,tailRadius,tailDecay])
  calc
    _ ≤ (tailRadius*tailDecay^2)^n := pow_le_pow_left₀ (abs_nonneg u) hr n
    _ = _ := by rw [mul_pow, ← pow_mul tailDecay 2 n, pow_mul' tailDecay 2 n]

private theorem first_power_bound {u : ℝ} (hu : |u| ≤ openRadius) (n : ℕ) :
    ((n:ℝ)+3)*|u|^n ≤ 252*tailRadius^n := by
  have hn : 0 ≤ (n:ℝ)+3 := by positivity
  have hp := pow_nonneg tailDecay_nonneg n
  have hps : (tailDecay^n)^2 ≤ tailDecay^n := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left (uniform_decay_power n) hp).trans_eq (mul_one _)
  calc
    _ ≤ ((n:ℝ)+3)*(tailRadius^n*(tailDecay^n)^2) :=
      mul_le_mul_of_nonneg_left (power_on_open_radius hu n) hn
    _ ≤ ((n:ℝ)+3)*(tailRadius^n*tailDecay^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hps (pow_nonneg tailRadius_nonneg n)) hn
    _ = (((n:ℝ)+3)*tailDecay^n)*tailRadius^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cubic_factor n) (pow_nonneg tailRadius_nonneg n)

private theorem second_power_bound {u : ℝ} (hu : |u| ≤ openRadius) (n : ℕ) :
    ((n:ℝ)+3)*((n:ℝ)+2)*|u|^n ≤ 252^2*tailRadius^n := by
  have hn₁ : 0 ≤ (n:ℝ)+3 := by positivity
  have hn₂ : 0 ≤ (n:ℝ)+2 := by positivity
  calc
    _ ≤ ((n:ℝ)+3)*((n:ℝ)+2)*(tailRadius^n*(tailDecay^n)^2) :=
      mul_le_mul_of_nonneg_left (power_on_open_radius hu n) (mul_nonneg hn₁ hn₂)
    _ = ((((n:ℝ)+3)*tailDecay^n)*(((n:ℝ)+2)*tailDecay^n))*tailRadius^n := by ring
    _ ≤ 252*252*tailRadius^n := mul_le_mul_of_nonneg_right
      (mul_le_mul (cubic_factor n) (quadratic_factor n)
        (mul_nonneg hn₂ (pow_nonneg tailDecay_nonneg n)) (by norm_num))
      (pow_nonneg tailRadius_nonneg n)
    _ = _ := by rw [pow_two]

private theorem errTerm_bound (e : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : |u| ≤ openRadius) :
    |errTerm e n u| ≤ tailWeight e n := by
  rw [errTerm,tailWeight,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hu.trans (by norm_num [openRadius,tailRadius])) _)
    (abs_nonneg _)

private theorem velTerm_bound (e : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : |u| ≤ openRadius) :
    |velTerm e n u| ≤ 1000*tailWeight e n := by
  have hn : 0 ≤ (n:ℝ)+3 := by positivity
  have hu₂ : |u|^2 ≤ tailRadius^2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hu.trans (by norm_num [openRadius,tailRadius])) 2
  have hshape : ((n:ℝ)+3)*|u|^(n+2) ≤ 1000*tailRadius^(n+3) := by
    calc
      _ = |u|^2 * (((n:ℝ)+3)*|u|^n) := by rw [pow_add]; ring
      _ ≤ tailRadius^2 * (252*tailRadius^n) :=
        mul_le_mul hu₂ (first_power_bound hu n)
          (mul_nonneg hn (pow_nonneg (abs_nonneg _) n)) (pow_nonneg tailRadius_nonneg 2)
      _ = (252*tailRadius^2) * tailRadius^n := by ring
      _ ≤ (1000*tailRadius^3) * tailRadius^n :=
        mul_le_mul_of_nonneg_right (by norm_num [tailRadius]) (pow_nonneg tailRadius_nonneg n)
      _ = _ := by rw [pow_add]; ring
  simp only [velTerm,tailWeight,abs_mul,abs_pow,abs_of_nonneg hn]
  calc
    _ = |e n| * (((n:ℝ)+3)*|u|^(n+2)) := mul_assoc _ _ _
    _ ≤ |e n| * (1000*tailRadius^(n+3)) := mul_le_mul_of_nonneg_left hshape (abs_nonneg _)
    _ = _ := by ring

private theorem accTerm_bound (e : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : |u| ≤ openRadius) :
    |accTerm e n u| ≤ (1000000*|u|)*tailWeight e n := by
  have hn₁ : 0 ≤ (n:ℝ)+3 := by positivity
  have hn₂ : 0 ≤ (n:ℝ)+2 := by positivity
  have hshape : ((n:ℝ)+3)*((n:ℝ)+2)*|u|^(n+1) ≤ (1000000*|u|)*tailRadius^(n+3) := by
    calc
      _ = |u| * (((n:ℝ)+3)*((n:ℝ)+2)*|u|^n) := by rw [pow_succ]; ring
      _ ≤ |u| * (252^2*tailRadius^n) := mul_le_mul_of_nonneg_left (second_power_bound hu n) (abs_nonneg _)
      _ ≤ |u| * ((1000000*tailRadius^3)*tailRadius^n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by norm_num [tailRadius]) (pow_nonneg tailRadius_nonneg n))
          (abs_nonneg _)
      _ = _ := by rw [pow_add]; ring
  simp only [accTerm,tailWeight,abs_mul,abs_pow,abs_of_nonneg hn₁,abs_of_nonneg hn₂]
  calc
    _ = |e n| * (((n:ℝ)+3)*((n:ℝ)+2)*|u|^(n+1)) := by ring
    _ ≤ |e n| * ((1000000*|u|)*tailRadius^(n+3)) := mul_le_mul_of_nonneg_left hshape (abs_nonneg _)
    _ = _ := by ring

private theorem hasDerivAt_errTerm (e : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (errTerm e n) (velTerm e n u) u := by
  have hn : n+3-1 = n+2 := by omega
  change HasDerivAt (fun y => e n * y^(n+3)) (velTerm e n u) u
  simpa only [velTerm,Nat.cast_add,Nat.cast_ofNat,hn,mul_assoc] using!
    (hasDerivAt_pow (n+3) u).const_mul (e n)

private theorem hasDerivAt_velTerm (e : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (velTerm e n) (accTerm e n u) u := by
  have hn : n+2-1 = n+1 := by omega
  change HasDerivAt (fun y => (e n * ((n:ℝ)+3))*y^(n+2)) (accTerm e n u) u
  simpa only [accTerm,Nat.cast_add,Nat.cast_ofNat,hn,mul_assoc] using!
    (hasDerivAt_pow (n+2) u).const_mul (e n * ((n:ℝ)+3))

private theorem errTerm_zero (e : ℕ → ℝ) (n : ℕ) : errTerm e n 0 = 0 := by
  rw [errTerm,zero_pow (by omega : n+3 ≠ 0),mul_zero]

private theorem velTerm_zero (e : ℕ → ℝ) (n : ℕ) : velTerm e n 0 = 0 := by
  rw [velTerm,zero_pow (by omega : n+2 ≠ 0),mul_zero]

private theorem absolute_tsum_bound {f g : ℕ → ℝ} (hg : Summable g)
    (hb : ∀ n, |f n| ≤ g n) : |∑' n, f n| ≤ ∑' n, g n := by
  have hf : Summable (fun n => |f n|) := hg.of_nonneg_of_le (fun _ => abs_nonneg _) hb
  calc
    _ ≤ ∑' n, |f n| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)
    _ ≤ _ := hf.tsum_le_tsum hb hg

private theorem bound_from_ball {u : ℝ} (hu : u ∈ Metric.ball (0:ℝ) openRadius) :
    |u| ≤ openRadius := by
  apply le_of_lt
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hu

private theorem closedInterval_in_ball {u : ℝ} (hu : u ∈ Icc (0:ℝ) (81/200)) :
    u ∈ Metric.ball (0:ℝ) openRadius := by
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
  exact hu.2.trans_lt (by norm_num [openRadius])

theorem TailBudget.derivatives {e : ℕ → ℝ} (h : TailBudget e) :
    ∃ V A : ℝ → ℝ,
      (∀ u ∈ Icc (0:ℝ) (81/200), HasDerivAt (errSeries e) (V u) u) ∧
      (∀ u ∈ Icc (0:ℝ) (81/200), HasDerivAt V (A u) u) ∧
      (∀ u ∈ Icc (0:ℝ) (81/200), |errSeries e u| ≤ 3/10^8) ∧
      (∀ u ∈ Icc (0:ℝ) (81/200), |V u| ≤ 1/1000) ∧
      (∀ u ∈ Icc (0:ℝ) (81/200), |A u| ≤ u) ∧
      errSeries e 0 = 0 ∧ V 0 = 0 := by
  let V (u : ℝ) := ∑' n, velTerm e n u
  let A (u : ℝ) := ∑' n, accTerm e n u
  have hW : Summable (tailWeight e) := h.summable
  have hWs : (∑' n, tailWeight e n) ≤ 3/10^8 := h.bound
  have h0 : (0:ℝ) ∈ Metric.ball 0 openRadius := by
    rw [Metric.mem_ball,dist_self]
    norm_num [openRadius]
  have hpre : IsPreconnected (Metric.ball (0:ℝ) openRadius) := (convex_ball _ _).isPreconnected
  have hErr0 : Summable (fun n => errTerm e n 0) := by simp only [errTerm_zero,summable_zero]
  have hVel0 : Summable (fun n => velTerm e n 0) := by simp only [velTerm_zero,summable_zero]
  have hVelU (n : ℕ) (u : ℝ) (hu : u ∈ Metric.ball (0:ℝ) openRadius) :
      ‖velTerm e n u‖ ≤ 1000*tailWeight e n :=
    (Real.norm_eq_abs _).trans_le (velTerm_bound e n (bound_from_ball hu))
  have hAccU (n : ℕ) (u : ℝ) (hu : u ∈ Metric.ball (0:ℝ) openRadius) :
      ‖accTerm e n u‖ ≤ 1000000*tailWeight e n := by
    rw [Real.norm_eq_abs]
    have hb := bound_from_ball hu
    have ha : |u| ≤ 1 := hb.trans (by norm_num [openRadius])
    exact (accTerm_bound e n hb).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1000000)).trans_eq (mul_one _))
      (tailWeight_nonneg e n))
  refine ⟨V,A,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    change HasDerivAt (fun y => ∑' n, errTerm e n y) (∑' n, velTerm e n u) u
    exact hasDerivAt_tsum_of_isPreconnected (g := errTerm e) (g' := velTerm e)
      (hW.mul_left 1000) Metric.isOpen_ball hpre
      (fun n y _ => hasDerivAt_errTerm e n y) hVelU h0 hErr0 (closedInterval_in_ball hu)
  · intro u hu
    change HasDerivAt (fun y => ∑' n, velTerm e n y) (∑' n, accTerm e n u) u
    exact hasDerivAt_tsum_of_isPreconnected (g := velTerm e) (g' := accTerm e)
      (hW.mul_left 1000000) Metric.isOpen_ball hpre
      (fun n y _ => hasDerivAt_velTerm e n y) hAccU h0 hVel0 (closedInterval_in_ball hu)
  · intro u hu
    exact (absolute_tsum_bound hW (fun n => errTerm_bound e n
      (bound_from_ball (closedInterval_in_ball hu)))).trans hWs
  · intro u hu
    have hb := bound_from_ball (closedInterval_in_ball hu)
    calc
      _ ≤ ∑' n, 1000*tailWeight e n :=
        absolute_tsum_bound (hW.mul_left 1000) (fun n => velTerm_bound e n hb)
      _ = 1000*(∑' n, tailWeight e n) := tsum_mul_left
      _ ≤ 1000*(3/10^8) := mul_le_mul_of_nonneg_left hWs (by norm_num)
      _ ≤ _ := by norm_num
  · intro u hu
    have hb := bound_from_ball (closedInterval_in_ball hu)
    have hc : 0 ≤ 1000000*|u| := mul_nonneg (by norm_num) (abs_nonneg u)
    calc
      _ ≤ ∑' n, (1000000*|u|)*tailWeight e n :=
        absolute_tsum_bound (hW.mul_left _) (fun n => accTerm_bound e n hb)
      _ = (1000000*|u|)*(∑' n, tailWeight e n) := tsum_mul_left
      _ ≤ (1000000*|u|)*(3/10^8) := mul_le_mul_of_nonneg_left hWs hc
      _ ≤ _ := by rw [abs_of_nonneg hu.1]; nlinarith only [hu.1]
  · change (∑' n, errTerm e n 0) = 0
    simp only [errTerm_zero,tsum_zero]
  · simp only [V,velTerm_zero,tsum_zero]

end KAMFoldReal
