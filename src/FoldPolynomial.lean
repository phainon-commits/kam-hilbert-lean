import FoldCoefficients
import FoldReal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The polynomial and its derivatives, evaluated at rational points by
natural numbers. Every comparison is performed by the Lean kernel. -/
noncomputable section
namespace KAMFoldReal.Numerical

def series : List ℕ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | a::as, n, x => (a:ℝ)*x^n + series as (n+2) x

def diffCoeffs : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a::as, n => a*n :: diffCoeffs as (n+2)

def grid : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a::as, n, m =>
    a*m^n*1000^(2*(as.length+1)) + grid as (n+2) m

theorem series_deriv (C : List ℕ) (n : ℕ) (x : ℝ) :
    HasDerivAt (series C (n+1)) (series (diffCoeffs C (n+1)) n x) x := by
  induction C generalizing n with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x
    exact hasDerivAt_const x _
  | cons a as ih =>
    change HasDerivAt (fun y => (a:ℝ)*y^(n+1)+series as (n+3) y)
      ((↑(a*(n+1)):ℝ)*x^n + series (diffCoeffs as (n+3)) (n+2) x) x
    rw [Nat.cast_mul, mul_assoc]
    exact ((hasDerivAt_pow (n+1) x).const_mul (a:ℝ)).add (ih (n+2))

theorem series_nonneg (C : List ℕ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ series C n x := by
  induction C generalizing n with
  | nil => exact le_rfl
  | cons a as ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx n)) (ih _)

theorem series_zero (C : List ℕ) (n : ℕ) :
    series C (n+1) 0 = 0 := by
  induction C generalizing n with
  | nil => rfl
  | cons a as ih =>
    rw [series,zero_pow (by omega : n+1 ≠ 0), mul_zero, zero_add]
    exact ih (n+2)

theorem cast_grid (C : List ℕ) (n m : ℕ) :
    (grid C n m:ℝ) = series C n ((m:ℝ)/1000)*(1000:ℝ)^(n+2*C.length) := by
  induction C generalizing n with
  | nil => simp [grid,series]
  | cons a as ih =>
    rw [grid,series,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,ih,add_mul]
    have h : ((m:ℝ)/1000)^n*1000^n = (m:ℝ)^n := by
      rw [← mul_pow]
      congr 1
      ring
    congr 1
    · rw [pow_add (1000:ℝ) n, ← mul_assoc, mul_assoc (a:ℝ),h]
    · rw [show n+2+2*as.length=n+2*(as.length+1) by omega]

theorem denom_pos : (0:ℝ)<denom := by
  exact_mod_cast (show (0:ℕ)<denom from by decide +kernel)

theorem upper_grid (C : List ℕ) (n m k : ℕ)
    (h : grid C n m * 1000000 < k*(denom*1000^(n+2*C.length))) :
    series C n ((m:ℝ)/1000)/denom < (k:ℝ)/1000000 := by
  have h' : (grid C n m:ℝ)*1000000 < (k:ℝ)*(denom*1000^(n+2*C.length)) := by
    exact_mod_cast h
  rw [cast_grid] at h'
  apply (div_lt_div_iff₀ denom_pos (by norm_num : (0:ℝ) < 1000000)).2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1000:ℝ)^(n+2*C.length) by positivity)
  rw [mul_right_comm _ (1000000:ℝ),mul_assoc (k:ℝ)]
  exact h'

theorem lower_grid (C : List ℕ) (n m k : ℕ)
    (h : k*(denom*1000^(n+2*C.length)) < grid C n m * 1000000) :
    (k:ℝ)/1000000 < series C n ((m:ℝ)/1000)/denom := by
  have h' : (k:ℝ)*(denom*1000^(n+2*C.length)) < (grid C n m:ℝ)*1000000 := by
    exact_mod_cast h
  rw [cast_grid] at h'
  apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 1000000) denom_pos).2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1000:ℝ)^(n+2*C.length) by positivity)
  rw [mul_right_comm _ (1000000:ℝ),mul_assoc (k:ℝ)]
  exact h'

def poly (x : ℝ) : ℝ := x - series numerators 3 x / denom
def velocity (x : ℝ) : ℝ := 1 - series (diffCoeffs numerators 3) 2 x / denom
def accel (x : ℝ) : ℝ := 0 - series (diffCoeffs (diffCoeffs numerators 3) 2) 1 x / denom

theorem poly_deriv (x : ℝ) : HasDerivAt poly (velocity x) x :=
  (hasDerivAt_id x).sub ((series_deriv numerators 2 x).div_const (denom:ℝ))

theorem velocity_deriv (x : ℝ) : HasDerivAt velocity (accel x) x :=
  (hasDerivAt_const x (1:ℝ)).sub
    ((series_deriv (diffCoeffs numerators 3) 1 x).div_const (denom:ℝ))

theorem poly_zero : poly 0 = 0 := by rw [poly,series_zero numerators 2,zero_div,sub_zero]

theorem velocity_zero : velocity 0 = 1 := by
  rw [velocity,series_zero (diffCoeffs numerators 3) 1,zero_div,sub_zero]

private theorem coeff_lower {C : List ℕ} {x : ℝ} (hx : 0 < x)
    (h : denom < C.headD 0) : x < series C 1 x / denom := by
  cases C with
  | nil =>
    have h' : denom < 0 := h
    exact False.elim ((Nat.not_lt_zero _) h')
  | cons a as =>
    have hc : (denom:ℝ) < a := by exact_mod_cast (show denom < a from h)
    rw [lt_div_iff₀ denom_pos,series,pow_one,mul_comm x]
    exact (mul_lt_mul_of_pos_right hc hx).trans_le
      (le_add_of_nonneg_right (series_nonneg as 3 hx.le))

theorem negative_curvature {x : ℝ} (hx : 0 < x) : accel x < -x := by
  rw [accel,zero_sub,neg_lt_neg_iff]
  exact coeff_lower hx (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem pointwise_certificate :
    14/100 < velocity (9/25) ∧
    5/1000 < velocity (369/1000) ∧
    velocity (37/100) < -(6/1000) ∧
    302494/1000000 < poly (9/25) ∧
    303185/1000000 < poly (369/1000) ∧
    2903/10000 < poly radius ∧ poly radius < 2904/10000 := by
  have h₁ := upper_grid (diffCoeffs numerators 3) 2 360 860000 (by decide +kernel)
  have h₂ := upper_grid (diffCoeffs numerators 3) 2 369 995000 (by decide +kernel)
  have h₃ := lower_grid (diffCoeffs numerators 3) 2 370 1006000 (by decide +kernel)
  have h₄ := upper_grid numerators 3 360 57506 (by decide +kernel)
  have h₅ := upper_grid numerators 3 369 65815 (by decide +kernel)
  have h₆ := upper_grid numerators 3 405 114700 (by decide +kernel)
  have h₇ := lower_grid numerators 3 405 114600 (by decide +kernel)
  unfold velocity poly radius
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [show (360:ℝ)/1000=9/25 by norm_num] at h₁ h₄
  rw [show (370:ℝ)/1000=37/100 by norm_num] at h₃
  rw [show (405:ℝ)/1000=81/200 by norm_num] at h₆ h₇
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],
    by linarith only [h₄],by linarith only [h₅],by linarith only [h₆],by linarith only [h₇]⟩

end KAMFoldReal.Numerical

