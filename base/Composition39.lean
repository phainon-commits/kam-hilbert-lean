import Derivative39
import Canonical39
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Infinite ordered compositions at a fixed angle. Summability of a common
majorant is an input. The estimates work on bounded mass sets, without
any compactness assumption on Hilbert balls. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology
open scoped InnerProductSpace ContDiff

structure Sequence39 where
  r : ℕ → ℝ
  s : ℕ → ℝ
  c : ℕ → ℝ
  hr : ∀ i, |r i| ≤ c i
  hs : ∀ i, |s i| ≤ c i
  summable : Summable c

namespace Sequence39
variable (T : Sequence39) {x : Pair25} {R : ℝ}

def front : ℕ → Pair25 → Pair25
  | 0 => id
  | n+1 => step39 (T.r n) (T.s n) ∘ front n

def tangent (n : ℕ) := fderiv ℝ (T.front n)

def size := ∑' i, T.c i

def tail (n : ℕ) := ∑' i, T.c (n+i)

def rate (R : ℝ) := 12 * R + 48 * R * (1 + 12 * T.size * R)

def growth (R : ℝ) := Real.exp (T.rate R * T.size)

theorem cn (n : ℕ) : 0 ≤ T.c n := (abs_nonneg _).trans (T.hr n)

theorem size_nn : 0 ≤ T.size := tsum_nonneg T.cn

theorem rate_nn (h : 0 ≤ R) : 0 ≤ T.rate R := by
  have := T.size_nn
  unfold rate
  positivity

theorem preserved (n : ℕ) (x : Pair25) : total37 (T.front n x) = total37 x := by
  induction n with
  | zero => rfl
  | succ n h => rw [front,Function.comp_apply,step39_total,h]

theorem regular (n : ℕ) : ContDiff ℝ ω (T.front n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n h =>
    rw [front,Function.comp_def]
    unfold step39
    exact mix39_family contDiff_const (twist39_family contDiff_const h)

theorem single (n : ℕ) (x : Pair25) :
    DifferentiableAt ℝ (step39 (T.r n) (T.s n)) x := by
  have h : ContDiff ℝ ω (step39 (T.r n) (T.s n)) := by
    unfold step39
    exact mix39_family contDiff_const (twist39_family contDiff_const contDiff_id)
  exact h.differentiable (by simp) x

theorem tangent_succ (n : ℕ) (x : Pair25) :
    T.tangent (n+1) x = (fderiv ℝ (step39 (T.r n) (T.s n)) (T.front n x)).comp
      (T.tangent n x) := by
  rw [tangent,front,fderiv_comp _ (T.single n _) ((T.regular n).differentiable (by simp) x)]
  rfl

theorem symp (n : ℕ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • T.tangent n x u) (T.tangent n x v) =
      pairing21 ((-Complex.I) • u) v := by
  induction n with
  | zero => simp only [tangent,front,fderiv_id,ContinuousLinearMap.id_apply]
  | succ n h =>
    rw [tangent_succ,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      symplectic39,h]

theorem state_jump (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.front n x) (T.front (n+1) x) ≤ 20 * (Real.sqrt R)^3 * T.c n := by
  have hy : ‖T.front n x‖ ≤ Real.sqrt R :=
    (Real.le_sqrt (norm_nonneg _) ((total37_nn _).trans hx)).mpr
      ((norm37_sq _).trans ((T.preserved n x).trans_le hx))
  rw [dist_comm,dist_eq_norm,front,Function.comp_apply]
  apply (step39_near _ _ _).trans
  have := T.cn n
  calc
    _ ≤ (4 * T.c n + 16 * T.c n) * (Real.sqrt R)^3 := by
      gcongr
      · exact T.hr n
      · exact T.hs n
    _ = _ := by ring

theorem field_jump (hx : total37 x ≤ R) (n : ℕ) :
    ‖fderiv ℝ (step39 (T.r n) (T.s n)) (T.front n x) - ContinuousLinearMap.id ℝ Pair25‖ ≤
      T.rate R * T.c n := by
  have hy : ‖T.front n x‖^2 ≤ R := (norm37_sq _).trans ((T.preserved n x).trans_le hx)
  have hz := (total37_nn _).trans hx
  have := T.cn n
  have hc : |T.r n| ≤ T.size :=
    (T.hr n).trans (T.summable.le_tsum n (fun i _ => T.cn i))
  apply (step39_derivative_bound _ _ _).trans
  calc
    _ ≤ 12 * T.c n * R + 48 * T.c n * R * (1 + 12 * T.size * R) := by
      have := T.size_nn
      gcongr
      · exact T.hr n
      · exact T.hs n
    _ = _ := by unfold rate; ring

theorem tangent_bound (hx : total37 x ≤ R) (n : ℕ) :
    ‖T.tangent n x‖ ≤ T.growth R := by
  have h0 := T.rate_nn ((total37_nn _).trans hx)
  have aux (m : ℕ) : ‖T.tangent m x‖ ≤
      Real.exp (T.rate R * ∑ i ∈ Finset.range m, T.c i) := by
    induction m with
    | zero =>
      simp only [tangent,front,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,
        fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      rw [tangent_succ,Finset.sum_range_succ,mul_add,add_comm,Real.exp_add]
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      refine mul_le_mul ?_ ih (norm_nonneg _) (Real.exp_pos _).le
      apply (norm_le_norm_sub_add _ (ContinuousLinearMap.id ℝ Pair25)).trans
      exact (add_le_add (T.field_jump hx m) ContinuousLinearMap.norm_id_le).trans
        (Real.add_one_le_exp _)
  exact (aux n).trans (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
    (T.summable.sum_le_tsum _ fun i _ => T.cn i) h0)

theorem tangent_jump (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.tangent n x) (T.tangent (n+1) x) ≤ T.rate R * T.growth R * T.c n := by
  have := T.rate_nn ((total37_nn _).trans hx)
  have := T.cn n
  rw [dist_comm,dist_eq_norm,tangent_succ]
  have he (A B : Pair25 →L[ℝ] Pair25) :
      A.comp B - B = (A - ContinuousLinearMap.id ℝ Pair25).comp B := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.id_comp]
  rw [he]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [mul_right_comm (T.rate R)]
  exact mul_le_mul (T.field_jump hx n) (T.tangent_bound hx n) (norm_nonneg _)
    (mul_nonneg (T.rate_nn ((total37_nn _).trans hx)) (T.cn n))

end Sequence39
end KAMDrift.MatrixNF
