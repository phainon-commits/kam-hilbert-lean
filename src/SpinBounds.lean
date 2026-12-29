import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar step after the analytic operator and Taylor estimates. -/
noncomputable section

open scoped BigOperators

namespace KAMSpin

/-- Combine the linear residual bound and the Taylor remainder in (11). -/
theorem quadratic_total {a L e linear taylor : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hL : 1 ≤ L)
    (hlinear : linear ≤ 972*L^2*e^2/a) (htaylor : taylor ≤ (324*L^2*e)^2/2) :
    linear+taylor ≤ 65536*L^4*e^2/a := by
  have hL₂ : 1 ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have hpos : 0 ≤ L^2*e^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdom : L^2*e^2 ≤ L^4*e^2 := by
    calc
      _ = 1*(L^2*e^2) := by ring
      _ ≤ L^2*(L^2*e^2) := mul_le_mul_of_nonneg_right hL₂ hpos
      _ = _ := by ring
  have hdom' : 972*L^2*e^2 ≤ 972*L^4*e^2 := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdom (by norm_num : (0:ℝ) ≤ 972)
  have hA : linear ≤ 972*L^4*e^2/a := hlinear.trans (div_le_div_of_nonneg_right hdom' ha.le)
  have hB : taylor ≤ 52488*L^4*e^2 := htaylor.trans_eq (by ring)
  have hB₀ : 0 ≤ 52488*L^4*e^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hL]) _)) (sq_nonneg _)
  have hB' : taylor ≤ 52488*L^4*e^2/a := hB.trans
    ((le_div_iff₀ ha).2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ hB₀))
  have hZ : 0 ≤ L^4*e^2/a :=
    div_nonneg (mul_nonneg (pow_nonneg (by linarith only [hL]) _) (sq_nonneg _)) ha.le
  calc
    _ ≤ 972*L^4*e^2/a + 52488*L^4*e^2/a := add_le_add hA hB'
    _ = 53460*(L^4*e^2/a) := by ring
    _ ≤ 65536*(L^4*e^2/a) := mul_le_mul_of_nonneg_right (by norm_num) hZ
    _ = _ := by ring

private theorem quadratic_one_step {J W e₀ eNow eNext : ℝ} {n : ℕ}
    (hJ : 0 ≤ J) (hW : 1 ≤ W) (he₀ : 0 ≤ e₀) (heNow : 0 ≤ eNow)
    (hinit : 2*J*W*e₀ ≤ 1) (hnow : eNow ≤ e₀/(2*W)^n)
    (hnext : eNext ≤ J*W^n*eNow^2) : eNext ≤ e₀/(2*W)^(n+1) := by
  have hw₀ : 0 < W := by linarith only [hW]
  have hbase : 0 < 2*W := mul_pos (by norm_num) hw₀
  have hweighted : (2*W)^n*eNow ≤ e₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hbase n)).1 hnow
  have hw : W^n ≤ (2*W)^n := pow_le_pow_left₀ hw₀.le (by linarith only [hW]) n
  have heW : W^n*eNow ≤ e₀ := (mul_le_mul_of_nonneg_right hw heNow).trans hweighted
  have hprod : ((2*W)^n*eNow)*(W^n*eNow) ≤ e₀*e₀ :=
    mul_le_mul hweighted heW (mul_nonneg (pow_nonneg hw₀.le n) heNow) he₀
  have hfac : 0 ≤ 2*J*W := mul_nonneg (mul_nonneg (by norm_num) hJ) hw₀.le
  apply (le_div_iff₀ (pow_pos hbase (n+1))).2
  rw [mul_comm eNext]
  calc
    _ ≤ (2*W)^(n+1)*(J*W^n*eNow^2) :=
      mul_le_mul_of_nonneg_left hnext (pow_nonneg hbase.le (n+1))
    _ = (2*J*W)*(((2*W)^n*eNow)*(W^n*eNow)) := by rw [pow_succ]; ring
    _ ≤ (2*J*W)*(e₀*e₀) := mul_le_mul_of_nonneg_left hprod hfac
    _ = (2*J*W*e₀)*e₀ := by ring
    _ ≤ e₀ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hinit he₀

theorem quadratic_decay {J W : ℝ} {e : ℕ → ℝ} (hJ : 0 ≤ J) (hW : 1 ≤ W)
    (hn : ∀ n, 0 ≤ e n) (hinit : 2*J*W*e 0 ≤ 1)
    (hstep : ∀ n, e (n+1) ≤ J*W^n*(e n)^2) : ∀ n, e n ≤ e 0/(2*W)^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => exact quadratic_one_step hJ hW (hn 0) (hn n) hinit ih (hstep n)

theorem geometric_prefix {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1/2) (n : ℕ) :
    ∑ i ∈ Finset.range n, q^i ≤ 2 := by
  have htel : (1-q)*(∑ i ∈ Finset.range n, q^i) = 1-q^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
  have hn : 0 ≤ ∑ i ∈ Finset.range n, q^i := Finset.sum_nonneg fun i _ => pow_nonneg hq₀ i
  have hs : (1/2:ℝ)*(∑ i ∈ Finset.range n, q^i) ≤ (1-q)*(∑ i ∈ Finset.range n, q^i) :=
    mul_le_mul_of_nonneg_right (by linarith only [hq₁]) hn
  linarith only [htel,hs,pow_nonneg hq₀ n]

/-- Each correction is estimated from the defect before its own step. -/
theorem correction_prefix {W V K : ℝ} {e step : ℕ → ℝ}
    (hW : 1 ≤ W) (hV₀ : 0 ≤ V) (hVW : V ≤ W) (hK : 0 ≤ K) (he₀ : 0 ≤ e 0)
    (hcorrection : ∀ n, step n ≤ K*V^n*e n) (n : ℕ)
    (hdecay : ∀ i ∈ Finset.range n, e i ≤ e 0/(2*W)^i) :
    ∑ i ∈ Finset.range n, step i ≤ 2*K*e 0 := by
  have hb : 0 < 2*W := by linarith only [hW]
  have hq₀ : 0 ≤ V/(2*W) := div_nonneg hV₀ hb.le
  have hq₁ : V/(2*W) ≤ 1/2 := (div_le_iff₀ hb).2 (by linarith only [hVW])
  have hKi : 0 ≤ K*e 0 := mul_nonneg hK he₀
  calc
    _ ≤ ∑ i ∈ Finset.range n, (K*e 0)*(V/(2*W))^i := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        step i ≤ K*V^i*e i := hcorrection i
        _ ≤ K*V^i*(e 0/(2*W)^i) := mul_le_mul_of_nonneg_left
          (hdecay i hi) (mul_nonneg hK (pow_nonneg hV₀ i))
        _ = _ := by
          rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
          ring
    _ = (K*e 0)*(∑ i ∈ Finset.range n, (V/(2*W))^i) := by rw [Finset.mul_sum]
    _ ≤ (K*e 0)*2 := mul_le_mul_of_nonneg_left (geometric_prefix hq₀ hq₁ n) hKi
    _ = _ := by ring

/-- The next defect estimate can require a bound on the correction prefix
through the current step. That prefix only uses already estimated defects. -/
theorem quadratic_bootstrap {J W V K : ℝ} {e step : ℕ → ℝ}
    (hJ : 0 ≤ J) (hW : 1 ≤ W) (hV₀ : 0 ≤ V) (hVW : V ≤ W) (hK : 0 ≤ K)
    (hn : ∀ n, 0 ≤ e n) (hinit : 2*J*W*e 0 ≤ 1)
    (hcorrection : ∀ n, step n ≤ K*V^n*e n)
    (hstep : ∀ n, (∑ i ∈ Finset.range (n+1), step i) ≤ 2*K*e 0 →
      e (n+1) ≤ J*W^n*(e n)^2) :
    (∀ n, e n ≤ e 0/(2*W)^n) ∧ (∀ n, ∑ i ∈ Finset.range n, step i ≤ 2*K*e 0) := by
  have hbounded : ∀ n i : ℕ, i ≤ n → e i ≤ e 0/(2*W)^i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have heq : i = 0 := by omega
      subst i
      simp
    | succ n ih =>
      have hp := correction_prefix hW hV₀ hVW hK (hn 0) hcorrection (n+1)
        (fun i hi => ih i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      have hnext := quadratic_one_step hJ hW (hn 0) (hn n) hinit (ih n le_rfl) (hstep n hp)
      intro i hi
      by_cases hit : i = n+1
      · simpa only [hit] using hnext
      · exact ih i (by omega)
  have hdecay (n : ℕ) := hbounded n n le_rfl
  exact ⟨hdecay,fun n => correction_prefix hW hV₀ hVW hK (hn 0) hcorrection n
    (fun i _ => hdecay i)⟩

theorem correction_rate_le (b : ℕ) : (2:ℝ)^(2*b+1) ≤ 2^(4*b+1) :=
  pow_le_pow_right₀ (by norm_num) (by omega)

theorem correction_budget_lt {L a W e₀ : ℝ} (hL : 1 ≤ L) (ha : 0 < a)
    (hW : 1 ≤ W) (he : 0 ≤ e₀) (hinit : 2*(65536*L^4/a)*W*e₀ ≤ 1) :
    1296*L^2/a*e₀ < 1/16 := by
  let X := L^2/a*e₀
  have hX : 0 ≤ X := mul_nonneg (div_nonneg (sq_nonneg _) ha.le) he
  have hL₂ : 1 ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have hfac : 1 ≤ L^2*W := by
    simpa only [one_mul] using mul_le_mul hL₂ hW (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg L)
  have hscaled : 131072*(L^2*W)*X ≤ 1 := by
    convert hinit using 1
    dsimp only [X]
    ring
  have hle : 131072*X ≤ 131072*(L^2*W)*X := by
    calc
      _ = (131072*X)*1 := by ring
      _ ≤ (131072*X)*(L^2*W) := mul_le_mul_of_nonneg_left hfac (by linarith only [hX])
      _ = _ := by ring
  calc
    _ = 1296*X := by dsimp only [X]; ring
    _ < 1/16 := by linarith only [hscaled,hle]

end KAMSpin
