import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit double-exponential majorization of the quadratic defect
recurrence, including the forward-in-time check on the current correction. -/
noncomputable section
open Filter Topology
open scoped BigOperators

namespace KAMCountable

def lossSize (n : ℕ) : ℝ := ((n:ℝ)+1)^2
def dyadic (n : ℕ) : ℝ := 2^n
def lossWeight (n : ℕ) : ℝ := lossSize n+2*((n:ℝ)+1)+3
def reserve (n : ℕ) : ℝ := 4*dyadic n+lossWeight n
def defectEnvelope (C : ℝ) (n : ℕ) : ℝ := Real.exp (-C*reserve n)
def correctionEnvelope (C : ℝ) (n : ℕ) : ℝ := Real.exp (-C*dyadic n)

theorem lossWeight_succ (n : ℕ) : lossWeight (n+1) = 2*lossWeight n-lossSize n := by
  unfold lossWeight lossSize
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem reserve_zero : reserve 0 = 10 := by norm_num [reserve,lossWeight,lossSize,dyadic]

theorem reserve_succ (n : ℕ) : reserve (n+1) = 2*reserve n-lossSize n := by
  simp only [reserve,lossWeight_succ,dyadic,pow_succ]
  ring

theorem lossWeight_nonneg (n : ℕ) : 0 ≤ lossWeight n := by
  unfold lossWeight lossSize
  positivity

theorem dyadic_ge_index (n : ℕ) : (n:ℝ)+1 ≤ dyadic n := by
  induction n with
  | zero => norm_num [dyadic]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have h₁ : 1 ≤ dyadic n := le_trans (by linarith only [hn]) ih
    calc
      ((n+1:ℕ):ℝ)+1 = ((n:ℝ)+1)+1 := by simp only [Nat.cast_add,Nat.cast_one]
      _ ≤ dyadic n+dyadic n := add_le_add ih h₁
      _ = dyadic (n+1) := by unfold dyadic; rw [pow_succ]; ring

theorem lossSize_le (n : ℕ) : lossSize n ≤ 3*dyadic n := by
  induction n with
  | zero => norm_num [lossSize,dyadic]
  | succ n ih =>
    by_cases h : n ≤ 1
    · have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · norm_num [lossSize,dyadic]
      · norm_num [lossSize,dyadic]
    · have hn : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hs : lossSize (n+1) ≤ 2*lossSize n := by
        unfold lossSize
        simp only [Nat.cast_add,Nat.cast_one]
        nlinarith only [hn,sq_nonneg ((n:ℝ)-2)]
      calc
        _ ≤ 2*lossSize n := hs
        _ ≤ 2*(3*dyadic n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by unfold dyadic; rw [pow_succ]; ring

theorem defectEnvelope_zero (C : ℝ) : defectEnvelope C 0 = Real.exp (-10*C) := by
  unfold defectEnvelope
  rw [reserve_zero]
  congr 1
  ring

theorem defectEnvelope_step (C : ℝ) (n : ℕ) :
    Real.exp (C*lossSize n)*(defectEnvelope C n)^2 = defectEnvelope C (n+1) := by
  unfold defectEnvelope
  rw [← Real.exp_nat_mul (-C*reserve n) 2,← Real.exp_add,reserve_succ]
  congr 1
  norm_num
  all_goals ring

theorem defectEnvelope_le (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    defectEnvelope C n ≤ Real.exp (-4*C*dyadic n) := by
  unfold defectEnvelope reserve
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hC (lossWeight_nonneg n)]

theorem correction_bound (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    Real.exp (C*lossSize n)*defectEnvelope C n ≤ correctionEnvelope C n := by
  unfold defectEnvelope correctionEnvelope reserve
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL := mul_le_mul_of_nonneg_left (lossSize_le n) hC
  have hW := mul_nonneg hC (lossWeight_nonneg n)
  nlinarith only [hL,hW]

theorem correctionEnvelope_geometric (C : ℝ) (hC : 32 ≤ C) (n : ℕ) :
    correctionEnvelope C n ≤ (1/33:ℝ)^(n+1) := by
  have hE : (33:ℝ) ≤ Real.exp C := by linarith only [hC,Real.add_one_le_exp C]
  have hq : Real.exp (-C) ≤ (1/33:ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 33) hE
  have hs : -C*dyadic n ≤ ((n+1:ℕ):ℝ)*(-C) := by
    have hi : C*((n:ℝ)+1) ≤ C*dyadic n :=
      mul_le_mul_of_nonneg_left (dyadic_ge_index n) (by linarith only [hC])
    simp only [Nat.cast_add,Nat.cast_one]
    nlinarith only [hi]
  calc
    _ ≤ Real.exp (((n+1:ℕ):ℝ)*(-C)) := Real.exp_le_exp.mpr hs
    _ = Real.exp (-C)^(n+1) := Real.exp_nat_mul (-C) (n+1)
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hq _

private theorem geometric_budget : HasSum (fun n : ℕ => (1/33:ℝ)^(n+1)) (1/32:ℝ) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/33:ℝ)) (by norm_num) (by norm_num)).mul_left (1/33)
  have hsum : (1/33:ℝ)*(1-1/33)⁻¹ = 1/32 := by norm_num
  rw [hsum] at h
  simpa only [pow_succ'] using h

def partialTotal (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

/-- The finite exponent in (11) agrees exactly with the polynomial reserve.
The lower bound on that exponent needs no infinite-series identity. -/
theorem reserve_finite_series (n : ℕ) :
    reserve n = dyadic n * (10 - partialTotal (fun j => lossSize j/dyadic (j+1)) n) := by
  induction n with
  | zero => simp [reserve_zero,dyadic,partialTotal]
  | succ n ih =>
    let f := fun j => lossSize j/dyadic (j+1)
    have hd : 0 < dyadic (n+1) := pow_pos (by norm_num) _
    have hc : dyadic (n+1)*f n = lossSize n := by
      unfold f
      rw [mul_comm,div_mul_cancel₀ _ hd.ne']
    have hs : dyadic (n+1) = 2*dyadic n := by
      unfold dyadic
      rw [pow_succ,mul_comm]
    change reserve (n+1) = dyadic (n+1)*(10-partialTotal f (n+1))
    calc
      _ = 2*(dyadic n*(10-partialTotal f n))-lossSize n := by
        rw [reserve_succ,ih]
      _ = dyadic (n+1)*(10-partialTotal f n)-lossSize n := by rw [hs]; ring
      _ = dyadic (n+1)*(10-partialTotal f n)-dyadic (n+1)*f n := by rw [hc]
      _ = dyadic (n+1)*(10-(partialTotal f n+f n)) := by ring
      _ = _ := by simp only [partialTotal,Finset.sum_range_succ]

theorem correction_prefix_cap (C : ℝ) (hC : 32 ≤ C) (f : ℕ → ℝ) (n : ℕ)
    (hf : ∀ i < n, f i ≤ correctionEnvelope C i) : partialTotal f n ≤ 1/32 := by
  unfold partialTotal
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1/33:ℝ)^(i+1) :=
      Finset.sum_le_sum (fun i hi => (hf i (Finset.mem_range.mp hi)).trans
        (correctionEnvelope_geometric C hC i))
    _ ≤ ∑' i : ℕ, (1/33:ℝ)^(i+1) :=
      geometric_budget.summable.sum_le_tsum _ (fun i _ => pow_nonneg (by norm_num) _)
    _ = _ := geometric_budget.tsum_eq

/-- The numerical interface to the analytic estimates. The current correction
uses the current graph bound. The new defect estimate requires control of
the entire segment, represented by graphBound plus the current correction. -/
structure Steps (C : ℝ) where
  defect : ℕ → ℝ
  correction : ℕ → ℝ
  graphBound : ℕ → ℝ
  defect_nonneg : ∀ n, 0 ≤ defect n
  correction_nonneg : ∀ n, 0 ≤ correction n
  initial_defect : defect 0 ≤ Real.exp (-10*C)
  initial_graph : graphBound 0 ≤ 0
  graph_step : ∀ n, graphBound (n+1) ≤ graphBound n+correction n
  correction_step : ∀ n, graphBound n ≤ 1/16 →
    correction n ≤ Real.exp (C*lossSize n)*defect n
  defect_step : ∀ n, graphBound n+correction n ≤ 1/16 →
    defect (n+1) ≤ Real.exp (C*lossSize n)*(defect n)^2

namespace Steps
variable {C : ℝ} (S : Steps C)

theorem graph_le_prefix (n : ℕ) : S.graphBound n ≤ partialTotal S.correction n := by
  induction n with
  | zero => simpa only [partialTotal,Finset.range_zero,Finset.sum_empty] using S.initial_graph
  | succ n ih =>
    exact (S.graph_step n).trans ((add_le_add ih le_rfl).trans_eq
      (by simp only [partialTotal,Finset.sum_range_succ]))

theorem simultaneous_bootstrap (hC : 32 ≤ C) :
    (∀ n, S.defect n ≤ defectEnvelope C n) ∧
      ∀ n, S.correction n ≤ correctionEnvelope C n := by
  have hC₀ : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 32).trans hC
  have hall : ∀ n, (∀ i ≤ n, S.defect i ≤ defectEnvelope C i) ∧
      (∀ i < n, S.correction i ≤ correctionEnvelope C i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_,?_⟩
      · intro i hi
        have he : i = 0 := by omega
        subst i
        rw [defectEnvelope_zero]
        exact S.initial_defect
      · intro i hi
        omega
    | succ n ih =>
      have hp := correction_prefix_cap C hC S.correction n ih.2
      have hg := ((S.graph_le_prefix n).trans hp).trans (by norm_num : (1/32:ℝ) ≤ 1/16)
      have hd := ih.1 n le_rfl
      have hdC : S.correction n ≤ correctionEnvelope C n :=
        (S.correction_step n hg).trans
          ((mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans (correction_bound C hC₀ n))
      have hCompleted (i : ℕ) (hi : i < n+1) : S.correction i ≤ correctionEnvelope C i := by
        by_cases he : i = n
        · simpa only [he] using hdC
        · exact ih.2 i (by omega)
      have hp' := correction_prefix_cap C hC S.correction (n+1) hCompleted
      have hseg : S.graphBound n+S.correction n ≤ 1/16 := by
        calc
          _ ≤ partialTotal S.correction n+S.correction n := add_le_add (S.graph_le_prefix n) le_rfl
          _ = partialTotal S.correction (n+1) := by simp only [partialTotal,Finset.sum_range_succ]
          _ ≤ 1/32 := hp'
          _ ≤ 1/16 := by norm_num
      have hnext : S.defect (n+1) ≤ defectEnvelope C (n+1) :=
        (S.defect_step n hseg).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.defect_nonneg n) hd 2)
            (Real.exp_pos _).le).trans_eq (defectEnvelope_step C n))
      refine ⟨?_,hCompleted⟩
      intro i hi
      by_cases he : i = n+1
      · simpa only [he] using hnext
      · exact ih.1 i (by omega)
  exact ⟨fun n => (hall n).1 n le_rfl,fun n => (hall (n+1)).2 n (Nat.lt_succ_self n)⟩

theorem defect_decay (hC : 32 ≤ C) (n : ℕ) : S.defect n ≤ Real.exp (-4*C*dyadic n) :=
  ((S.simultaneous_bootstrap hC).1 n).trans (defectEnvelope_le C (by linarith only [hC]) n)

theorem correction_summable (hC : 32 ≤ C) :
    Summable S.correction ∧ (∑' n, S.correction n) ≤ 1/32 := by
  have hdom (n : ℕ) := ((S.simultaneous_bootstrap hC).2 n).trans (correctionEnvelope_geometric C hC n)
  have hs := Summable.of_nonneg_of_le S.correction_nonneg hdom geometric_budget.summable
  exact ⟨hs,(hs.tsum_le_tsum hdom geometric_budget.summable).trans_eq geometric_budget.tsum_eq⟩

theorem correction_tail (hC : 32 ≤ C) (n : ℕ) :
    (∑' j : ℕ, S.correction (j+n)) ≤ (1/32:ℝ)*(1/33)^n := by
  have ht := geometric_budget.mul_left ((1/33:ℝ)^n)
  have hs : Summable (fun j : ℕ => S.correction (j+n)) :=
    (summable_nat_add_iff n).mpr (S.correction_summable hC).1
  have hd (j : ℕ) : S.correction (j+n) ≤ (1/33:ℝ)^n*(1/33)^(j+1) := by
    have he := ((S.simultaneous_bootstrap hC).2 (j+n)).trans (correctionEnvelope_geometric C hC (j+n))
    rwa [show j+n+1 = n+(j+1) by omega,pow_add] at he
  exact (hs.tsum_le_tsum hd ht.summable).trans_eq
    (ht.tsum_eq.trans (mul_comm _ _))

theorem defect_summable (hC : 32 ≤ C) : Summable S.defect := by
  have hd (n : ℕ) : S.defect n ≤ (1/33:ℝ)^(n+1) := by
    apply (S.defect_decay hC n).trans
    apply le_trans _ (correctionEnvelope_geometric C hC n)
    unfold correctionEnvelope
    apply Real.exp_le_exp.mpr
    have hh : 0 ≤ C*dyadic n := mul_nonneg (by linarith only [hC])
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)
    nlinarith only [hh]
  exact Summable.of_nonneg_of_le S.defect_nonneg hd geometric_budget.summable

theorem graph_segment_bound (hC : 32 ≤ C) (n : ℕ) :
    S.graphBound n+S.correction n < 1/16 := by
  calc
    _ ≤ partialTotal S.correction n+S.correction n := add_le_add (S.graph_le_prefix n) le_rfl
    _ = partialTotal S.correction (n+1) := by simp only [partialTotal,Finset.sum_range_succ]
    _ ≤ 1/32 := correction_prefix_cap C hC S.correction (n+1)
      (fun i _ => (S.simultaneous_bootstrap hC).2 i)
    _ < 1/16 := by norm_num

end Steps
end KAMCountable
