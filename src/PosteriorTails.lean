import PosteriorBudget
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Summability and explicit tails of the resulting iteration. -/
noncomputable section
open Filter Topology
open scoped BigOperators

namespace KAMPosterior

private theorem geometric_tail {f : ℕ → ℝ} {a r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hf₀ : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ a*r^n) :
    Summable f ∧ ∀ n, (∑' j : ℕ, f (j+n)) ≤ a*r^n/(1-r) := by
  have hs := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left a
  refine ⟨Summable.of_nonneg_of_le hf₀ hf hs.summable,fun n => ?_⟩
  have hmajor (j : ℕ) : f (j+n) ≤ (a*r^n)*r^j :=
    (hf (j+n)).trans_eq (by rw [pow_add]; ring)
  have ht := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left (a*r^n)
  have hshift := Summable.of_nonneg_of_le (fun j => hf₀ (j+n)) hmajor ht.summable
  exact (hshift.tsum_le_tsum hmajor ht.summable).trans_eq
    (by simpa only [div_eq_mul_inv] using ht.tsum_eq)

namespace Budget

/-- The bound in (12) on the total correction relative to the certificate. -/
def T (C : Budget) : ℝ := C.p/(C.a*(1-C.rate))

end Budget

namespace Steps
variable {C : Budget} {A : Type*} [NormedAddCommGroup A] {ζ : ℕ → A} (S : Steps C ζ)

theorem defect_tail (hC : C.Certified) :
    Summable S.defect ∧ ∀ n, (∑' j : ℕ, S.defect (j+n)) ≤ C.p*C.rate^n/(1-C.rate) :=
  geometric_tail (Budget.rate_nonneg hC) (Budget.rate_lt_one hC) S.defect_nonneg
    (fun n => (S.simultaneous hC n).2.2)

theorem generator_tail (hC : C.Certified) :
    Summable S.generator ∧ ∀ n, (∑' j : ℕ, S.generator (j+n)) ≤ C.H*(1/2:ℝ)^n := by
  obtain ⟨hs,ht⟩ := geometric_tail (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    S.generator_nonneg (S.generator_majorant hC)
  refine ⟨hs,fun n => (ht n).trans_eq ?_⟩
  unfold Budget.H
  ring

include S in
theorem norm_counterterm_tail (hC : C.Certified) :
    Summable (fun n => ‖ζ n‖) ∧
      ∀ n, (∑' j : ℕ, ‖ζ (j+n)‖) ≤ (C.p/C.a)*C.rate^n/(1-C.rate) :=
  geometric_tail (Budget.rate_nonneg hC) (Budget.rate_lt_one hC)
    (fun _ => norm_nonneg _) (S.counterterm_majorant hC)

include S in
theorem counterterm_summable [CompleteSpace A] (hC : C.Certified) : Summable ζ :=
  (S.norm_counterterm_tail hC).1.of_norm

include S in
theorem counterterm_tail [CompleteSpace A] (hC : C.Certified) (n : ℕ) :
    ‖∑' j : ℕ, ζ (j+n)‖ ≤ C.T*C.rate^n := by
  obtain ⟨hs,ht⟩ := S.norm_counterterm_tail hC
  have hshift : Summable (fun j : ℕ => ‖ζ (j+n)‖) := (summable_nat_add_iff n).2 hs
  calc
    _ ≤ ∑' j : ℕ, ‖ζ (j+n)‖ := norm_tsum_le_tsum_norm hshift
    _ ≤ (C.p/C.a)*C.rate^n/(1-C.rate) := ht n
    _ = _ := by
      unfold Budget.T
      rw [div_mul_eq_mul_div, div_div, div_mul_eq_mul_div]

def correction (star : A) (ζ : ℕ → A) : A := star + ∑' n : ℕ, ζ n

include S in
theorem correction_tail_identity [CompleteSpace A] (hC : C.Certified) (star : A) (n : ℕ) :
    correction star ζ - (star + ∑ j ∈ Finset.range n, ζ j) = ∑' j : ℕ, ζ (j+n) := by
  have hsum := (S.counterterm_summable hC).sum_add_tsum_nat_add n
  calc
    _ = (star + ∑ j ∈ Finset.range n, ζ j) + (∑' j : ℕ, ζ (j+n)) -
        (star + ∑ j ∈ Finset.range n, ζ j) := by
      unfold correction
      rw [← hsum, add_assoc]
    _ = _ := add_sub_cancel_left _ _

include S in
theorem correction_le [CompleteSpace A] (hC : C.Certified) (star : A) :
    ‖correction star ζ-star‖ ≤ C.T := by
  simpa only [Finset.range_zero,Finset.sum_empty,add_zero,pow_zero,mul_one] using
    (calc
      ‖correction star ζ - (star + ∑ j ∈ Finset.range 0, ζ j)‖ =
          ‖∑' j : ℕ, ζ (j+0)‖ := congrArg norm (S.correction_tail_identity hC star 0)
      _ ≤ C.T*C.rate^0 := S.counterterm_tail hC 0)

theorem generator_total_le (hC : C.Certified) : (∑' n : ℕ, S.generator n) ≤ C.H := by
  simpa only [Nat.add_zero,pow_zero,mul_one] using (S.generator_tail hC).2 0

/-- Degenerate input detects a spurious correction or generator at zero defect. -/
theorem zero_input (hC : C.Certified) (hp : C.p = 0) (n : ℕ) :
    S.defect n = 0 ∧ S.generator n = 0 ∧ ζ n = 0 := by
  have hd : S.defect n ≤ 0 := by simpa only [hp,zero_mul] using (S.simultaneous hC n).2.2
  have hg : S.generator n ≤ 0 := by simpa only [hp,mul_zero,zero_mul] using S.generator_majorant hC n
  have hζ : ‖ζ n‖ ≤ 0 := by simpa only [hp,zero_div,zero_mul] using S.counterterm_majorant hC n
  exact ⟨le_antisymm hd (S.defect_nonneg n),le_antisymm hg (S.generator_nonneg n),
    norm_eq_zero.mp (le_antisymm hζ (norm_nonneg _))⟩

end Steps
end KAMPosterior
