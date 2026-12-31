import Seed41
import ModeAxisBox
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Quantitative exclusion of resonant scalar frequency labels. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMModeSums MeasureTheory Set
open scoped BigOperators ENNReal

private def labelAxisWeight (a : ℤ) : ℝ := 1 / (1 + |(a : ℝ)|)^3

private theorem labelAxisWeight_nonneg (a : ℤ) : 0 ≤ labelAxisWeight a := by
  unfold labelAxisWeight
  positivity

private theorem labelAxisWeight_pos_le (n : ℕ) :
    labelAxisWeight (positiveSymbol n) ≤ 1 / (index n)^3 := by
  have ha : (positiveSymbol n : ℝ) = index n := by
    change (((n+1 : ℕ) : ℤ) : ℝ) = index n
    simp [index]
  rw [labelAxisWeight, ha, abs_of_pos (index_pos n)]
  apply one_div_le_one_div_of_le (pow_pos (index_pos n) 3)
  exact pow_le_pow_left₀ (index_pos n).le (by linarith) 3

private theorem labelAxisWeight_sum (s : Finset ℤ) : (∑ a ∈ s, labelAxisWeight a) ≤ 4 := by
  let K := ∑ a ∈ s, a.natAbs
  have hs : s ⊆ symbolBox K := by
    intro a ha
    apply mem_symbolBox_of_natAbs_le
    exact Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) ha
  have hsymm (a : ℤ) : labelAxisWeight (-a) = labelAxisWeight a := by
    simp [labelAxisWeight]
  have hpartial : (∑ n ∈ Finset.range K, 1 / (index n)^3) ≤ (3/2 : ℝ) :=
    (finite_power_bound 2 (by decide) (Finset.range K)).trans_eq (by norm_num)
  calc
    _ ≤ ∑ a ∈ symbolBox K, labelAxisWeight a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => labelAxisWeight_nonneg a)
    _ = 1 + 2 * ∑ n ∈ Finset.range K, labelAxisWeight (positiveSymbol n) := by
      rw [sum_symbolBox_symmetric K _ hsymm]
      norm_num [labelAxisWeight]
    _ ≤ 1 + 2 * (3/2 : ℝ) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun n _ => labelAxisWeight_pos_le n).trans hpartial) (by norm_num))
    _ = 4 := by norm_num

private def labelModeWeight (k : Mode 2) : ℝ := ∏ j, labelAxisWeight (k j)

private theorem labelModeWeight_nonneg (k : Mode 2) : 0 ≤ labelModeWeight k :=
  Finset.prod_nonneg fun _ _ => labelAxisWeight_nonneg _

private theorem labelModeWeight_sum (s : Finset (Mode 2)) : (∑ k ∈ s, labelModeWeight k) ≤ 16 := by
  let t : Fin 2 → Finset ℤ := fun j => s.image (fun k => k j)
  have hsub : s ⊆ Fintype.piFinset (δ := fun _ : Fin 2 => ℤ) t :=
    fun k hk => Fintype.mem_piFinset.mpr (fun j => Finset.mem_image_of_mem _ hk)
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset (δ := fun _ : Fin 2 => ℤ) t, labelModeWeight k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => labelModeWeight_nonneg k)
    _ = ∏ j, ∑ a ∈ t j, labelAxisWeight a :=
      (Finset.prod_univ_sum (κ := fun _ : Fin 2 => ℤ) t (fun _ a => labelAxisWeight a)).symm
    _ ≤ ∏ _j : Fin 2, (4 : ℝ) := Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg fun a _ => labelAxisWeight_nonneg a)
      (fun j _ => labelAxisWeight_sum (t j))
    _ = 16 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num

private theorem labelModeWeight_tsum :
    Summable labelModeWeight ∧ (∑' k, labelModeWeight k) ≤ 16 :=
  ⟨summable_of_sum_le labelModeWeight_nonneg labelModeWeight_sum,
    Real.tsum_le_of_sum_le labelModeWeight_nonneg labelModeWeight_sum⟩

private theorem labelModeWeight_majorant (k : Mode 2) :
    1 / (length₁ k + 1)^6 ≤ labelModeWeight k := by
  have hp (j : Fin 2) : |(k j : ℝ)| ≤ length₁ k :=
    Finset.single_le_sum (f := fun i : Fin 2 => |(k i : ℝ)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hi (j : Fin 2) : 1 / (length₁ k + 1)^3 ≤ labelAxisWeight (k j) := by
    unfold labelAxisWeight
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hp j]) 3
  have hlen : 0 ≤ length₁ k := Finset.sum_nonneg fun i _ => abs_nonneg (k i : ℝ)
  unfold labelModeWeight
  rw [Fin.prod_univ_two]
  calc
    _ = (1 / (length₁ k + 1)^3) * (1 / (length₁ k + 1)^3) := by
      rw [one_div_mul_one_div, ← pow_add]
    _ ≤ _ := mul_le_mul (hi 0) (hi 1) (by positivity) (labelAxisWeight_nonneg _)

private def labelRadius (γ : ℝ) (k : Mode 2) : ℝ := 3 * γ * labelModeWeight k

private def labelWindows (γ : ℝ) (centre : Mode 2 → ℝ) : Set ℝ :=
  ⋃ k, Ioo (centre k - labelRadius γ k) (centre k + labelRadius γ k)

private theorem labelWindows_volume (γ : ℝ) (hg : 0 ≤ γ) (centre : Mode 2 → ℝ) :
    volume (labelWindows γ centre) ≤ ENNReal.ofReal (96 * γ) := by
  have hcoeff : 0 ≤ 6 * γ := by positivity
  have hnonneg (k) : 0 ≤ 6 * γ * labelModeWeight k :=
    mul_nonneg hcoeff (labelModeWeight_nonneg k)
  unfold labelWindows
  calc
    _ ≤ ∑' k, volume (Ioo (centre k - labelRadius γ k) (centre k + labelRadius γ k)) :=
      measure_iUnion_le _
    _ = ∑' k, ENNReal.ofReal (6 * γ * labelModeWeight k) := by
      apply tsum_congr
      intro k
      rw [Real.volume_Ioo]
      congr 1
      unfold labelRadius
      ring
    _ = ENNReal.ofReal (∑' k, 6 * γ * labelModeWeight k) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg (labelModeWeight_tsum.1.mul_left (6 * γ))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left labelModeWeight_tsum.2 hcoeff).trans_eq (by ring))

/-- The total excluded Lebesgue measure on the whole label line is linear in the cutoff. -/
theorem label_bad_volume (γ : ℝ) (hg : 0 ≤ γ) :
    volume {δ : ℝ | ¬ Safe38 silver40 δ γ} ≤ ENNReal.ofReal (300 * γ) := by
  let centre (k : Mode 2) := mode k silver40
  have hsub : {δ : ℝ | ¬ Safe38 silver40 δ γ} ⊆
      labelWindows γ (fun k => -centre k) ∪ labelWindows γ centre := by
    intro δ hbad
    change ¬ Safe38 silver40 δ γ at hbad
    unfold Safe38 at hbad
    push Not at hbad
    obtain ⟨j, hj, k, hk⟩ := hbad
    have hlen : 0 ≤ length₁ k := Finset.sum_nonneg fun i _ => abs_nonneg (k i : ℝ)
    have hwin : |divisor38 k silver40 δ j| < labelRadius γ k := by
      calc
        _ < 3 * γ / (length₁ k + 1)^6 := (lt_div_iff₀ (by positivity)).mpr hk
        _ = 3 * γ * (1 / (length₁ k + 1)^6) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (labelModeWeight_majorant k) (by positivity)
    rcases sq_eq_one_iff.mp hj with rfl | rfl
    · have he : δ - (-centre k) = divisor38 k silver40 δ 1 := by
        unfold centre divisor38
        ring
      have hab := abs_lt.mp (show |δ - (-centre k)| < labelRadius γ k from by
        rw [he]; exact hwin)
      apply Or.inl
      change δ ∈ ⋃ k, Ioo (-centre k - labelRadius γ k) (-centre k + labelRadius γ k)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
    · have he : δ - centre k = -divisor38 k silver40 δ (-1) := by
        unfold centre divisor38
        ring
      have hab := abs_lt.mp (show |δ - centre k| < labelRadius γ k from by
        rw [he, abs_neg]; exact hwin)
      apply Or.inr
      change δ ∈ ⋃ k, Ioo (centre k - labelRadius γ k) (centre k + labelRadius γ k)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  calc
    _ ≤ volume (labelWindows γ (fun k => -centre k) ∪ labelWindows γ centre) := measure_mono hsub
    _ ≤ volume (labelWindows γ (fun k => -centre k)) + volume (labelWindows γ centre) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (96 * γ) + ENNReal.ofReal (96 * γ) :=
      add_le_add (labelWindows_volume γ hg _) (labelWindows_volume γ hg _)
    _ = ENNReal.ofReal (96 * γ + 96 * γ) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [hg])

end KAMDrift.MatrixNF
