import ModeLogGrowth
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! One-coordinate truncations for the product weight of the exceptional frequency set. -/
noncomputable section
open scoped BigOperators

namespace KAMModeSums

def positiveSymbol : ℕ ↪ ℤ where
  toFun n := ((n+1:ℕ):ℤ)
  inj' := by
    intro a b h
    change ((a+1:ℕ):ℤ) = ((b+1:ℕ):ℤ) at h
    omega

def negativeSymbol : ℕ ↪ ℤ where
  toFun n := -((n+1:ℕ):ℤ)
  inj' := by
    intro a b h
    change -((a+1:ℕ):ℤ) = -((b+1:ℕ):ℤ) at h
    omega

def symbolBox (K : ℕ) : Finset ℤ :=
  insert 0 (((Finset.range K).map positiveSymbol) ∪ ((Finset.range K).map negativeSymbol))

private theorem posSymbol_pos (n : ℕ) : 0 < positiveSymbol n := by
  change (0:ℤ) < ((n+1:ℕ):ℤ)
  omega

private theorem negSymbol_neg (n : ℕ) : negativeSymbol n < 0 :=
  neg_lt_zero.mpr (posSymbol_pos n)

private theorem abs_cast_posSymbol (n : ℕ) : |(positiveSymbol n:ℝ)| = index n := by
  change |(((n+1:ℕ):ℤ):ℝ)| = index n
  simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one, index]
  exact abs_of_pos (index_pos n)

theorem mem_symbolBox_of_natAbs_le {K : ℕ} {a : ℤ} (ha : a.natAbs ≤ K) :
    a ∈ symbolBox K := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact Finset.mem_insert_self _ _
    | succ n =>
      change n+1 ≤ K at ha
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left _
      exact Finset.mem_map.mpr ⟨n,Finset.mem_range.mpr (by omega),rfl⟩
  | negSucc n =>
    change n+1 ≤ K at ha
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right _
    exact Finset.mem_map.mpr ⟨n,Finset.mem_range.mpr (by omega),rfl⟩

theorem sum_symbolBox_symmetric (K : ℕ) (f : ℤ → ℝ) (hf : ∀ a, f (-a) = f a) :
    (∑ a ∈ symbolBox K, f a) = f 0 + 2 * ∑ n ∈ Finset.range K, f (positiveSymbol n) := by
  have hP : (0:ℤ) ∉ (Finset.range K).map positiveSymbol := by
    intro h
    obtain ⟨n,_,hn⟩ := Finset.mem_map.mp h
    exact (posSymbol_pos n).ne' hn
  have hN : (0:ℤ) ∉ (Finset.range K).map negativeSymbol := by
    intro h
    obtain ⟨n,_,hn⟩ := Finset.mem_map.mp h
    exact (negSymbol_neg n).ne hn
  have hD : Disjoint ((Finset.range K).map positiveSymbol) ((Finset.range K).map negativeSymbol) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨n,_,hn⟩ := Finset.mem_map.mp ha
    obtain ⟨m,_,hm⟩ := Finset.mem_map.mp hb
    have hp := posSymbol_pos n
    have hm' := negSymbol_neg m
    rw [hn] at hp
    rw [hm] at hm'
    exact hp.not_ge hm'.le
  have h0 : (0:ℤ) ∉ (Finset.range K).map positiveSymbol ∪ (Finset.range K).map negativeSymbol := by
    simpa only [Finset.mem_union, not_or] using And.intro hP hN
  unfold symbolBox
  rw [Finset.sum_insert h0, Finset.sum_union hD, Finset.sum_map, Finset.sum_map]
  have he : (∑ n ∈ Finset.range K, f (negativeSymbol n)) =
      ∑ n ∈ Finset.range K, f (positiveSymbol n) := by
    exact Finset.sum_congr rfl fun n _ => hf (positiveSymbol n)
  rw [he]
  ring

def ordinaryWeight (j : ℕ) (a : ℤ) : ℝ := 1/factor j a

def markedWeight (j : ℕ) (a : ℤ) : ℝ := (index j)^8 * ordinaryWeight j a / |(a:ℝ)|

theorem ordinaryWeight_nonneg (j : ℕ) (a : ℤ) : 0 ≤ ordinaryWeight j a :=
  div_nonneg zero_le_one (factor_pos j a).le

theorem markedWeight_nonneg (j : ℕ) (a : ℤ) : 0 ≤ markedWeight j a :=
  div_nonneg (mul_nonneg (pow_nonneg (index_pos j).le _) (ordinaryWeight_nonneg j a))
    (abs_nonneg _)

@[simp] theorem ordinaryWeight_zero (j : ℕ) : ordinaryWeight j 0 = 1 := by
  simp [ordinaryWeight,factor]

@[simp] theorem markedWeight_zero (j : ℕ) : markedWeight j 0 = 0 := by
  simp [markedWeight]

theorem ordinaryWeight_neg (j : ℕ) (a : ℤ) : ordinaryWeight j (-a) = ordinaryWeight j a := by
  simp [ordinaryWeight,factor_neg]

theorem markedWeight_neg (j : ℕ) (a : ℤ) : markedWeight j (-a) = markedWeight j a := by
  simp [markedWeight,ordinaryWeight_neg]

theorem ordinaryWeight_posSymbol_bound (j n : ℕ) :
    ordinaryWeight j (positiveSymbol n) ≤ (1/(index j)^12) * (1/(index n)^2) := by
  have hj := index_pos j
  have hn := index_pos n
  unfold ordinaryWeight factor
  rw [abs_cast_posSymbol]
  calc
    _ ≤ 1/((index j)^12 * (index n)^2) := one_div_le_one_div_of_le
      (mul_pos (pow_pos hj _) (pow_pos hn _)) (le_add_of_nonneg_left zero_le_one)
    _ = _ := by rw [one_div_mul_one_div]

theorem markedWeight_posSymbol_bound (j n : ℕ) :
    markedWeight j (positiveSymbol n) ≤ (1/(index j)^4) * (1/(index n)^3) := by
  have hj := index_pos j
  have hn := index_pos n
  unfold markedWeight
  rw [abs_cast_posSymbol]
  calc
    _ ≤ (index j)^8 * ((1/(index j)^12) * (1/(index n)^2)) / index n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ordinaryWeight_posSymbol_bound j n) (pow_nonneg hj.le _)) hn.le
    _ = _ := by
      field_simp [hj.ne',hn.ne']
      all_goals ring

theorem ordinary_axis_bound (j K : ℕ) :
    (∑ a ∈ symbolBox K, ordinaryWeight j a) ≤ 1+4/(index j)^12 := by
  have h : (∑ n ∈ Finset.range K, 1/(index n)^2) ≤ 2 := by
    simpa only [div_pow,one_pow] using index_square_sum_le (Finset.range K)
  have hscale : 0 ≤ 1/(index j)^12 := div_nonneg zero_le_one (pow_nonneg (index_pos j).le _)
  rw [sum_symbolBox_symmetric K _ (ordinaryWeight_neg j),ordinaryWeight_zero]
  calc
    _ ≤ 1+2 * ∑ n ∈ Finset.range K, (1/(index j)^12) * (1/(index n)^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun n _ => ordinaryWeight_posSymbol_bound j n) (by norm_num))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hm := mul_le_mul_of_nonneg_left h hscale
      rw [show 4/(index j)^12 = 4*(1/(index j)^12) by ring]
      linarith only [hm]

theorem marked_axis_bound (j K : ℕ) :
    (∑ a ∈ symbolBox K, markedWeight j a) ≤ 3/(index j)^4 := by
  have h : (∑ n ∈ Finset.range K, 1/(index n)^3) ≤ 3/2 :=
    (finite_power_bound 2 (by decide) (Finset.range K)).trans_eq (by norm_num)
  have hscale : 0 ≤ 1/(index j)^4 := div_nonneg zero_le_one (pow_nonneg (index_pos j).le _)
  rw [sum_symbolBox_symmetric K _ (markedWeight_neg j),markedWeight_zero,zero_add]
  calc
    _ ≤ 2 * ∑ n ∈ Finset.range K, (1/(index j)^4) * (1/(index n)^3) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun n _ => markedWeight_posSymbol_bound j n) (by norm_num)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hm := mul_le_mul_of_nonneg_left h hscale
      rw [show 3/(index j)^4 = 3*(1/(index j)^4) by ring]
      linarith only [hm]

end KAMModeSums
