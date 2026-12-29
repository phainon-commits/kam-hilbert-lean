import ModeProductBox

/-! The marked-coordinate terms bound the diameter of actual one-coordinate resonance slices. -/
noncomputable section
open scoped BigOperators

namespace KAMModeSums

def modeFrequency (s : Finset ℕ) (k : ℕ → ℤ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ s, (k j:ℝ) * ((index j)^2+(1+ξ j)/(index j)^8)

theorem modeFrequency_update_sub (s : Finset ℕ) (k : ℕ → ℤ) (ξ : ℕ → ℝ)
    {i : ℕ} (hi : i ∈ s) (u v : ℝ) :
    modeFrequency s k (Function.update ξ i u) - modeFrequency s k (Function.update ξ i v) =
      ((k i:ℝ)/(index i)^8) * (u-v) := by
  unfold modeFrequency
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j ∈ s, if j = i then ((k i:ℝ)/(index i)^8) * (u-v) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, if_pos rfl]
        ring
      · simp [Function.update_of_ne h,h]
    _ = _ := by simp [hi]

theorem marked_term_eq_cutoff (s : Finset ℕ) (k : ℕ → ℤ) {i : ℕ} (hi : i ∈ s) :
    (∏ j ∈ s, rowWeight i j (k j)) =
      (index i)^8/(modeDivisor s k * |(k i:ℝ)|) := by
  have hord : (∏ j ∈ s, ordinaryWeight j (k j)) = 1/modeDivisor s k := by
    simp only [ordinaryWeight,modeDivisor,Finset.prod_div_distrib,Finset.prod_const_one]
  have hrow : (∏ j ∈ s.erase i, rowWeight i j (k j)) =
      ∏ j ∈ s.erase i, ordinaryWeight j (k j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [rowWeight,(Finset.mem_erase.mp hj).1]
  calc
    _ = rowWeight i i (k i) * ∏ j ∈ s.erase i, rowWeight i j (k j) :=
      (Finset.mul_prod_erase _ _ hi).symm
    _ = ((index i)^8 / |(k i:ℝ)|) * ∏ j ∈ s, ordinaryWeight j (k j) := by
      rw [hrow,← Finset.mul_prod_erase s (fun j => ordinaryWeight j (k j)) hi]
      simp only [rowWeight,if_pos rfl,markedWeight]
      ring
    _ = _ := by
      rw [hord]
      rw [← div_div]
      ring

theorem resonance_slice_width (s : Finset ℕ) (k : ℕ → ℤ) (ξ : ℕ → ℝ)
    {i : ℕ} (hi : i ∈ s) (hnz : k i ≠ 0) {γ u v : ℝ}
    (hu : |modeFrequency s k (Function.update ξ i u)| ≤ γ/modeDivisor s k)
    (hv : |modeFrequency s k (Function.update ξ i v)| ≤ γ/modeDivisor s k) :
    |u-v| ≤ 2 * γ * ((index i)^8/(modeDivisor s k * |(k i:ℝ)|)) := by
  let D := modeDivisor s k
  let J := (index i)^8
  let A := |(k i:ℝ)|
  have hJ : 0 < J := pow_pos (index_pos i) _
  have hA : 0 < A := abs_pos.mpr (by exact_mod_cast hnz)
  have hD : 0 < D := modeDivisor_pos s k
  have htriangle : |modeFrequency s k (Function.update ξ i u) -
      modeFrequency s k (Function.update ξ i v)| ≤ 2*γ/D := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    calc
      _ ≤ γ/D + γ/D := add_le_add hu hv
      _ = _ := by ring
  rw [modeFrequency_update_sub s k ξ hi u v, abs_mul, abs_div, abs_of_pos hJ] at htriangle
  change (A/J) * |u-v| ≤ 2*γ/D at htriangle
  have hclear : |u-v| * A ≤ (2*γ/D) * J := by
    apply (div_le_iff₀ hJ).mp
    convert htriangle using 1
    ring
  calc
    _ ≤ ((2*γ/D)*J)/A := (le_div_iff₀ hA).mpr hclear
    _ = _ := by
      change ((2*γ/D)*J)/A = 2*γ * (J/(D*A))
      field_simp [hA.ne',hD.ne']
      all_goals ring

theorem lattice_cutoff_sum {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑' k, 2*γ * latticeWeight k) ≤ (8 * Real.exp (48/11)) * γ := by
  rw [tsum_mul_left]
  calc
    _ ≤ (2*γ) * (4 * Real.exp (48/11)) :=
      mul_le_mul_of_nonneg_left lattice_weight_summable.2 (mul_nonneg (by norm_num) hγ)
    _ = _ := by ring

end KAMModeSums
