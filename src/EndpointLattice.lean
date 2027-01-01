import ModeProductBox

/-! The unmarked product budget on the finitely supported frequency lattice. -/
noncomputable section
open scoped BigOperators

namespace KAMEndpoint
open KAMModeSums

def latticeBudget (k : ℕ →₀ ℤ) : ℝ := 1 / modeDivisor k.support k

theorem latticeBudget_pos (k : ℕ →₀ ℤ) : 0 < latticeBudget k :=
  div_pos zero_lt_one (modeDivisor_pos k.support k)

theorem latticeBudget_le_one (k : ℕ →₀ ℤ) : latticeBudget k ≤ 1 := by
  simpa only [latticeBudget, div_one] using
    one_div_le_one_div_of_le zero_lt_one (modeDivisor_one_le k.support k)

private theorem ordinary_modeBox_bound (N K : ℕ) :
    (∑ k ∈ modeBox N K, ∏ j : Fin N, ordinaryWeight j (k j)) ≤ Real.exp (48/11) := by
  have hnon (j : Fin N) : 0 ≤ 4 / (index j)^12 :=
    div_nonneg (by norm_num) (pow_nonneg (index_pos j).le _)
  have hsum : (∑ j : Fin N, 4 / (index j)^12) ≤ 48/11 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 4 / (index j)^12) N]
    calc
      _ = 4 * ∑ j ∈ Finset.range N, 1 / (index j)^12 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        have h := finite_power_bound 11 (by decide) (Finset.range N)
        norm_num at h ⊢
        linarith only [h]
  calc
    _ = ∏ j : Fin N, ∑ a ∈ symbolBox K, ordinaryWeight j a :=
      Finset.sum_prod_piFinset (symbolBox K) (fun (j : Fin N) a => ordinaryWeight j a)
    _ ≤ ∏ j : Fin N, (1 + 4 / (index j)^12) := Finset.prod_le_prod
      (fun j _ => Finset.sum_nonneg fun a _ => ordinaryWeight_nonneg j a)
      (fun j _ => ordinary_axis_bound j K)
    _ ≤ Real.exp (∑ j : Fin N, 4 / (index j)^12) :=
      Real.prod_one_add_le_exp_sum Finset.univ hnon
    _ ≤ _ := Real.exp_le_exp.mpr hsum

private theorem latticeBudget_restrict {N : ℕ} {k : ℕ →₀ ℤ}
    (hs : k.support ⊆ Finset.range N) :
    latticeBudget k = ∏ j : Fin N, ordinaryWeight j (restrictMode N k j) := by
  change latticeBudget k = ∏ j : Fin N, ordinaryWeight j (k j)
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => ordinaryWeight j (k j)) N]
  have hp : (∏ j ∈ k.support, ordinaryWeight j (k j)) =
      ∏ j ∈ Finset.range N, ordinaryWeight j (k j) := by
    apply Finset.prod_subset hs
    intro j _ hj
    rw [Finsupp.notMem_support_iff.mp hj, ordinaryWeight_zero]
  rw [← hp]
  simp only [latticeBudget, ordinaryWeight, modeDivisor, Finset.prod_div_distrib,
    Finset.prod_const_one]

theorem latticeBudget_finset_bound (S : Finset (ℕ →₀ ℤ)) :
    (∑ k ∈ S, latticeBudget k) ≤ Real.exp (48/11) := by
  classical
  obtain ⟨N, K, hs, hbox, hinj⟩ := finite_modes_in_box S
  have hsub : S.image (restrictMode N) ⊆ modeBox N K := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hbox k hk
  calc
    _ = ∑ k ∈ S, ∏ j : Fin N, ordinaryWeight j (restrictMode N k j) :=
      Finset.sum_congr rfl fun k hk => latticeBudget_restrict (hs k hk)
    _ = ∑ x ∈ S.image (restrictMode N), ∏ j : Fin N, ordinaryWeight j (x j) :=
      by rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ modeBox N K, ∏ j : Fin N, ordinaryWeight j (x j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
        Finset.prod_nonneg fun j _ => ordinaryWeight_nonneg j (x j))
    _ ≤ _ := ordinary_modeBox_bound N K

theorem latticeBudget_sum : Summable latticeBudget ∧
    (∑' k, latticeBudget k) ≤ Real.exp (48/11) :=
  ⟨summable_of_sum_le (fun k => (latticeBudget_pos k).le) latticeBudget_finset_bound,
    Real.tsum_le_of_sum_le (fun k => (latticeBudget_pos k).le) latticeBudget_finset_bound⟩

end KAMEndpoint
