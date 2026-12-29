import ModeAxisBox
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Union

/-! A uniform weighted count on finite mode boxes and on the whole finitely supported lattice. -/
noncomputable section
open scoped BigOperators

namespace KAMModeSums

def rowWeight (i j : ℕ) (a : ℤ) : ℝ :=
  if j = i then markedWeight j a else ordinaryWeight j a

theorem rowWeight_nonneg (i j : ℕ) (a : ℤ) : 0 ≤ rowWeight i j a := by
  unfold rowWeight
  split
  · exact markedWeight_nonneg _ _
  · exact ordinaryWeight_nonneg _ _

def modeBox (N K : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset (fun _ : Fin N => symbolBox K)

def boxWeight {N : ℕ} (k : Fin N → ℤ) : ℝ :=
  ∑ i : Fin N, ∏ j : Fin N, rowWeight i j (k j)

theorem boxWeight_nonneg {N : ℕ} (k : Fin N → ℤ) : 0 ≤ boxWeight k :=
  Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => rowWeight_nonneg i j (k j)

private theorem fin_reciprocal_bound (N q : ℕ) (hq : 0 < q) :
    (∑ j : Fin N, 1/(index j)^ (q+1)) ≤ 1+1/(q:ℝ) := by
  calc
    _ = ∑ j ∈ Finset.range N, 1/(index j)^(q+1) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => 1/(index j)^(q+1)) N
    _ ≤ _ := finite_power_bound q hq (Finset.range N)

private theorem ordinary_box_product {N K : ℕ} (s : Finset (Fin N)) :
    (∏ j ∈ s, ∑ a ∈ symbolBox K, ordinaryWeight j a) ≤ Real.exp (48/11) := by
  have hnon (j : Fin N) : 0 ≤ 4/(index j)^12 :=
    div_nonneg (by norm_num) (pow_nonneg (index_pos j).le _)
  have hsum : (∑ j ∈ s, 4/(index j)^12) ≤ 48/11 := by
    calc
      _ ≤ ∑ j : Fin N, 4/(index j)^12 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnon j)
      _ = 4 * ∑ j : Fin N, 1/(index j)^12 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        have h := fin_reciprocal_bound N 11 (by decide)
        norm_num at h ⊢
        linarith only [h]
  calc
    _ ≤ ∏ j ∈ s, (1+4/(index j)^12) := Finset.prod_le_prod
      (fun j _ => Finset.sum_nonneg fun a _ => ordinaryWeight_nonneg j a)
      (fun j _ => ordinary_axis_bound j K)
    _ ≤ Real.exp (∑ j ∈ s, 4/(index j)^12) := Real.prod_one_add_le_exp_sum s hnon
    _ ≤ _ := Real.exp_le_exp.mpr hsum

private theorem marked_box_product {N K : ℕ} (i : Fin N) :
    (∏ j : Fin N, ∑ a ∈ symbolBox K, rowWeight i j a) ≤
      (3/(index i)^4) * Real.exp (48/11) := by
  let f (j : Fin N) := ∑ a ∈ symbolBox K, rowWeight i j a
  have hrem :
      (∏ j ∈ (Finset.univ : Finset (Fin N)).erase i, f j) =
        ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i, ∑ a ∈ symbolBox K, ordinaryWeight j a := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : (j:ℕ) ≠ (i:ℕ) := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [f,rowWeight,hne]
  calc
    _ = f i * ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i, f j :=
      (Finset.mul_prod_erase _ f (Finset.mem_univ i)).symm
    _ ≤ _ := by
      rw [hrem]
      apply mul_le_mul
      · calc
          f i = ∑ a ∈ symbolBox K, markedWeight i a := by simp [f,rowWeight]
          _ ≤ _ := marked_axis_bound i K
      · exact ordinary_box_product _
      · exact Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun a _ => ordinaryWeight_nonneg j a
      · exact div_nonneg (by norm_num) (pow_nonneg (index_pos i).le _)

theorem modeBox_weight_bound (N K : ℕ) :
    (∑ k ∈ modeBox N K, boxWeight k) ≤ 4 * Real.exp (48/11) := by
  have hsum : (∑ i : Fin N, 3/(index i)^4) ≤ 4 := by
    calc
      _ = 3 * ∑ i : Fin N, 1/(index i)^4 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 3 * (1+1/(3:ℝ)) :=
        mul_le_mul_of_nonneg_left (fin_reciprocal_bound N 3 (by decide)) (by norm_num)
      _ = 4 := by norm_num
  unfold boxWeight
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin N, ∏ j : Fin N, ∑ a ∈ symbolBox K, rowWeight i j a :=
      Finset.sum_congr rfl fun i _ => Finset.sum_prod_piFinset (symbolBox K)
        (fun (j : Fin N) a => rowWeight i j a)
    _ ≤ ∑ i : Fin N, (3/(index i)^4) * Real.exp (48/11) :=
      Finset.sum_le_sum fun i _ => marked_box_product i
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le

def restrictMode (N : ℕ) (k : ℕ →₀ ℤ) : Fin N → ℤ := fun i => k i

theorem finite_modes_in_box (S : Finset (ℕ →₀ ℤ)) :
    ∃ N K, (∀ k ∈ S, k.support ⊆ Finset.range N) ∧
      (∀ k ∈ S, restrictMode N k ∈ modeBox N K) ∧ Set.InjOn (restrictMode N) S := by
  obtain ⟨N,hN⟩ := (S.biUnion fun k => k.support).exists_nat_subset_range
  have hsupport (k) (hk : k ∈ S) : k.support ⊆ Finset.range N :=
    fun j hj => hN (Finset.mem_biUnion.mpr ⟨k,hk,hj⟩)
  let K := ∑ k ∈ S, ∑ j ∈ Finset.range N, (k j).natAbs
  refine ⟨N,K,hsupport,?_,?_⟩
  · intro k hk
    apply Fintype.mem_piFinset.mpr
    intro j
    apply mem_symbolBox_of_natAbs_le
    calc
      _ ≤ ∑ a ∈ Finset.range N, (k a).natAbs :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
      _ ≤ K := Finset.single_le_sum
        (f := fun x : ℕ →₀ ℤ => ∑ a ∈ Finset.range N, (x a).natAbs)
        (fun _ _ => Nat.zero_le _) hk
  · intro a ha b hb he
    apply Finsupp.ext
    intro j
    by_cases hj : j < N
    · exact congrFun he ⟨j,hj⟩
    · have hzero (k) (hk : k ∈ S) : k j = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro h
        exact hj (Finset.mem_range.mp (hsupport k hk h))
      rw [hzero a ha,hzero b hb]

def finiteModeWeight (s : Finset ℕ) (k : ℕ → ℤ) : ℝ :=
  ∑ i ∈ s, ∏ j ∈ s, rowWeight i j (k j)

def latticeWeight (k : ℕ →₀ ℤ) : ℝ := finiteModeWeight k.support k

theorem latticeWeight_nonneg (k : ℕ →₀ ℤ) : 0 ≤ latticeWeight k :=
  Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => rowWeight_nonneg i j (k j)

theorem finiteModeWeight_eq_latticeWeight {s : Finset ℕ} {k : ℕ →₀ ℤ} (hs : k.support ⊆ s) :
    finiteModeWeight s k = latticeWeight k := by
  have hzero (i) (hi : i ∈ s) (hmissing : i ∉ k.support) :
      (∏ j ∈ s, rowWeight i j (k j)) = 0 := by
    have hki := Finsupp.notMem_support_iff.mp hmissing
    rw [← Finset.mul_prod_erase s _ hi]
    simp [rowWeight,hki]
  simp only [finiteModeWeight,latticeWeight]
  rw [← Finset.sum_subset hs hzero]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply Finset.prod_subset hs
  intro j _ hj
  have hne : j ≠ i := fun he => hj (he.symm ▸ hi)
  simp [rowWeight,hne,Finsupp.notMem_support_iff.mp hj]

theorem boxWeight_restrict_eq {N : ℕ} {k : ℕ →₀ ℤ} (hs : k.support ⊆ Finset.range N) :
    boxWeight (restrictMode N k) = latticeWeight k := by
  have h (i : Fin N) : (∏ j : Fin N, rowWeight i j (k j)) =
      ∏ j ∈ Finset.range N, rowWeight i j (k j) :=
    Fin.prod_univ_eq_prod_range (fun j : ℕ => rowWeight i j (k j)) N
  calc
    _ = ∑ i ∈ Finset.range N, ∏ j ∈ Finset.range N, rowWeight i j (k j) := by
      simp only [boxWeight,restrictMode,h]
      exact Fin.sum_univ_eq_sum_range
        (fun i : ℕ => ∏ j ∈ Finset.range N, rowWeight i j (k j)) N
    _ = _ := finiteModeWeight_eq_latticeWeight hs

theorem lattice_finset_weight_bound (S : Finset (ℕ →₀ ℤ)) :
    (∑ k ∈ S, latticeWeight k) ≤ 4 * Real.exp (48/11) := by
  classical
  obtain ⟨N,K,hs,hbox,hinj⟩ := finite_modes_in_box S
  have hsub : S.image (restrictMode N) ⊆ modeBox N K := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact hbox k hk
  calc
    _ = ∑ k ∈ S, boxWeight (restrictMode N k) :=
      Finset.sum_congr rfl fun k hk => (boxWeight_restrict_eq (hs k hk)).symm
    _ = ∑ x ∈ S.image (restrictMode N), boxWeight x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ modeBox N K, boxWeight x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => boxWeight_nonneg x)
    _ ≤ _ := modeBox_weight_bound N K

theorem lattice_weight_summable : Summable latticeWeight ∧
    (∑' k, latticeWeight k) ≤ 4 * Real.exp (48/11) :=
  ⟨summable_of_sum_le latticeWeight_nonneg lattice_finset_weight_bound,
    Real.tsum_le_of_sum_le latticeWeight_nonneg lattice_finset_weight_bound⟩

end KAMModeSums
