import FoldCertified

/-! Kernel-checked brackets for both preimages and masses at the level (3/10). -/
noncomputable section
open Set

namespace KAMFoldReal
open Numerical

-- The same integer evaluation as Numerical.grid, now on a millionth grid.
private def fineGrid : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: as, n, m =>
    a * m^n * 1000000^(2*(as.length+1)) + fineGrid as (n+2) m

private theorem cast_fineGrid (C : List ℕ) (n m : ℕ) :
    (fineGrid C n m : ℝ) =
      series C n ((m : ℝ)/1000000) * (1000000 : ℝ)^(n+2*C.length) := by
  induction C generalizing n with
  | nil => simp [fineGrid, series]
  | cons a as ih =>
    rw [fineGrid, series, List.length_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ih, add_mul]
    have h : ((m : ℝ)/1000000)^n * 1000000^n = (m : ℝ)^n := by
      rw [← mul_pow]
      congr 1
      ring
    congr 1
    · rw [pow_add (1000000 : ℝ) n, ← h]
      ring
    · rw [show n+2+2*as.length = n+2*(as.length+1) by omega]

private theorem upper_fineGrid (m k : ℕ)
    (h : fineGrid numerators 3 m * 100000000 <
      k * (denom * 1000000^(3+2*numerators.length))) :
    series numerators 3 ((m : ℝ)/1000000)/denom < (k : ℝ)/100000000 := by
  have hc : (fineGrid numerators 3 m : ℝ) * 100000000 <
      (k : ℝ) * (denom * 1000000^(3+2*numerators.length)) := by
    exact_mod_cast h
  rw [cast_fineGrid] at hc
  apply (div_lt_div_iff₀ denom_pos (by norm_num : (0 : ℝ) < 100000000)).2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1000000 : ℝ)^(3+2*numerators.length) by positivity)
  rw [mul_right_comm _ (100000000 : ℝ), mul_assoc (k : ℝ)]
  exact hc

private theorem lower_fineGrid (m k : ℕ)
    (h : k * (denom * 1000000^(3+2*numerators.length)) <
      fineGrid numerators 3 m * 100000000) :
    (k : ℝ)/100000000 < series numerators 3 ((m : ℝ)/1000000)/denom := by
  have hc : (k : ℝ) * (denom * 1000000^(3+2*numerators.length)) <
      (fineGrid numerators 3 m : ℝ) * 100000000 := by
    exact_mod_cast h
  rw [cast_fineGrid] at hc
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100000000) denom_pos).2
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1000000 : ℝ)^(3+2*numerators.length) by positivity)
  rw [mul_right_comm _ (100000000 : ℝ), mul_assoc (k : ℝ)]
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem polynomial_at_endpoints :
    poly (348307/1000000) < 3/10 - 3/10^8 ∧
    3/10 + 3/10^8 < poly (348308/1000000) ∧
    3/10 + 3/10^8 < poly (388388/1000000) ∧
    poly (388390/1000000) < 3/10 - 3/10^8 := by
  have hl₁ := lower_fineGrid 348307 4830703 (by decide +kernel)
  have hl₂ := upper_fineGrid 348308 4830797 (by decide +kernel)
  have hr₁ := upper_fineGrid 388388 8838797 (by decide +kernel)
  have hr₂ := lower_fineGrid 388390 8839003 (by decide +kernel)
  unfold poly
  norm_num only [Nat.cast_ofNat] at hl₁ hl₂ hr₁ hr₂
  exact ⟨by linarith only [hl₁], by linarith only [hl₂],
    by linarith only [hr₁], by linarith only [hr₂]⟩

private theorem curve_at_endpoints {e : ℕ → ℝ} (he : TailBudget e) :
    curve e (348307/1000000) < 3/10 ∧
    3/10 < curve e (348308/1000000) ∧
    3/10 < curve e (388388/1000000) ∧
    curve e (388390/1000000) < 3/10 := by
  obtain ⟨_, _, _, _, hErr, _, _, _, _⟩ := he.derivatives
  obtain ⟨hl₁, hl₂, hr₁, hr₂⟩ := polynomial_at_endpoints
  have b (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (81/200)) := abs_le.mp (hErr u hu)
  have bl₁ := b (348307/1000000) (by constructor <;> norm_num)
  have bl₂ := b (348308/1000000) (by constructor <;> norm_num)
  have br₁ := b (388388/1000000) (by constructor <;> norm_num)
  have br₂ := b (388390/1000000) (by constructor <;> norm_num)
  unfold curve
  exact ⟨by linarith only [hl₁, bl₁.2], by linarith only [hl₂, bl₂.1],
    by linarith only [hr₁, br₁.1], by linarith only [hr₂, br₂.2]⟩

private theorem sqrt_two_bounds :
    (1414213 : ℝ)/1000000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1414214/1000000 := by
  have hsq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · by_contra! h
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h 2
    linarith only [hsq, hle]
  · by_contra! h
    have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1414214/1000000) h 2
    linarith only [hsq, hle]

private theorem mass_at_endpoints :
    (286150 : ℝ)/1000000 < branchMass (348308/1000000) ∧
    branchMass (348307/1000000) < 286152/1000000 ∧
    (269745 : ℝ)/1000000 < branchMass (388390/1000000) ∧
    branchMass (388388/1000000) < 269747/1000000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  unfold branchMass correction KAMRigidity.physicalMass
  exact ⟨(lt_div_iff₀ hs).2 (by linarith only [hhi]),
    (div_lt_iff₀ hs).2 (by linarith only [hlo]),
    (lt_div_iff₀ hs).2 (by linarith only [hhi]),
    (div_lt_iff₀ hs).2 (by linarith only [hlo])⟩

private theorem mem_bracket_of_values {f : ℝ → ℝ} {s : Set ℝ} {a b w : ℝ}
    (hm : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) (hw : w ∈ s)
    (haF : f a < f w) (hbF : f w < f b) : w ∈ Ioo a b :=
  ⟨lt_of_not_ge (fun h => haF.not_ge (hm hw ha h)),
    lt_of_not_ge (fun h => hbF.not_ge (hm hb hw h))⟩

/-- There are exactly two preimages at level (3/10) in the certified interval.
Both masses have strict rational brackets, and their separation exceeds (0.016403). -/
theorem TailBudget.quantitative_two_masses {e : ℕ → ℝ} (he : TailBudget e) :
    ∃ u v, u ∈ Ioo (348307/1000000) (348308/1000000) ∧
      v ∈ Ioo (388388/1000000) (388390/1000000) ∧
      curve e u = 3/10 ∧ curve e v = 3/10 ∧
      branchMass u ∈ Ioo (286150/1000000) (286152/1000000) ∧
      branchMass v ∈ Ioo (269745/1000000) (269747/1000000) ∧
      (16403 : ℝ)/1000000 < branchMass u - branchMass v ∧
      ∀ w ∈ Icc 0 radius, curve e w = 3/10 → w = u ∨ w = v := by
  obtain ⟨V, A, H, p, ⟨hp, _⟩, _⟩ := he.simple_fold
  obtain ⟨u, v, hu, hv, hxu, hxv, _, _, hcover⟩ := H.three_tenths_two_positive_masses hp
  obtain ⟨hl₁, hl₂, hr₁, hr₂⟩ := curve_at_endpoints he
  have hL (a : ℝ) (ha : a ∈ Icc 0 (9/25)) : a ∈ Icc 0 p :=
    ⟨ha.1, ha.2.trans hp.bracket.1.le⟩
  have hR (a : ℝ) (ha : a ∈ Icc (37/100) radius) : a ∈ Icc p radius :=
    ⟨hp.bracket.2.le.trans ha.1, ha.2⟩
  have huBox := mem_bracket_of_values hp.increasing.monotoneOn
    (hL (348307/1000000) (by constructor <;> norm_num))
    (hL (348308/1000000) (by constructor <;> norm_num))
    (hL u (Ioo_subset_Icc_self hu))
    (by rw [hxu]; exact hl₁) (by rw [hxu]; exact hl₂)
  have hAnti : MonotoneOn (fun w => -curve e w) (Icc p radius) := by
    intro a ha b hb hab
    exact neg_le_neg (hp.decreasing.antitoneOn ha hb hab)
  have hvBox := mem_bracket_of_values hAnti
    (hR (388388/1000000) (by constructor <;> norm_num [radius]))
    (hR (388390/1000000) (by constructor <;> norm_num [radius]))
    (Ioo_subset_Icc_self hv)
    (by rw [hxv]; exact neg_lt_neg hr₁) (by rw [hxv]; exact neg_lt_neg hr₂)
  have huR : u ∈ Icc 0 radius := ⟨hu.1.le, (hL u (Ioo_subset_Icc_self hu)).2.trans hp.interior.2.le⟩
  have hvR : v ∈ Icc 0 radius := ⟨(hp.interior.1.trans hv.1).le, hv.2.le⟩
  obtain ⟨hml₁, hml₂, hmr₁, hmr₂⟩ := mass_at_endpoints
  have mass_decreasing (a : ℝ) (ha : a ∈ Icc 0 radius) (w : ℝ)
      (hw : w ∈ Icc 0 radius) (haw : a < w) : branchMass w < branchMass a :=
    branchMass_strictAntiOn ha hw haw
  have hum : branchMass u ∈ Ioo (286150/1000000) (286152/1000000) :=
    ⟨hml₁.trans (mass_decreasing u huR _ (by constructor <;> norm_num [radius]) huBox.2),
      (mass_decreasing _ (by constructor <;> norm_num [radius]) u huR huBox.1).trans hml₂⟩
  have hvm : branchMass v ∈ Ioo (269745/1000000) (269747/1000000) :=
    ⟨hmr₁.trans (mass_decreasing v hvR _ (by constructor <;> norm_num [radius]) hvBox.2),
      (mass_decreasing _ (by constructor <;> norm_num [radius]) v hvR hvBox.1).trans hmr₂⟩
  have hgap : (16403 : ℝ)/1000000 < branchMass u - branchMass v := by
    linarith only [hum.1, hvm.2]
  exact ⟨u, v, huBox, hvBox, hxu, hxv, hum, hvm, hgap, hcover⟩

end KAMFoldReal
