import Dense40

/-! An explicit two-frequency spectrum with gap 1/2. It obeys both inverse
bounds even though the augmented three-frequency vector is resonant. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

private theorem normNonzero40 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : a^2-2*b^2 ≠ 0 := by
  intro he
  have ha : a ≠ 0 := by
    intro hz
    have hb : b ≠ 0 := h.resolve_left (not_not.mpr hz)
    rw [hz] at he
    nlinarith [sq_pos_of_ne_zero hb]
  have hd : 2 ∣ a^2 := ⟨b^2,sub_eq_zero.mp he⟩
  have hh : 2 ∣ a := by
    by_contra hn
    have hu : a = 2*(a/2)+1 := by omega
    have hsq : a^2 = 2*(2*(a/2)^2+2*(a/2))+1 := by nth_rw 1 [hu]; ring
    omega
  obtain ⟨u,hu⟩ := hh
  have hn : u ≠ 0 := by omega
  apply normNonzero40 b u (Or.inr hn)
  rw [hu] at he
  linarith
termination_by a.natAbs + b.natAbs
decreasing_by omega

private theorem normLower40 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ |(a:ℝ) + (b:ℝ)*Real.sqrt 2| * (|(a:ℝ)| + 2*|(b:ℝ)|) := by
  have he : (1:ℤ) ≤ |a^2-2*b^2| := by
    have := abs_pos.mpr (normNonzero40 a b h)
    omega
  have hh : (1:ℝ) ≤ |(a:ℝ)^2-2*(b:ℝ)^2| := by exact_mod_cast he
  have hr : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hnorm : (a:ℝ)^2-2*(b:ℝ)^2 =
      ((a:ℝ) + (b:ℝ)*Real.sqrt 2) * ((a:ℝ) - (b:ℝ)*Real.sqrt 2) := by
    rw [← sq_sub_sq,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  rw [hnorm,abs_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _))
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm (2:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (abs_nonneg _))

def silver40 : Frequency 2 := ![1, Real.sqrt 2]

theorem silver40_mode (k : Mode 2) :
    mode k silver40 = (k 0:ℝ) + (k 1:ℝ)*Real.sqrt 2 := by
  simp [mode,silver40,Fin.sum_univ_two]

theorem silver40_free : Free18 silver40 (1/6) 6 := by
  intro k hk
  have h : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra! he
    apply hk
    funext i
    fin_cases i
    · exact he.1
    · exact he.2
  have hl : 1 ≤ length₁ k := by
    simp only [length₁,Fin.sum_univ_two]
    have hi : (1:ℤ) ≤ |k 0| + |k 1| := by
      rcases h with ha | ha
      · have := abs_pos.mpr ha; have := abs_nonneg (k 1); omega
      · have := abs_pos.mpr ha; have := abs_nonneg (k 0); omega
    exact_mod_cast hi
  have hw := normLower40 (k 0) (k 1) h
  rw [← silver40_mode] at hw
  have ht : |(k 0:ℝ)| + 2*|(k 1:ℝ)| ≤ 2*length₁ k := by
    simp only [length₁,Fin.sum_univ_two]
    linarith [abs_nonneg (k 0:ℝ)]
  have hu := hw.trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have hv := mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hl
    (by norm_num : (1:ℝ) ≤ 6)) (abs_nonneg (mode k silver40))
  linarith


theorem silver40_safe : Safe38 silver40 (1/2) (1/24) := by
  intro j hj k
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ (z:ℝ) = j := by
    rcases sq_eq_one_iff.mp hj with rfl | rfl
    · exact ⟨1,Or.inl rfl,by simp⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩
  have hz1 : |(z:ℝ)| = 1 := by rcases hz with rfl | rfl <;> simp
  have hw := normLower40 (2*k 0+z) (2*k 1) (Or.inl (by omega))
  push_cast at hw
  have he : 2*(k 0:ℝ)+(z:ℝ)+2*(k 1:ℝ)*Real.sqrt 2 =
      2 * divisor38 k silver40 (1/2) (z:ℝ) := by
    rw [divisor38,silver40_mode]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hw
  have hL : 1 ≤ length₁ k + 1 := by linarith [length31_nonneg k]
  have ht : |2*(k 0:ℝ)+(z:ℝ)| + 2*|2*(k 1:ℝ)| ≤ 4*(length₁ k+1)^6 := by
    have hu := abs_add_le (2*(k 0:ℝ)) (z:ℝ)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),hz1] at hu
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hL (by norm_num : (6:ℕ) ≠ 0)) (by norm_num : (0:ℝ) ≤ 4))
    simp only [length₁,Fin.sum_univ_two]
    linarith [abs_nonneg (k 0:ℝ)]
  have hh := hw.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  linarith

theorem silver40_augmented_resonance (γ : ℝ) (hg : 0 < γ) :
    ¬ Free18 (add38 silver40 (1/2)) γ 6 := by
  intro hf
  let S := tone37 (d:=2) ![1,0] 0
  have he := hf.mode_ne37 hg (S.side38_ne (j:=-2) (by norm_num) 0)
  apply he
  rw [S.side38_mode]
  norm_num [S,tone37,silver40_mode]

theorem silver40_no_stable {γ e : ℝ} (hg : 0 < γ) (he : 0 < e) :
    ¬Stable40 silver40 (1/2) γ e := by
  intro hs
  have hh := hs.dim_le_one hg he silver40_free (by norm_num)
  omega

end KAMDrift.MatrixNF
