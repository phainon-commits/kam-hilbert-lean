import Quadratic40

/-! Linear growth of the inverses for the two-frequency certificate. The
unshifted nonvanishing reuses the v40 free-frequency result. -/
noncomputable section
namespace KAMPosterior
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite KAMDrift.MatrixNF

private theorem silver_pair_ne {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    (a:ℝ)+(b:ℝ)*Real.sqrt 2 ≠ 0 := by
  let k : Mode 2 := ![a,b]
  have hk : k ≠ 0 := by
    intro he
    rcases h with ha | hb
    · exact ha (by simpa [k] using congrFun he (0:Fin 2))
    · exact hb (by simpa [k] using congrFun he (1:Fin 2))
  simpa [silver40_mode,k] using silver40_free.mode_ne37 (by norm_num) hk

private theorem conjugate_product (a b : ℤ) :
    ((a:ℝ)+(b:ℝ)*Real.sqrt 2)*((a:ℝ)-(b:ℝ)*Real.sqrt 2) = (a:ℝ)^2-2*(b:ℝ)^2 := by
  rw [← sq_sub_sq,mul_pow,Real.sq_sqrt (by norm_num)]
  ring

private theorem conjugate_norm_lower {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ |(a:ℝ)+(b:ℝ)*Real.sqrt 2| * |(a:ℝ)-(b:ℝ)*Real.sqrt 2| := by
  have hn : a^2-2*b^2 ≠ 0 := by
    intro he
    have hmul : ((a:ℝ)+(b:ℝ)*Real.sqrt 2)*((a:ℝ)-(b:ℝ)*Real.sqrt 2) = 0 :=
      (conjugate_product a b).trans (by exact_mod_cast he)
    rcases mul_eq_zero.mp hmul with hp | hp
    · exact silver_pair_ne h hp
    · have hh : a ≠ 0 ∨ -b ≠ 0 := h.imp id (fun hb => neg_ne_zero.mpr hb)
      exact silver_pair_ne hh (by simpa only [Int.cast_neg,neg_mul,sub_eq_add_neg] using hp)
  have hi : (1:ℤ) ≤ |a^2-2*b^2| := by
    have ha := abs_pos.mpr hn
    omega
  have hr : (1:ℝ) ≤ |(a:ℝ)^2-2*(b:ℝ)^2| := by exact_mod_cast hi
  rwa [← conjugate_product a b,abs_mul] at hr

private theorem one_le_sqrt_two : (1:ℝ) ≤ Real.sqrt 2 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem silver_inverse_bound {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 / |(a:ℝ)+(b:ℝ)*Real.sqrt 2| ≤ Real.sqrt 2 * (|(a:ℝ)| + |(b:ℝ)|) := by
  have hq : |(a:ℝ)-(b:ℝ)*Real.sqrt 2| ≤ Real.sqrt 2 * (|(a:ℝ)| + |(b:ℝ)|) := by
    have hA : |(a:ℝ)| ≤ Real.sqrt 2 * |(a:ℝ)| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right one_le_sqrt_two (abs_nonneg (a:ℝ))
    calc
      _ ≤ |(a:ℝ)| + |(b:ℝ)*Real.sqrt 2| := abs_sub _ _
      _ = |(a:ℝ)| + |(b:ℝ)| * Real.sqrt 2 := by
        rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt 2 * |(a:ℝ)| + |(b:ℝ)| * Real.sqrt 2 := add_le_add hA le_rfl
      _ = _ := by ring
  apply (div_le_iff₀ (abs_pos.mpr (silver_pair_ne h))).2
  exact (conjugate_norm_lower h).trans ((mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_eq
    (mul_comm _ _))

/-- Both shifted divisors have the same linear bound, including the zero mode. -/
theorem silver_shifted_inverse_bound (a b j : ℤ) (hj : j = 1 ∨ j = -1) :
    1 / |(a:ℝ)+(b:ℝ)*Real.sqrt 2+(j:ℝ)/2| ≤
      2+4*Real.sqrt 2 * (|(a:ℝ)| + |(b:ℝ)|) := by
  have hz : (2*a+j : ℤ) ≠ 0 := by
    rcases hj with rfl | rfl
    · omega
    · omega
  have hJ : |(j:ℝ)| = 1 := by
    rcases hj with rfl | rfl
    · norm_num
    · norm_num
  have hN := conjugate_norm_lower (a := 2*a+j) (b := 2*b) (Or.inl hz)
  have hp := silver_pair_ne (a := 2*a+j) (b := 2*b) (Or.inl hz)
  push_cast at hN hp
  have hscale : (2*(a:ℝ)+(j:ℝ))+2*(b:ℝ)*Real.sqrt 2 =
      2*((a:ℝ)+(b:ℝ)*Real.sqrt 2+(j:ℝ)/2) := by ring
  rw [hscale,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hN
  rw [hscale] at hp
  have hd : (a:ℝ)+(b:ℝ)*Real.sqrt 2+(j:ℝ)/2 ≠ 0 := by
    intro he
    exact hp (by rw [he,mul_zero])
  have hJA : |2*(a:ℝ)+(j:ℝ)| ≤ 2 * |(a:ℝ)| + 1 := by
    calc
      _ ≤ |2*(a:ℝ)| + |(j:ℝ)| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),hJ]
  have hA : |(a:ℝ)| ≤ Real.sqrt 2 * |(a:ℝ)| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one_le_sqrt_two (abs_nonneg (a:ℝ))
  have hQ : |(2*(a:ℝ)+(j:ℝ)) - 2*(b:ℝ)*Real.sqrt 2| ≤
      1+2*Real.sqrt 2 * (|(a:ℝ)| + |(b:ℝ)|) := by
    calc
      _ ≤ |2*(a:ℝ)+(j:ℝ)| + |2*(b:ℝ)*Real.sqrt 2| := abs_sub _ _
      _ = |2*(a:ℝ)+(j:ℝ)| + 2 * |(b:ℝ)| * Real.sqrt 2 := by
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
          abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ (2 * |(a:ℝ)| + 1) + 2 * |(b:ℝ)| * Real.sqrt 2 := add_le_add hJA le_rfl
      _ ≤ (2 * (Real.sqrt 2 * |(a:ℝ)|) + 1) + 2 * |(b:ℝ)| * Real.sqrt 2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) le_rfl) le_rfl
      _ = _ := by ring
  exact (div_le_iff₀ (abs_pos.mpr hd)).2
    (hN.trans ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq (by ring)))

end KAMPosterior
