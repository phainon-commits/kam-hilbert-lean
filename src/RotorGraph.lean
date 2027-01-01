import RotorData

/-! Lipschitz control and global inversion of the real angle map. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor
open scoped NNReal

namespace KAMRotor

variable {d : ℕ}

private theorem rotor_lift_norm (x : Frequency d) : ‖lift x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro i
    simpa only [lift, Complex.norm_real] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (lift x))).2
    intro i
    simpa only [lift, Complex.norm_real] using norm_le_pi_norm (lift x) i

private theorem rotor_lift_sub (x y : Frequency d) : lift x - lift y = lift (x - y) := by
  funext i
  simp only [lift, Pi.sub_apply, Complex.ofReal_sub]

/-- The strip derivative bound controls the real trace in the supremum metric. -/
theorem traceR_dist {f : Fn d} (hf : RF (1 / 2) f) (hd : DBnd (1 / 2) f (1 / 64))
    (x y : Frequency d) : dist (traceR f x) (traceR f y) ≤ (1 / 64) * dist x y := by
  have hm (z : Frequency d) : lift z ∈ strip d (1 / 2) := by
    simpa only [add_zero] using lift_add_mem (zero_mem d (by norm_num : (0 : ℝ) < 1 / 2)) z
  have hmv : ‖f (lift x) - f (lift y)‖ ≤ (1 / 64) * ‖lift x - lift y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun _ hz => hf.diff hz) hd (strip_convex d (1 / 2)) (hm y) (hm x)
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖traceR f x - traceR f y‖ = |(f (lift x) - f (lift y)).re| := by
      simp only [traceR, Real.norm_eq_abs, Complex.sub_re]
    _ ≤ ‖f (lift x) - f (lift y)‖ := Complex.abs_re_le_norm _
    _ ≤ (1 / 64) * ‖lift x - lift y‖ := hmv
    _ = (1 / 64) * ‖x - y‖ := by rw [rotor_lift_sub, rotor_lift_norm]

/-- The perturbed angle map on the real cover has a global Lipschitz inverse. -/
theorem angle_homeo {ν : Frequency d} {u : Fn d} (hν : ‖lift ν‖ ≤ 1)
    (hu : RF (1 / 2) u) (hd : DBnd (1 / 2) u (1 / 64)) :
    ∃ H : Frequency d ≃ₜ Frequency d, (∀ x, H x = angle ν u x) ∧
      (∀ x y, dist (H.symm x) (H.symm y) ≤ 2 * dist x y) := by
  let κ : ℝ≥0 := ⟨1 / 64, by norm_num⟩
  let displacement : Frequency d → Frequency d := fun x => traceR u x • ν
  have hν' : ‖ν‖ ≤ 1 := by simpa only [rotor_lift_norm] using hν
  have hk : ContractingWith κ displacement := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1 / 64 : ℝ) < 1
      norm_num
    · intro x y
      change dist (displacement x) (displacement y) ≤ (1 / 64 : ℝ) * dist x y
      calc
        _ ≤ dist (traceR u x) (traceR u y) := by
          simp only [displacement, dist_eq_norm, ← sub_smul, norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) hν'
        _ ≤ _ := traceR_dist hu hd x y
  let A : Frequency d ≃ Frequency d :=
    Equiv.ofBijective (KAMGeneral.Cover.shift displacement) (KAMGeneral.Cover.shift_bijective hk)
  have hAinv (x y : Frequency d) : dist (A.symm x) (A.symm y) ≤ 2 * dist x y := by
    have h := KAMGeneral.Cover.shift_inverse_estimate hk (A.symm x) (A.symm y)
    change dist (A.symm x) (A.symm y) ≤
      dist (A (A.symm x)) (A (A.symm y)) / (1 - (1 / 64 : ℝ)) at h
    rw [A.apply_symm_apply, A.apply_symm_apply] at h
    calc
      _ ≤ dist x y / (1 - (1 / 64 : ℝ)) := h
      _ = dist x y * (1 - (1 / 64 : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ dist x y * 2 := mul_le_mul_of_nonneg_left (by norm_num) dist_nonneg
      _ = 2 * dist x y := mul_comm _ _
  have hAlip : LipschitzWith 2 A.symm :=
    LipschitzWith.of_dist_le_mul (fun x y => by simpa using hAinv x y)
  let H : Frequency d ≃ₜ Frequency d :=
    { toEquiv := A
      continuous_toFun := (KAMGeneral.Cover.shift_lipschitz hk).continuous
      continuous_invFun := hAlip.continuous }
  exact ⟨H, fun _ => rfl, hAinv⟩

end KAMRotor
