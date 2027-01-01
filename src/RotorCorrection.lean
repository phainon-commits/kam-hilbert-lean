import RotorRules

/-! Algebra and size of the nonlinear rotor correction. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

/-- The two corrected directions are obtained from the weighted cohomological
equations by the product rule. -/
theorem rotor_correction {r : ℝ} {w e : Point d} {B C E U v a : Fn d}
    (hB : RF r B) (hC : RF r C) (hv : RF r v) (ha : RF r a)
    (hb : Bnd r (B - 1) (1 / 16))
    (hLB : Set.EqOn (dir w B) C (strip d r))
    (hLC : Set.EqOn (dir w C) (B * U - dir e E) (strip d r))
    (hLv : Set.EqOn (B * dir w v) a (strip d r))
    (hLa : Set.EqOn (dir w (B * a)) (B * E) (strip d r)) :
    Set.EqOn (dir w (B * v)) (C * v + a) (strip d r) ∧
      Set.EqOn (dir w (C * v + a)) (U * (B * v) - dir e E * v + E) (strip d r) := by
  constructor
  · intro z hz
    have hvz : B z * dir w v z = a z := hLv hz
    change dir w (B * v) z = C z * v z + a z
    rw [dir_mul w (hB.diff hz) (hv.diff hz), hLB hz, hvz]
    ring
  · intro z hz
    have hn : B z ≠ 0 := by
      intro hzero
      have h := hb z hz
      change ‖B z - (1 : ℂ)‖ ≤ 1 / 16 at h
      rw [hzero, zero_sub, norm_neg, norm_one] at h
      norm_num at h
    have hvz : B z * dir w v z = a z := hLv hz
    have hCz : dir w C z = B z * U z - dir e E z := hLC hz
    have haz : B z * dir w a z + a z * C z = B z * E z := by
      have h := hLa hz
      rw [dir_mul w (hB.diff hz) (ha.diff hz), hLB hz] at h
      exact h
    change dir w (C * v + a) z = U z * (B z * v z) - dir e E z * v z + E z
    rw [dir_add w ((hC.mul hv).diff hz) (ha.diff hz),
      dir_mul w (hC.diff hz) (hv.diff hz), hCz]
    apply mul_left_cancel₀ hn
    calc
      _ = C z * (B z * dir w v z) + B z * (v z * (B z * U z - dir e E z)) +
          B z * dir w a z := by ring
      _ = B z * (v z * (B z * U z - dir e E z)) + (B z * dir w a z + a z * C z) := by
        rw [hvz]
        ring
      _ = _ := by rw [haz]; ring

/-- Both corrections stay within the common one-step displacement budget. -/
theorem rotor_move_bnd {r W η : ℝ} {B C v a : Fn d}
    (hW : 1 ≤ W) (hη : 0 ≤ η)
    (hb : Bnd r (B - 1) (1 / 16)) (hc : Bnd r C 1)
    (hv : Bnd r v (72 * W^2 * η)) (ha : Bnd r a (36 * W * η)) :
    Bnd r (B * v) (200 * W^2 * η) ∧
      Bnd r (C * v + a) (200 * W^2 * η) := by
  have bB : Bnd r B 2 := by
    intro z hz
    have h := hb z hz
    change ‖B z - (1 : ℂ)‖ ≤ 1 / 16 at h
    calc
      ‖B z‖ = ‖(B z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖B z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith only [h]
  have hsq : 0 ≤ W^2 * η := mul_nonneg (sq_nonneg W) hη
  have hw2 : W ≤ W^2 := by
    have h := mul_nonneg (zero_le_one.trans hW) (sub_nonneg.mpr hW)
    nlinarith only [h]
  have hwη := mul_le_mul_of_nonneg_right hw2 hη
  constructor
  · exact (bB.mul hv).mono (by nlinarith only [hsq])
  · exact ((hc.mul hv).add ha).mono (by nlinarith only [hwη, hsq])

end KAMRotor
