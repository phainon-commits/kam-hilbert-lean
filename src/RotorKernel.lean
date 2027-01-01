import RotorRules
import RotorMean

/-! The kernel of directional differentiation at a nonresonant frequency. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor UnitAddTorus MeasureTheory

namespace KAMRotor

variable {d : ℕ}

private theorem wave_mul_zero_mode (f : Fn d) (k : Mode d) :
    modes (f * plane (-k)) 0 = modes f k := by
  rw [zero_mode_eq_average, modes, as_integral]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  let θ := Function.surjInv (wrap_surjective d) x
  have hθ : wrap θ = x := Function.surjInv_eq (wrap_surjective d) x
  change f (lift θ + 0) * plane (-k) (lift θ + 0) =
    mFourier (-k) x * f (lift θ + 0)
  rw [add_zero, ← unit_wave, hθ, mul_comm]

/-- A bounded analytic periodic solution of the homogeneous equation agrees
with its mean on the entire open strip. Only nonzero divisors are needed. -/
theorem rotor_kernel {ω : Frequency d} {γ τ r M : ℝ} {f : Fn d}
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (_hτ : 0 < τ) (hr : 0 < r)
    (hf : Regular r f) (hb : Bnd r f M)
    (hL : Set.EqOn (dir (lift ω) f) 0 (strip d r)) :
    Set.EqOn f (fun _ => modes f 0) (strip d r) := by
  have hvanish (k : Mode d) (hk : k ≠ 0) : modes f k = 0 := by
    let P := plane (-k)
    let c := symbol (mode (-k) ω)
    have hDp (z : Point d) : HasFDerivAt P (P z • phase (-k)) z :=
      (phase (-k)).hasFDerivAt.cexp
    have hPr : Regular r P :=
      ⟨periodic_plane (-k), fun z _ => (hDp z).differentiableAt.differentiableWithinAt⟩
    have hWr : Regular r (f * P) := by
      refine ⟨?_, hf.hol.mul hPr.hol⟩
      intro z m
      simp only [Pi.mul_apply, hf.periodic z m, hPr.periodic z m]
    have hPb : Bnd r P (stripWeight r (-k)) := fun _ hz => plane_bound hz (-k)
    have hWb : Bnd r (f * P) (M * stripWeight r (-k)) := hb.mul hPb
    have hWave (z : Point d) : dir (lift ω) P z = P z * c := by
      change fderiv ℂ P z (lift ω) = P z * c
      rw [(hDp z).fderiv, smul_apply, smul_eq_mul, phase_lift]
    have hEq : Set.EqOn (dir (lift ω) (f * P)) (fun z => c * (f * P) z)
        (strip d r) := by
      intro z hz
      have hLz : dir (lift ω) f z = 0 := hL hz
      change dir (lift ω) (f * P) z = c * (f z * P z)
      rw [dir_mul (lift ω) (reg_diff hf hz) (hDp z).differentiableAt, hLz, hWave z,
        mul_zero, add_zero]
      ring
    have hMean := dir_mean_zero hWr hWb hr ω
    have hWeighted : modes (f * P) 0 = modes f k := wave_mul_zero_mode f k
    have hCoeff := mode_zero_congr hr hEq
    rw [hMean, mode_zero_const_mul, hWeighted] at hCoeff
    obtain ⟨ha, hgap⟩ := hω.separated hγ (-k) (neg_ne_zero.mpr hk)
    exact (mul_eq_zero.mp hCoeff.symm).resolve_left (symbol_ne_zero ha hgap)
  intro z hz
  change f z = modes f 0
  rw [← hf.inversion hr hb hz, synth, tsum_eq_single (0 : Mode d)]
  · simp only [plane, phase_apply, Pi.zero_apply, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, mul_zero, Complex.exp_zero, one_smul]
  · intro k hk
    rw [hvanish k hk, smul_zero]

end KAMRotor
