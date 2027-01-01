import RotorData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A periodic rotor potential involving two independent angles. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

def pendulumV (i j : Fin d) (ε : ℝ) : Fn d :=
  fun z => (ε : ℂ) * (Complex.cos (z i) * Complex.cos (z j))

def pendulumF (i j : Fin d) (ε : ℝ) : Fn d :=
  fun z => -(ε : ℂ) * (Complex.sin (z i) * Complex.cos (z j))

private def coord (i : Fin d) : Point d →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i

private theorem coord_period (z : Point d) (m : Mode d) (a : Fin d) :
    (z + lift (lat m)) a = z a + (m a : ℂ) * (2 * Real.pi) := by
  change z a + (((2 * Real.pi * (m a : ℝ)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, mul_comm (2 * (Real.pi : ℂ))]

private theorem rf_coord_cos {r : ℝ} (a : Fin d) :
    RF r (fun z : Point d => Complex.cos (z a)) := by
  refine ⟨⟨?_, (coord a).differentiable.ccos.differentiableOn⟩, ?_⟩
  · intro z m
    change Complex.cos ((z + lift (lat m)) a) = Complex.cos (z a)
    rw [coord_period, Complex.cos_add_int_mul_two_pi]
  · intro z hz
    change Complex.conj (Complex.cos (z a)) = Complex.cos (z a)
    rw [← Complex.cos_conj, show Complex.conj (z a) = z a from hz a]

private theorem rf_coord_sin {r : ℝ} (a : Fin d) :
    RF r (fun z : Point d => Complex.sin (z a)) := by
  refine ⟨⟨?_, (coord a).differentiable.csin.differentiableOn⟩, ?_⟩
  · intro z m
    change Complex.sin ((z + lift (lat m)) a) = Complex.sin (z a)
    rw [coord_period, Complex.sin_add_int_mul_two_pi]
  · intro z hz
    change Complex.conj (Complex.sin (z a)) = Complex.sin (z a)
    rw [← Complex.sin_conj, show Complex.conj (z a) = z a from hz a]

private theorem cos_norm_of_im {t : ℂ} {R : ℝ} (ht : |t.im| ≤ R) :
    ‖Complex.cos t‖ ≤ Real.exp R := by
  rw [Complex.cos, norm_div, Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((norm_add_le _ _).trans ?_)
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr ((neg_le_abs _).trans ht))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans ht))

private theorem sin_norm_of_im {t : ℂ} {R : ℝ} (ht : |t.im| ≤ R) :
    ‖Complex.sin t‖ ≤ Real.exp R := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((norm_sub_le _ _).trans ?_)
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans ht))
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans ht))

private theorem dir_coord_cos (a : Fin d) (v z : Point d) :
    dir v (fun x : Point d => Complex.cos (x a)) z = -Complex.sin (z a) * v a := by
  have hD : HasFDerivAt (fun x : Point d => Complex.cos (x a))
      (-Complex.sin (z a) • coord a) z := (coord a).hasFDerivAt.ccos
  unfold dir
  rw [hD.fderiv, smul_apply, smul_eq_mul, coord,
    ContinuousLinearMap.proj_apply]

/-- The first coordinate direction differentiates the two-angle potential into
the force, and both have the same amplitude bound on the width-two strip. -/
theorem pendulum_data {i j : Fin d} (hij : i ≠ j) (ε : ℝ) :
    let ν : Frequency d := Pi.single i 1
    let M := |ε| * Real.exp 4
    ‖lift ν‖ ≤ 1 ∧ RF 2 (pendulumV i j ε) ∧ Bnd 2 (pendulumV i j ε) M ∧
      Set.EqOn (dir (lift ν) (pendulumV i j ε)) (pendulumF i j ε) (strip d 2) ∧
      Force (lift ν) (pendulumF i j ε) M := by
  let ν : Frequency d := Pi.single i 1
  let M := |ε| * Real.exp 4
  let A : Fn d := fun _ => (ε : ℂ)
  let N : Fn d := fun _ => -(ε : ℂ)
  let ci : Fn d := fun z => Complex.cos (z i)
  let cj : Fn d := fun z => Complex.cos (z j)
  let si : Fn d := fun z => Complex.sin (z i)
  have hLift : lift ν = (Pi.single i 1 : Point d) := by
    funext a
    by_cases ha : a = i
    · subst a
      simp only [lift, ν, Pi.single_eq_same, Complex.ofReal_one]
    · simp only [lift, ν, Pi.single_eq_of_ne ha, Complex.ofReal_zero]
  have hNorm : ‖lift ν‖ ≤ 1 := by
    simp only [hLift, Pi.norm_single, norm_one, le_refl]
  have hReal : star (ε : ℂ) = (ε : ℂ) := Complex.conj_ofReal ε
  have hAr : RF 2 A := RF.const hReal
  have hNr : RF 2 N := RF.const (a := -(ε : ℂ)) (by rw [star_neg, hReal])
  have hCir : RF 2 ci := rf_coord_cos i
  have hCjr : RF 2 cj := rf_coord_cos j
  have hSir : RF 2 si := rf_coord_sin i
  have hVr : RF 2 (pendulumV i j ε) := hAr.mul (hCir.mul hCjr)
  have hFr : RF 2 (pendulumF i j ε) := hNr.mul (hSir.mul hCjr)
  have hAb : Bnd 2 A |ε| := by
    intro z _
    change ‖(ε : ℂ)‖ ≤ |ε|
    simp only [Complex.norm_real, Real.norm_eq_abs, le_refl]
  have hNb : Bnd 2 N |ε| := by
    intro z _
    change ‖-(ε : ℂ)‖ ≤ |ε|
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, le_refl]
  have hCib : Bnd 2 ci (Real.exp 2) := fun _ hz => cos_norm_of_im (hz i).le
  have hCjb : Bnd 2 cj (Real.exp 2) := fun _ hz => cos_norm_of_im (hz j).le
  have hSib : Bnd 2 si (Real.exp 2) := fun _ hz => sin_norm_of_im (hz i).le
  have hExp : Real.exp 2 * Real.exp 2 = Real.exp 4 := by
    rw [← Real.exp_add, show (2 : ℝ) + 2 = 4 by norm_num]
  have hVb : Bnd 2 (pendulumV i j ε) M := by
    change Bnd 2 (pendulumV i j ε) (|ε| * Real.exp 4)
    rw [← hExp]
    exact hAb.mul (hCib.mul hCjb)
  have hFb : Bnd 2 (pendulumF i j ε) M := by
    change Bnd 2 (pendulumF i j ε) (|ε| * Real.exp 4)
    rw [← hExp]
    exact hNb.mul (hSib.mul hCjb)
  have hDir : Set.EqOn (dir (lift ν) (pendulumV i j ε)) (pendulumF i j ε)
      (strip d 2) := by
    intro z hz
    have hDA : dir (lift ν) A z = 0 := dir_const (lift ν) (ε : ℂ) z
    have hDi : dir (lift ν) ci z = -Complex.sin (z i) * lift ν i :=
      dir_coord_cos i (lift ν) z
    have hDj : dir (lift ν) cj z = -Complex.sin (z j) * lift ν j :=
      dir_coord_cos j (lift ν) z
    have hi : lift ν i = 1 := by rw [hLift, Pi.single_eq_same]
    have hj : lift ν j = 0 := by rw [hLift, Pi.single_eq_of_ne hij.symm]
    change dir (lift ν) (A * (ci * cj)) z = pendulumF i j ε z
    rw [dir_mul (lift ν) (hAr.diff hz) ((hCir.mul hCjr).diff hz),
      dir_mul (lift ν) (hCir.diff hz) (hCjr.diff hz), hDA, hDi, hDj, hi, hj]
    change (ε : ℂ) * (Complex.cos (z i) * (-Complex.sin (z j) * 0) +
      Complex.cos (z j) * (-Complex.sin (z i) * 1)) +
      (Complex.cos (z i) * Complex.cos (z j)) * 0 =
      -(ε : ℂ) * (Complex.sin (z i) * Complex.cos (z j))
    ring
  exact ⟨hNorm, hVr, hVb, hDir, ⟨hFr, hFb, ⟨pendulumV i j ε, M, hVr.reg, hVb, hDir⟩⟩⟩

/-- For nonzero amplitude, changing either angle alone changes the potential. -/
theorem pendulumV_two_angles {i j : Fin d} (hij : i ≠ j) {ε : ℝ} (hε : ε ≠ 0) :
    pendulumV i j ε (lift (Pi.single i Real.pi)) ≠ pendulumV i j ε (lift 0) ∧
      pendulumV i j ε (lift (Pi.single j Real.pi)) ≠ pendulumV i j ε (lift 0) := by
  have hneq : -(ε : ℂ) ≠ (ε : ℂ) := fun he =>
    Complex.ofReal_ne_zero.mpr hε (CharZero.neg_eq_self_iff.mp he)
  constructor
  · simpa only [pendulumV, lift, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm,
      Pi.zero_apply, Complex.ofReal_zero, Complex.cos_zero, Complex.cos_pi,
      mul_neg, mul_one] using hneq
  · simpa only [pendulumV, lift, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      Pi.zero_apply, Complex.ofReal_zero, Complex.cos_zero, Complex.cos_pi,
      mul_neg, mul_one] using hneq

end KAMRotor
