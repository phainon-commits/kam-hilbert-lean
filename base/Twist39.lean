import Seed39

/-! The signed quartic generates two opposite nonlinear rotations.  Their
speeds depend separately on the masses, which remain constant for all times. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

def sign39 : Fin 2 → ℝ := ![4,-4]

theorem twist39_apply (r : ℝ) (x : Pair25) (j : Fin 2) :
    twist39 r x j = Complex.exp (symbol (r * (sign39 j * mass21 x j))) • x j := by
  fin_cases j <;> rfl

theorem field39_apply (x : Pair25) (j : Fin 2) :
    contrastField38 x j = symbol (sign39 j * mass21 x j) • x j := by
  fin_cases j <;> rfl

theorem twist39_mass (r : ℝ) (x : Pair25) : mass21 (twist39 r x) = mass21 x := by
  funext j
  rw [mass21,twist39_apply,spin19_norm]
  rfl

theorem twist39_total (r : ℝ) (x : Pair25) : total37 (twist39 r x) = total37 x := by
  simp only [total37,twist39_mass]

theorem twist39_energy (r : ℝ) (x : Pair25) :
    contrastEnergy38 (twist39 r x) = contrastEnergy38 x := by
  rw [contrastEnergy38_eq,contrastEnergy38_eq,twist39_mass]

theorem twist39_norm (r : ℝ) (x : Pair25) : ‖twist39 r x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    rw [twist39_apply,spin19_norm]
    exact norm_le_pi_norm _ _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    simpa only [twist39_apply,spin19_norm] using norm_le_pi_norm (twist39 r x) j

theorem twist39_zero (x : Pair25) : twist39 0 x = x := by
  funext j
  simp [twist39_apply,symbol]

theorem twist39_pair (r s : ℝ) (x : Pair25) :
    twist39 r (twist39 s x) = twist39 (r+s) x := by
  funext j
  simp only [twist39_apply,twist39_mass,smul_smul,← Complex.exp_add,symbol,add_mul,
    Complex.ofReal_add,mul_add]

theorem twist39_smooth : ContDiff ℝ ω (fun p : ℝ × Pair25 => twist39 p.1 p.2) := by
  refine contDiff_pi.mpr fun j => ?_
  simp only [twist39_apply]
  have hx : ContDiff ℝ ω (fun p : ℝ × Pair25 => p.2 j) :=
    (contDiff_apply ℝ V j).comp contDiff_snd
  have h : ContDiff ℝ ω (fun p : ℝ × Pair25 => symbol (p.1 * (sign39 j * mass21 p.2 j))) :=
    (contDiff_const (c:=Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (contDiff_const.mul (hx.norm_sq ℂ))))
  exact h.cexp.smul hx

theorem twist39_deriv (x : Pair25) (r : ℝ) :
    HasDerivAt (fun s => twist39 s x) (contrastField38 (twist39 r x)) r := by
  refine hasDerivAt_pi.mpr fun j => ?_
  simp only [field39_apply,twist39_mass,twist39_apply]
  let c := sign39 j * mass21 x j
  change HasDerivAt (fun s => Complex.exp (symbol (s*c)) • x j)
    (symbol c • (Complex.exp (symbol (r*c)) • x j)) r
  rw [smul_smul,mul_comm (symbol c)]
  simpa only [mul_comm c] using (phase_deriv20 c r).smul_const (x j)

theorem sign39_abs (j : Fin 2) : |sign39 j| = 4 := by
  fin_cases j <;> norm_num [sign39]

theorem twist39_near (r : ℝ) (x : Pair25) :
    ‖twist39 r x - x‖ ≤ 4 * |r| * ‖x‖ ^ 3 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,twist39_apply]
  let z := Complex.exp (symbol (r * (sign39 j * mass21 x j)))
  rw [show z • x j - x j = (z - 1) • x j by rw [sub_smul,one_smul],norm_smul]
  have hd : ‖z-1‖ ≤ |r| * (4 * ‖x j‖^2) := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,sign39_abs,mass21,abs_of_nonneg (sq_nonneg ‖x j‖)]
  calc
    _ ≤ (|r| * (4 * ‖x j‖^2)) * ‖x j‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = 4 * |r| * ‖x j‖ ^ 3 := by ring
    _ ≤ _ := by gcongr; exact norm_le_pi_norm x j

end KAMDrift.MatrixNF
