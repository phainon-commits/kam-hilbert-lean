import Flow41

/-! Independent circle phases in the two Hadamard coordinates of a balanced
state. The positive shell mass makes the two circle coordinates observable. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {m : ℝ} {b : Frequency d} {x : Pair25}

def phaseState41 (x : Pair25) (p : Ang25 2) : Pair25 := fun j => (p j : ℂ) • x j

def hadPhase41 (x : Pair25) (p : Ang25 2) : Pair25 := had40 (phaseState41 (had40 x) p)

def phaseRate41 (δ : ℝ) : Frequency 2 := ![-δ/2,δ/2]

theorem Shell40.had_mem41 (hz : Shell40 m (b,x)) (a : Frequency d) :
    Shell40 m (a,had40 x) := by
  refine ⟨(had40_total x).trans hz.1,(had40_axis x).trans hz.2.2.1,
    (had40_re x).trans hz.2.1,?_⟩
  rw [had40_im,hz.2.2.2,neg_zero]

theorem Shell40.had_mass41 (hz : Shell40 m (b,x)) (j : Fin 2) :
    mass21 (had40 x) j = m/2 := by
  have hsum : mass21 (had40 x) 0 + mass21 (had40 x) 1 = m := by
    simpa only [total37,Fin.sum_univ_two] using (had40_total x).trans hz.1
  have hdiff : mass21 (had40 x) 0 - mass21 (had40 x) 1 = 0 := by
    rw [← beat38_real_torus,had40_re]
    exact hz.2.1
  fin_cases j
  · change mass21 (had40 x) 0 = m/2
    linarith only [hsum,hdiff]
  · change mass21 (had40 x) 1 = m/2
    linarith only [hsum,hdiff]

theorem Shell40.had_ne_zero41 (hz : Shell40 m (b,x)) (hm : 0 < m) (j : Fin 2) :
    had40 x j ≠ 0 := by
  intro hj
  have hh : ‖had40 x j‖^2 = m/2 := hz.had_mass41 j
  rw [hj,norm_zero] at hh
  exact (ne_of_gt (div_pos hm (by norm_num))) (hh.symm.trans (by norm_num))

theorem phaseState_mass41 (x : Pair25) (p : Ang25 2) : mass21 (phaseState41 x p) = mass21 x := by
  funext j
  simp only [mass21,phaseState41,norm_smul,Circle.norm_coe,one_mul]

theorem Shell40.phaseState_mem41 (hz : Shell40 m (b,x)) (p : Ang25 2) (a : Frequency d) :
    Shell40 m (a,phaseState41 x p) := by
  have hre : 2 * (⟪x 0,x 1⟫_ℂ).re = 0 := hz.2.1
  have him : -2 * (⟪x 0,x 1⟫_ℂ).im = 0 := (beat39_im x).symm.trans hz.2.2.2
  have hi : ⟪x 0,x 1⟫_ℂ = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [hre]
    · rw [Complex.zero_im]
      linarith only [him]
  have hp : ⟪phaseState41 x p 0,phaseState41 x p 1⟫_ℂ = 0 := by
    simp only [phaseState41,inner_smul_left,inner_smul_right,hi,mul_zero]
  refine ⟨?_,?_,?_,?_⟩
  · change total37 (phaseState41 x p) = m
    unfold total37
    rw [phaseState_mass41]
    exact hz.1
  · change 2 * (⟪phaseState41 x p 0,phaseState41 x p 1⟫_ℂ).re = 0
    simp only [hp,Complex.zero_re,mul_zero]
  · change (beat38 (phaseState41 x p)).re = 0
    rw [beat38_real_torus,phaseState_mass41,← beat38_real_torus]
    exact hz.2.2.1
  · change (beat38 (phaseState41 x p)).im = 0
    rw [beat39_im,hp,Complex.zero_im,mul_zero]

theorem Shell40.hadPhase_mem41 (hz : Shell40 m (b,x)) (p : Ang25 2) (a : Frequency d) :
    Shell40 m (a,hadPhase41 x p) :=
  ((hz.had_mem41 a).phaseState_mem41 p a).had_mem41 a

theorem hadPhase_one41 (x : Pair25) : hadPhase41 x 1 = x := by
  have hp : phaseState41 (had40 x) 1 = had40 x := by
    funext j
    simp only [phaseState41,Pi.one_apply,Circle.coe_one,one_smul]
  rw [hadPhase41,hp,had40_inv]

theorem hadPhase_continuous41 (x : Pair25) : Continuous (hadPhase41 x) := by
  change Continuous (had40L ∘ fun p : Ang25 2 => phaseState41 (had40 x) p)
  apply had40L.continuous.comp
  apply continuous_pi
  intro j
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hj : Continuous (fun p : Ang25 2 => p j) := continuous_apply j
  exact (hc.comp hj).smul (continuous_const (y := had40 x j))

theorem Shell40.hadPhase_injective41 (hz : Shell40 m (b,x)) (hm : 0 < m) :
    Function.Injective (hadPhase41 x) := by
  intro p q hh
  have he : phaseState41 (had40 x) p = phaseState41 (had40 x) q := by
    simpa only [hadPhase41,had40_inv] using congrArg had40 hh
  funext j
  apply Circle.ext
  have hj : (p j : ℂ) • had40 x j = (q j : ℂ) • had40 x j := congrFun he j
  have hzero : ((p j : ℂ)-(q j : ℂ)) • had40 x j = 0 := by
    rw [sub_smul,hj,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right (hz.had_ne_zero41 hm j))

private theorem phaseRate_scaled41 {m : ℝ} (hm : 0 < m) (δ t : ℝ) (j : Fin 2) :
    (-δ/(4*m)*t)*(sign39 j*(m/2)) = phaseRate41 δ j*t := by
  fin_cases j
  · change (-δ/(4*m)*t)*(4*(m/2)) = (-δ/2)*t
    field_simp [hm.ne']
    all_goals ring
  · change (-δ/(4*m)*t)*((-4)*(m/2)) = (δ/2)*t
    field_simp [hm.ne']
    all_goals ring

theorem Shell40.free_hadPhase41 (hz : Shell40 m (b,x)) (hm : 0 < m) (δ t : ℝ) (p : Ang25 2) :
    free41 m δ (hadPhase41 x p) t = hadPhase41 x (rot25 (phaseRate41 δ) p t) := by
  unfold free41 axisFlow40 hadPhase41
  rw [had40_inv]
  apply congrArg had40
  funext j
  rw [twist39_apply,phaseState_mass41,hz.had_mass41 j,phaseRate_scaled41 hm]
  have he (r : ℝ) : Complex.exp (symbol r) = (Circle.exp r : ℂ) := by
    rw [symbol,Circle.coe_exp,mul_comm]
  rw [he]
  simp only [phaseState41,rot25,Circle.coe_mul,smul_smul]

end KAMDrift.MatrixNF
