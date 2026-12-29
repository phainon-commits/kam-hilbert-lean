import SpinGram
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-! The spin action in the autonomous model is -D/4. This choice gives the
same Hamiltonian time for the spin and the oscillator actions. -/
noncomputable section
namespace KAMSpin

def transverseRadius (r p : ℝ) : ℝ := Real.sqrt (r^2 - 16*p^2)

def actionSpin (r p φ : ℝ) : Spin :=
  ⟨-4*p, transverseRadius r p * Real.cos φ, transverseRadius r p * Real.sin φ⟩

def spinEnergy (η ε m f r p φ : ℝ) : ℝ :=
  η*p + (2*beta)*p^2 + ε*m*f*transverseRadius r p * Real.cos φ

def coupledRate (η ε m f : ℝ) (s : Spin) : Spin :=
  gramRate (energyGradient η beta ε ⟨0,m*f,0⟩ s) s

theorem actionSpin_transverse (r p φ : ℝ) :
    transverseSq (actionSpin r p φ) = (transverseRadius r p)^2 := by
  simp only [transverseSq, actionSpin]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem actionSpin_norm {r p : ℝ} (h : 0 < r^2 - 16*p^2) (φ : ℝ) :
    spinNormSq (actionSpin r p φ) = r^2 := by
  have hp := actionSpin_transverse r p φ
  rw [transverseRadius, Real.sq_sqrt h.le] at hp
  unfold spinNormSq
  rw [add_assoc]
  change (-4*p)^2 + transverseSq (actionSpin r p φ) = r^2
  rw [hp]
  ring

theorem spinEnergy_polarDerivative (η ε m f r p φ : ℝ) :
    HasDerivAt (spinEnergy η ε m f r p)
      ((coupledRate η ε m f (actionSpin r p φ)).D / 4) φ := by
  rw [coupledRate, original_actionRate]
  have hd := (((Real.hasDerivAt_cos φ).const_mul (ε*m*f*transverseRadius r p)).const_add
    (η*p + 2*beta*p^2))
  have he : -4*ε*m*f*(actionSpin r p φ).I/4 =
      ε*m*f*transverseRadius r p * (-Real.sin φ) := by
    change -4*ε*m*f*(transverseRadius r p * Real.sin φ)/4 = _
    ring
  rw [he]
  exact hd

theorem transverseRadius_deriv {r p : ℝ} (h : 0 < r^2 - 16*p^2) :
    HasDerivAt (transverseRadius r) (-16*p/transverseRadius r p) p := by
  have hd := (((hasDerivAt_pow 2 p).const_mul 16).const_sub (r^2)).sqrt h.ne'
  unfold transverseRadius
  convert hd using 1
  norm_num
  ring

theorem spinEnergy_actionDerivative (η ε m f : ℝ) {r p : ℝ}
    (h : 0 < r^2 - 16*p^2) (φ : ℝ) :
    let s := actionSpin r p φ
    HasDerivAt (fun u => spinEnergy η ε m f r u φ)
      (angleRate s (coupledRate η ε m f s)) p := by
  dsimp only
  have ht : 0 < transverseRadius r p := Real.sqrt_pos.2 h
  have hρ : 0 < transverseSq (actionSpin r p φ) := by
    rw [actionSpin_transverse]
    exact pow_pos ht 2
  rw [coupledRate, (reduced_rates η beta ε ⟨0,m*f,0⟩ _ hρ).2,
    perturbAction, actionSpin_transverse]
  have hp := (hasDerivAt_id' p).const_mul η
  have hq := (hasDerivAt_pow 2 p).const_mul (2*beta)
  have hr := ((transverseRadius_deriv h).const_mul (ε*m*f)).mul_const (Real.cos φ)
  unfold spinEnergy
  have hd : HasDerivAt (fun u => η*u+(2*beta)*u^2+
      ε*m*f*transverseRadius r u * Real.cos φ)
      (η*1+(2*beta)*((2:ℕ)*p^(2-1))+
        (ε*m*f*(-16*p/transverseRadius r p))*Real.cos φ) p :=
    (hp.add hq).add hr
  convert hd using 1
  norm_num [actionSpin]
  field_simp [ht.ne']
  ring

/-- Equal-time canonical Hamilton equations for the new pair (φ,p). -/
theorem spinEnergy_canonical (η ε m f : ℝ) {r p : ℝ}
    (h : 0 < r^2 - 16*p^2) (φ : ℝ) :
    let s := actionSpin r p φ
    let v := coupledRate η ε m f s
    angleRate s v = deriv (fun u => spinEnergy η ε m f r u φ) p ∧
      (-v.D/4) = -deriv (spinEnergy η ε m f r p) φ := by
  dsimp only
  refine ⟨(spinEnergy_actionDerivative η ε m f h φ).deriv.symm, ?_⟩
  rw [(spinEnergy_polarDerivative η ε m f r p φ).deriv, neg_div]

theorem spinEnergy_zero_twist (η m f r φ p : ℝ) :
    HasDerivAt (fun u => spinEnergy η 0 m f r u φ) (η+4*beta*p) p := by
  have hd := ((hasDerivAt_id' p).const_mul η).add
    (((hasDerivAt_id' p).pow 2).const_mul (2*beta))
  have he : η+4*beta*p = η*1+2*beta*((2:ℕ)*p^(2-1)*1) := by norm_num; ring
  rw [he]
  simpa only [spinEnergy, zero_mul, add_zero] using! hd

/-- In particular the oscillator is affected by the actual Gram coordinate R. -/
theorem oscillator_feedback (η ε m r p φ u v : ℝ) :
    -deriv (fun w => spinEnergy η ε m (Real.cos w * Real.cos v) r p φ) u =
      ε*m*(actionSpin r p φ).R*Real.sin u*Real.cos v := by
  have hd := ((((((Real.hasDerivAt_cos u).mul_const (Real.cos v)).const_mul (ε*m)).mul_const
    (transverseRadius r p)).mul_const (Real.cos φ)).const_add (η*p + 2*beta*p^2))
  unfold spinEnergy
  rw [hd.deriv]
  dsimp only [actionSpin]
  ring

/-- The two frame columns contribute opposite angular terms to the primitive. -/
theorem frame_one_form {r : ℝ} (hr : 0 < r) (m p : ℝ) :
    let bSq := (r - (-4*p))/(2*r);
    (- (1/2:ℝ)) * (((m+r)/2)*bSq - ((m-r)/2)*bSq) = -(r/4+p) := by
  dsimp only
  field_simp [hr.ne']
  ring

theorem spin_resonance_diameter (η c t t' δ : ℝ) (l : ℤ) (hl : l ≠ 0)
    (h : |(l:ℝ)*(η+4*beta*t) + c| < δ)
    (h' : |(l:ℝ)*(η+4*beta*t') + c| < δ) :
    |t-t'| < 2*δ/(4*beta*|(l:ℝ)|) := by
  have hb : 0 < beta := lt_trans (by norm_num : (0:ℝ) < 3) beta_bounds.1
  have hl' : 0 < |(l:ℝ)| := abs_pos.mpr (by exact_mod_cast hl)
  apply (lt_div_iff₀ (by positivity : 0 < 4*beta*|(l:ℝ)|)).mpr
  have he : (t-t')*(4*beta)*(l:ℝ) =
      ((l:ℝ)*(η+4*beta*t) + c) - ((l:ℝ)*(η+4*beta*t') + c) := by ring
  calc
    _ = |(t-t')*(4*beta)*(l:ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4*beta)]
      ring
    _ ≤ |(l:ℝ)*(η+4*beta*t) + c| + |(l:ℝ)*(η+4*beta*t') + c| := by
      rw [he]
      exact abs_sub _ _
    _ < 2*δ := by linarith

end KAMSpin

