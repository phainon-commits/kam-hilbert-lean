import RotorData

/-! Real orbits and lattice covariance of the rotor parametrization. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

private theorem lift_add_cover (x y : Frequency d) : lift (x + y) = lift x + lift y := by
  funext i
  simp only [lift, Pi.add_apply, Complex.ofReal_add]

private theorem lift_real_line (x ω : Frequency d) (t : ℝ) :
    lift (x + t • ω) = KAMInfinite.path ω (lift x) t := by
  rw [lift_add_cover, KAMInfinite.path]
  congr 1
  funext i
  simp only [lift, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]

/-- Differentiation along a real line gives the real trace of the directional
derivative on the complex strip. -/
theorem traceR_deriv {f : Fn d} {r : ℝ} (hf : Regular r f) (hr : 0 < r)
    (x ω : Frequency d) (t : ℝ) :
    HasDerivAt (fun s => traceR f (x + s • ω))
      (traceR (dir (lift ω) f) (x + t • ω)) t := by
  have ht : lift (x + t • ω) ∈ strip d r := (real_lift (x + t • ω)).mem hr
  have hline : HasDerivAt (fun s : ℝ => lift (x + s • ω)) (lift ω) t := by
    simpa only [lift_real_line] using KAMInfinite.path_deriv ω (lift x) t
  have hcomp := ((reg_diff hf ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp

/-- The lifted angle is the argument of the force pullback on the real slice. -/
theorem lift_angle {u : Fn d} (hu : RealOnSlice u) (ν x : Frequency d) :
    lift (angle ν u x) = lift x + u (lift x) • lift ν := by
  have hi : (u (lift x)).im = 0 := Complex.conj_eq_iff_im.mp (hu _ (real_lift x))
  have hre : (traceR u x : ℂ) = u (lift x) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, hi])
  funext i
  change ((x i + traceR u x * ν i : ℝ) : ℂ) = (x i : ℂ) + u (lift x) * (ν i : ℂ)
  rw [Complex.ofReal_add, Complex.ofReal_mul, hre]

/-- The real trace of a periodic function is periodic on the real cover. -/
theorem traceR_periodic {r : ℝ} {f : Fn d} (hf : Regular r f)
    (x : Frequency d) (m : Mode d) : traceR f (x + lat m) = traceR f x := by
  unfold traceR
  rw [lift_add_cover]
  exact congrArg Complex.re (hf.periodic (lift x) m)

/-- The angle parametrization commutes with the lattice translations. -/
theorem angle_periodic {r : ℝ} {u : Fn d} (hu : Regular r u)
    (ν x : Frequency d) (m : Mode d) : angle ν u (x + lat m) = angle ν u x + lat m := by
  unfold angle
  rw [traceR_periodic hu x m, add_right_comm]

/-- The limiting strip equations yield a real orbit for each initial angle. -/
theorem Solution.orbit {ω ν : Frequency d} {u p F : Fn d}
    (h : Solution (lift ω) (lift ν) F u p) (x : Frequency d) :
    Orbit ω ν F (fun t => angle ν u (x + t • ω)) (fun t => traceR p (x + t • ω)) := by
  intro t
  let y := x + t • ω
  have hy : lift y ∈ strip d (1/2) := (real_lift y).mem (by norm_num)
  have hfirst : traceR (dir (lift ω) u) y = traceR p y := congrArg Complex.re (h.first hy)
  have hsecond : traceR (dir (lift ω) p) y = traceR F (angle ν u y) := by
    unfold traceR
    rw [h.second hy, lift_angle h.upr.real] <;> rfl
  have hbase : HasDerivAt (fun s : ℝ => x + s • ω) ω t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const ω).const_add x)
  have hu : HasDerivAt (fun s => traceR u (x + s • ω)) (traceR p y) t := by
    rw [← hfirst]
    exact traceR_deriv h.upr.reg (by norm_num) x ω t
  refine ⟨hbase.add (hu.smul_const ν), ?_⟩
  change HasDerivAt (fun s => traceR p (x + s • ω)) (traceR F (angle ν u y)) t
  rw [← hsecond]
  exact traceR_deriv h.ppr.reg (by norm_num) x ω t

end KAMRotor
