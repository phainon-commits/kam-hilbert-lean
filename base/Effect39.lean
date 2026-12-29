import Orbit39

/-! Exact energy left after subtracting the complete first order term.
The parameters are (alpha,beta,signal,frozen gap) and four Gram scalars. -/
noncomputable section
namespace KAMDrift.MatrixNF
open scoped ContDiff

abbrev Quad39 := ℝ × ℝ × ℝ × ℝ
abbrev Params39 := Quad39 × Quad39

def moved39 (t a b m d r i : ℝ) :=
  -turnD39 (t*b) m (-(turnD39 (t*a) m d i)) r

def work39 (t a b s δ m d r i : ℝ) :=
  s*m*(turnI39 (t*b) m (-(turnD39 (t*a) m d i)) r - r) -
    δ*a*m*(turnI39 (t*a) m d i - i) - speed39 m d*m*(a*i-b*r)

def effect39 (t a b s δ m d r i : ℝ) :=
  pot39 m (moved39 t a b m d r i) - pot39 m d + t * work39 t a b s δ m d r i

def error39 (p : ℝ × Params39) :=
  effect39 p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2
    p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

theorem moved39_zero (a b m d r i : ℝ) : moved39 0 a b m d r i = d := by
  simp [moved39,turnD39]

theorem moved39_deriv (a b m d r i : ℝ) :
    HasDerivAt (fun t => moved39 t a b m d r i) (-4*m*(a*i-b*r)) 0 := by
  have h (c : ℝ) : HasDerivAt (fun t => 4*(t*c)*m) (4*c*m) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const c).const_mul 4).mul_const m
  have hD := ((h a).cos.mul_const d).sub ((h a).sin.mul_const i)
  convert! ((((h b).cos.mul hD.neg).sub ((h b).sin.mul_const r)).neg) using 1
  simp
  ring

theorem pot39_deriv (m d : ℝ) : HasDerivAt (pot39 m) (-speed39 m d / 4) d := by
  have hp := (hasDerivAt_id' d).const_add m
  have hm := (hasDerivAt_id' d).const_sub m
  have ha := ((hp.pow 2).const_mul 2).add ((hp.const_mul 2).mul hm)
  convert! (ha.add ((hm.pow 2).const_mul (2+Real.sqrt 2))).div_const 8 using 1
  simp [speed39]
  ring

theorem error39_smooth : ContDiff ℝ ω error39 := by
  unfold error39 effect39 pot39 work39 moved39 turnD39 turnI39 speed39
  fun_prop

theorem error39_zero (z : Params39) : error39 (0,z) = 0 := by
  simp [error39,effect39,moved39_zero]

theorem effect39_deriv (a b s δ m d r i : ℝ) :
    HasDerivAt (fun t => effect39 t a b s δ m d r i) 0 0 := by
  have hw : DifferentiableAt ℝ (fun t => work39 t a b s δ m d r i) 0 := by
    unfold work39 turnD39 turnI39
    fun_prop
  have hp := (pot39_deriv m d).comp_of_eq 0 (moved39_deriv a b m d r i) (moved39_zero a b m d r i).symm
  convert! (hp.sub_const (pot39 m d)).add ((hasDerivAt_id' (0:ℝ)).mul hw.hasDerivAt) using 1
  simp [work39,turnD39,turnI39]
  ring

theorem error39_deriv (z : Params39) : HasDerivAt (fun t => error39 (t,z)) 0 0 :=
  effect39_deriv z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

end KAMDrift.MatrixNF
