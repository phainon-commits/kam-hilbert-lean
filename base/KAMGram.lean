import Result38
import Unique38

/-! Single entry point. The signed equation has a closed observable
dynamics even outside the regime of the scalar homological solver. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def sum38 (A : Matrix38) : ℂ := trace38 A 0 0 + trace38 A 1 1

theorem sum38_ode (h l f : ℝ) (A : Matrix38) : sum38 (drivenODE38 h l f A) = 0 := by
  norm_num [sum38,trace38,drivenODE38,ode38,crossIndex38,exchange38,symbol]
  ring

theorem sum38_mass (x : Pair25) : (sum38 (table38 x)).re = 2 * total37 x := by
  have he := merge21_mass x
  rw [Fin.sum_univ_two] at he
  change diag38 (table38 x) 0 + diag38 (table38 x) 1 = _
  rw [diag38_table]
  exact he

theorem driven38_mass {U : ℝ → Matrix38} {f : ℝ → ℝ} {h l : ℝ}
    (hu : ∀ t, HasDerivAt U (drivenODE38 h l (f t) (U t)) t) (t : ℝ) :
    sum38 (U t) = sum38 (U 0) := by
  have he (s : ℝ) : HasDerivAt (fun r => sum38 (U r)) 0 s := by
    have hd (i j : Label38) := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hu s) i) j
    rw [← sum38_ode h l (f s) (U s)]
    exact ((hd (0,0) (0,0)).add (hd (0,1) (0,1))).add
      ((hd (1,0) (1,0)).add (hd (1,1) (1,1)))
  exact is_const_of_deriv_eq_zero (f:=fun r => sum38 (U r))
    (fun s => (he s).differentiableAt) (fun s => (he s).deriv) t 0

namespace TwoAngles
variable {ω b : Frequency 2} {u : ℝ → Pair25} {h l : ℝ} {c f : ℝ → ℝ}

def Signed38 (ω b : Frequency 2) (h l : ℝ) (c f : ℝ → ℝ) (u : ℝ → Pair25) : Prop :=
  Continuous c ∧ Continuous f ∧
  inhom38 ω levels25 drive23 b (fun t => driven38 h l (c t) (f t) (u t)) u

theorem Signed38.equation (hu : Signed38 ω b h l c f u) (t : ℝ) :
    HasDerivAt (fun s => table38 (u s)) (drivenODE38 h l (f t) (table38 (u t))) t := by
  have hx := small 1 cross_example24.1
  have hp := field22_data zero_lt_one hx.1 hx.2.1 ω b
  apply inhom38.forced (a:=sizes20) (P:=drive20) hu.2.2 hu.1 hu.2.1 _ hp.1 hp.2 t
  intro s
  rw [path_eq20]
  exact twin_synth23 hx.1 ((real_lift _).mem zero_lt_one)

theorem Signed38.conserved (hu : Signed38 ω b h l c f u) (t : ℝ) :
    total37 (u t) = total37 (u 0) := by
  have he := congrArg Complex.re (driven38_mass hu.equation t)
  rw [sum38_mass,sum38_mass] at he
  linarith

theorem Signed38.independent {η a : Frequency 2} {e : ℝ → ℝ} {v : ℝ → Pair25}
    (hu : Signed38 ω b h l c f u) (hv : Signed38 η a h l e f v)
    (he : table38 (u 0) = table38 (v 0)) (t : ℝ) :
    table38 (u t) = table38 (v t) :=
  congrFun (driven38_unique hu.2.1 hu.equation hv.equation he) t

end TwoAngles
end KAMDrift.MatrixNF
