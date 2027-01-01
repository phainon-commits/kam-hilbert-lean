import RotorData

/-! The Hamiltonian lift of the rotor has d angle and d action coordinates.
Actions and constants are covectors, avoiding any choice of Euclidean structure. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor
namespace KAMRotor

variable {d : ℕ}

abbrev Cov (d : ℕ) := Point d →L[ℂ] ℂ

def RealCov (c : Cov d) : Prop := ∀ v, RealPoint v → star (c v) = c v

def action (u p S : Fn d) (c : Cov d) (z : Point d) : Cov d :=
  fderiv ℂ S z + c - p z • fderiv ℂ u z

def component (u p S : Fn d) (c : Cov d) (v : Point d) : Fn d :=
  fun z => action u p S c z v

theorem component_apply (u p S : Fn d) (c : Cov d) (v z : Point d) :
    component u p S c v z = dir v S z + c v - p z * dir v u z := rfl

def lagrangian (e : Point d) (u p V : Fn d) : Fn d :=
  fun z => pull e u V z + (p z)^2 / 2

structure Generating (w e : Point d) (u p V S : Fn d) (k : ℂ) (M : ℝ) : Prop where
  reg : RF (1/4) S
  bound : Bnd (1/4) S M
  realK : star k = k
  equation : Set.EqOn (dir w S) (fun z => lagrangian e u p V z - k) (strip d (1/4))

def kinetic (w e : Point d) (I : Cov d) : ℂ := I w + (I e)^2/2

def rotorH (w e : Point d) (V : Fn d) (z : Point d) (I : Cov d) : ℂ :=
  kinetic w e I - V z

end KAMRotor

