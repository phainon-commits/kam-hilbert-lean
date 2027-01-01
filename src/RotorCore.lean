import Base32.Part07

/-! Real analytic data for a nonlinear quasi-periodically forced rotor. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor
namespace KAMRotor

variable {d : ℕ}

abbrev Fn (d : ℕ) := Point d → ℂ

def dir (v : Point d) (f : Fn d) : Fn d := fun z => fderiv ℂ f z v

def pull (e : Point d) (u F : Fn d) : Fn d := fun z => F (z + u z • e)

def frame (e : Point d) (u : Fn d) : Fn d := 1 + dir e u

def defect (w e : Point d) (F u p : Fn d) : Fn d := pull e u F - dir w p

def Bnd (r : ℝ) (f : Fn d) (M : ℝ) : Prop :=
  ∀ z ∈ strip d r, ‖f z‖ ≤ M

def DBnd (r : ℝ) (f : Fn d) (M : ℝ) : Prop :=
  ∀ z ∈ strip d r, ‖fderiv ℂ f z‖ ≤ M

structure RF (r : ℝ) (f : Fn d) : Prop where
  reg : Regular r f
  real : RealOnSlice f

/-- A periodic potential with prescribed directional force. -/
structure Force (e : Point d) (F : Fn d) (η : ℝ) : Prop where
  regular : RF 2 F
  small : Bnd 2 F η
  primitive : ∃ (V : Fn d) (M : ℝ), Regular 2 V ∧ Bnd 2 V M ∧
    Set.EqOn (dir e V) F (strip d 2)

/-- Approximants obey the first differential equation exactly. -/
structure Approx (w e : Point d) (F : Fn d) (r η : ℝ) (u p : Fn d) : Prop where
  upr : RF r u
  ppr : RF r p
  ub : Bnd r u (1/8)
  pb : Bnd r p (1/8)
  du : DBnd r u (1/16)
  dp : DBnd r p 1
  first : Set.EqOn (dir w u) p (strip d r)
  err : Bnd r (defect w e F u p) η

def gradCost (d : ℕ) (σ : ℝ) := loss 1 σ * (3/σ)^d

structure Fees (d : ℕ) (γ τ σ W : ℝ) : Prop where
  one : 1 ≤ W
  grad : gradCost d σ ≤ W
  solve : costValue d γ τ σ 1 ≤ W

def stepPrice (W : ℝ) : ℝ := 65536 * W^4

def width (n : ℕ) : ℝ := 1/2 + (1/2)*(1/2:ℝ)^n

def slice (n : ℕ) : ℝ := (1/64)*(1/2:ℝ)^n

def allowance (n : ℕ) : ℝ := (1/128)*(1/2:ℝ)^n

def bank (n : ℕ) : ℝ := (1/64)*(1 - (1/2:ℝ)^n)

end KAMRotor

