import RotorRules

/-! Limiting KAM equations and their interpretation on the real cover. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

structure Solution (w e : Point d) (F u p : Fn d) : Prop where
  upr : RF (1/2) u
  ppr : RF (1/2) p
  ub : Bnd (1/2) u (1/64)
  pb : Bnd (1/2) p (1/64)
  du : DBnd (1/2) u (1/64)
  dp : DBnd (1/2) p (1/64)
  first : Set.EqOn (dir w u) p (strip d (1/2))
  second : Set.EqOn (dir w p) (pull e u F) (strip d (1/2))

def traceR (f : Fn d) (x : Frequency d) : ℝ := (f (lift x)).re

def angle (ν : Frequency d) (u : Fn d) (x : Frequency d) : Frequency d :=
  x + traceR u x • ν

def lat (m : Mode d) : Frequency d := fun i => 2 * Real.pi * (m i : ℝ)

def Orbit (ω ν : Frequency d) (F : Fn d) (X : ℝ → Frequency d) (P : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt X (ω + P t • ν) t ∧ HasDerivAt P (traceR F (X t)) t

end KAMRotor

