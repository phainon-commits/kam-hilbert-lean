import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Algebra of a connection jet

The variables stand for values and directional derivatives at a point. The
hypotheses supply the product rules and the differentiated conjugacy equation.
All identities use ordinary ring multiplication.
-/

namespace KAMFeedback

section Ring

variable {R : Type*} [Ring R]

/-- The differentiated inverse product determines the inverse derivative. -/
theorem inverse_jet_of_product {T W Tω Wω : R}
    (hWT : W * T = 1) (hprod : Tω * W + T * Wω = 0) :
    Wω = -(W * Tω * W) := by
  have hmul : W * (Tω * W + T * Wω) = W * Tω * W + (W * T) * Wω := by
    noncomm_ring
  rw [hprod, mul_zero, hWT, one_mul] at hmul
  calc
    Wω = (W * Tω * W + Wω) - W * Tω * W := by noncomm_ring
    _ = -(W * Tω * W) := by rw [← hmul, zero_sub]

/-- The inverse-direction identity for a frame with a constant target generator. -/
theorem inverse_transport_jet {A L T W Tω Wω : R}
    (hTW : T * W = 1) (hWT : W * T = 1)
    (hTω : Tω = A * T - T * L) (hWω : Wω = -(W * Tω * W)) :
    Wω = L * W - W * A := by
  calc
    Wω = -(W * A * (T * W)) + (W * T) * L * W := by
      rw [hWω, hTω]
      noncomm_ring
    _ = L * W - W * A := by
      simp only [hTW, hWT, mul_one, one_mul]
      noncomm_ring

/-- Differentiating the frame in a second direction gives the connection equation. -/
theorem connection_jet {A Aη L T W Tω Tη Tωη Wω U Uω : R}
    (hTW : T * W = 1) (hWT : W * T = 1)
    (hTω : Tω = A * T - T * L)
    (hTωη : Tωη = Aη * T + A * Tη - Tη * L)
    (hWω : Wω = -(W * Tω * W))
    (hU : U = Tη * W) (hUω : Uω = Tωη * W + Tη * Wω) :
    Uω + U * A - A * U = Aη := by
  have hW : Wω = L * W - W * A := inverse_transport_jet hTW hWT hTω hWω
  have htransport : Uω = Aη + A * U - U * A := by
    calc
      Uω = Aη * (T * W) + A * (Tη * W) - (Tη * W) * A := by
        rw [hUω, hTωη, hW]
        noncomm_ring
      _ = Aη + A * U - U * A := by rw [hTW, mul_one, hU]
  rw [htransport]
  noncomm_ring

/-- The commutator seen in instantaneous coordinates. The middle term is the
conjugate of the original derivative, before differentiating the change of frame. -/
theorem connection_commutator_in_coordinates {A Aη U Uω S SInv : R}
    (hS : S * SInv = 1) (hconn : Uω + U * A - A * U = Aη) :
    (SInv * U * S) * (SInv * A * S) - (SInv * A * S) * (SInv * U * S) =
      SInv * (Aη - Uω) * S := by
  have hcomm : U * A - A * U = Aη - Uω := by
    calc
      U * A - A * U = (Uω + U * A - A * U) - Uω := by noncomm_ring
      _ = Aη - Uω := by rw [hconn]
  calc
    _ = SInv * (U * (S * SInv) * A - A * (S * SInv) * U) * S := by
      noncomm_ring
    _ = SInv * (Aη - Uω) * S := by simp only [hS, mul_one, hcomm]

/-- The moving-frame product rule adds the term from the derivative of the frame
to the generator. The source in the connection equation is conjugated. -/
theorem connection_in_moving_coordinates {A Aη U Uω S SInv Sω SInvω : R}
    (hS : S * SInv = 1) (hconn : Uω + U * A - A * U = Aη)
    (hSInvω : SInvω = -(SInv * Sω * SInv)) :
    (SInvω * U * S + SInv * Uω * S + SInv * U * Sω) +
      (SInv * U * S) * (SInv * A * S - SInv * Sω) -
      (SInv * A * S - SInv * Sω) * (SInv * U * S) = SInv * Aη * S := by
  rw [hSInvω]
  calc
    _ = SInv * (Uω + U * (S * SInv) * A - A * (S * SInv) * U) * S -
        SInv * U * (S * SInv) * Sω + SInv * U * Sω := by
      noncomm_ring
    _ = SInv * Aη * S := by
      simp only [hS, mul_one, hconn, sub_add_cancel]

/-- The forward and backward factors of the propagation have the stated products. -/
theorem constant_group_inverse {T W G GInv : R}
    (hTW : T * W = 1) (hWT : W * T = 1)
    (hG : G * GInv = 1) (hGInv : GInv * G = 1) :
    (T * G) * (GInv * W) = 1 ∧ (GInv * W) * (T * G) = 1 := by
  constructor
  · calc
      (T * G) * (GInv * W) = T * (G * GInv) * W := by noncomm_ring
      _ = 1 := by rw [hG, mul_one, hTW]
  · calc
      (GInv * W) * (T * G) = GInv * (W * T) * G := by noncomm_ring
      _ = 1 := by rw [hWT, mul_one, hGInv]

/-- The product of the frame with a constant-group factor satisfies the
transport equation with the original generator. -/
theorem constant_group_transport_jet {A L T Tω G Gω : R}
    (hTω : Tω = A * T - T * L) (hGω : Gω = L * G) :
    Tω * G + T * Gω = A * (T * G) := by
  rw [hTω, hGω]
  noncomm_ring

/-- Product rule for the inverse propagation factor. -/
theorem constant_group_inverse_jet {A L W Wω GInv GInvω : R}
    (hWω : Wω = L * W - W * A) (hGInvω : GInvω = -(GInv * L)) :
    GInvω * W + GInv * Wω = -((GInv * W) * A) := by
  rw [hWω, hGInvω]
  noncomm_ring

/-- When the constant-group factor does not vary in the second direction,
the right logarithmic derivative is that of the frame. -/
theorem constant_group_connection {Tη W G GInv : R} (hG : G * GInv = 1) :
    (Tη * G) * (GInv * W) = Tη * W := by
  calc
    _ = Tη * (G * GInv) * W := by noncomm_ring
    _ = Tη * W := by rw [hG, mul_one]

/-- The derivative of the connection pulled back by the propagation is the
pulled-back source term. -/
theorem connection_in_propagator {A Aη U Uω P PInv Pω PInvω : R}
    (hconn : Uω + U * A - A * U = Aη)
    (hPω : Pω = A * P) (hPInvω : PInvω = -(PInv * A)) :
    PInvω * U * P + PInv * Uω * P + PInv * U * Pω = PInv * Aη * P := by
  rw [hPω, hPInvω]
  calc
    _ = PInv * (Uω + U * A - A * U) * P := by noncomm_ring
    _ = PInv * Aη * P := by rw [hconn]

end Ring

/-- Entrywise form when the instantaneous generator is diagonal. -/
theorem connection_diagonal_entry {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {A Aη U Uω S SInv : Matrix ι ι R} {d : ι → R}
    (hS : S * SInv = 1) (hconn : Uω + U * A - A * U = Aη)
    (hd : SInv * A * S = Matrix.diagonal d) (i j : ι) :
    (SInv * (Aη - Uω) * S) i j =
      (SInv * U * S) i j * d j - d i * (SInv * U * S) i j := by
  have hcomm := connection_commutator_in_coordinates hS hconn
  rw [hd] at hcomm
  rw [← hcomm, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Over a commutative coefficient ring the diagonal difference factors out. -/
theorem connection_diagonal_gap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A Aη U Uω S SInv : Matrix ι ι R} {d : ι → R}
    (hS : S * SInv = 1) (hconn : Uω + U * A - A * U = Aη)
    (hd : SInv * A * S = Matrix.diagonal d) (i j : ι) :
    (SInv * (Aη - Uω) * S) i j = (SInv * U * S) i j * (d j - d i) := by
  calc
    _ = (SInv * U * S) i j * d j - d i * (SInv * U * S) i j :=
      connection_diagonal_entry hS hconn hd i j
    _ = _ := by rw [mul_sub, mul_comm (d i) ((SInv * U * S) i j)]

end KAMFeedback
