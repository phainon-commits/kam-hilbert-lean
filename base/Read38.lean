import Closed38

/-! The four-lane observables can be measured after undoing the common
train. The reduced two-channel observables need no such undoing. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {Φ : Time25 d} {h l : ℝ} {T : Train26 d}

theorem Train26.trace38 (T : Train26 d) (p : State25 d) :
    MatrixNF.trace38 (T.table p) 0 1 = beat38 p.2 := by
  rw [table,trace38_beat]
  exact (T.beat p.1 (T.undo p.1 p.2)).symm.trans (congrArg beat38 (T.act_undo p.1 p.2))

theorem Train26.diag38 (T : Train26 d) (p : State25 d) :
    MatrixNF.diag38 (T.table p) = mass21 (merge21 p.2) := by
  rw [table,diag38_table]
  have he := T.merge p.1 (T.undo p.1 p.2)
  rw [T.act_undo] at he
  rw [he,T.mass]

theorem Closed38.readout (H : Closed38 h l Φ T.table) {p q : State25 d}
    (he : T.table p = T.table q) (t : ℝ) :
    mass21 (merge21 (Φ t p).2) = mass21 (merge21 (Φ t q).2) ∧
    beat38 (Φ t p).2 = beat38 (Φ t q).2 := by
  rw [← T.diag38,← T.diag38,← T.trace38,← T.trace38,H.same he t]
  exact ⟨rfl,rfl⟩

end KAMDrift.MatrixNF
