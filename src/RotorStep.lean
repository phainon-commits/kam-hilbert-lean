import RotorIdentities
import RotorCorrection
import RotorSolve
import RotorTaylor

/-! Assemble a Newton step, including the two zero-mode constraints and the new defect. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

structure Move (r M : ℝ) (m q : Fn d) : Prop where
  mr : RF r m
  qr : RF r q
  mb : Bnd r m M
  qb : Bnd r q M
  dm : DBnd r m M
  dq : DBnd r q M

theorem Move.mono {r M N : ℝ} {m q : Fn d} (h : Move r M m q) (hm : M ≤ N) :
    Move r N m q :=
  ⟨h.mr, h.qr, h.mb.mono hm, h.qb.mono hm, h.dm.mono hm, h.dq.mono hm⟩

theorem frame_small {e : Point d} {r : ℝ} {u : Fn d}
    (hd : DBnd r u (1/16)) (he : ‖e‖ ≤ 1) :
    Bnd r (frame e u - 1) (1/16) := by
  rw [frame, add_sub_cancel_left]
  exact hd.direction he

set_option maxHeartbeats 1700000 in
theorem rotor_step {ω ν : Frequency d} {F u p : Fn d} {r b σ W γ τ η : ℝ}
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (he : ‖lift ν‖ ≤ 1) (hF : Force (lift ν) F b) (hb : b ≤ taylorCeiling d)
    (hσ : 0 < σ) (hs : σ ≤ 1) (hr : 0 < r - 16*σ) (hr1 : r ≤ 1)
    (hfee : Fees d γ τ σ W) (hη : 0 ≤ η) (hcost : stepPrice W * η ≤ 1/8)
    (h : Approx (lift ω) (lift ν) F r η u p) :
    ∃ m q : Fn d, Move (r - 16*σ) (stepPrice W * η) m q ∧
      Set.EqOn (dir (lift ω) (u+m)) (p+q) (strip d (r - 16*σ)) ∧
      Bnd (r - 16*σ) (defect (lift ω) (lift ν) F (u+m) (p+q)) (stepPrice W * η^2) := by
  have hr0 : 0 < r := by linarith only [hr, hσ]
  have hr6 : 0 < r - 6*σ := by linarith only [hr, hσ]
  have hsr : r - 6*σ ≤ r := by linarith only [hσ]
  have hs6 : r - 16*σ ≤ r - 6*σ := by linarith only [hσ]
  have hs0 := hs6.trans hsr
  obtain ⟨hB, hC, hE, hLB, hLC, hz⟩ := h.identities hF he hr0 hr1
  have hnear := frame_small h.du he
  obtain ⟨v,a,hv,ha,bv,ba,hLv,hLa⟩ := rotor_double_solve hω hγ hτ hσ hs hr6
    hfee hη hB hnear hE h.err hz
  let m := frame (lift ν) u * v
  let q := dir (lift ν) p * v + a
  have hm : RF (r - 6*σ) m := (hB.shrink hsr).mul hv
  have hq : RF (r - 6*σ) q := ((hC.shrink hsr).mul hv).add ha
  have sub : strip d (r - 6*σ) ⊆ strip d r := fun _ ht => mem_larger ht hsr
  obtain ⟨hLm, hLq⟩ := rotor_correction (hB.shrink hsr) (hC.shrink hsr) hv ha
    (hnear.shrink hsr) (hLB.mono sub) (hLC.mono sub) hLv hLa
  obtain ⟨bm, bq⟩ := rotor_move_bnd hfee.one hη (hnear.shrink hsr)
    ((h.dp.direction he).shrink hsr) bv ba
  obtain ⟨mb, dm⟩ := move_cost hfee hη hr6 hσ hs hm bm
  obtain ⟨qb, dq⟩ := move_cost hfee hη hr6 hσ hs hq bq
  refine ⟨m, q, ⟨hm.shrink hs6, hq.shrink hs6, mb, qb, dm, dq⟩, ?_, ?_⟩
  · intro z ht
    have hz6 := mem_larger ht hs6
    have hz0 := mem_larger ht hs0
    rw [dir_add (lift ω) (h.upr.diff hz0) (hm.diff hz6), h.first hz0,
      hLm hz6]
    rfl
  · have hdE := (dbnd_of_bnd hE.reg h.err hr0 hσ hs).direction he
    have hdE' := hdE.mono (mul_le_mul_of_nonneg_right hfee.grad hη)
    exact rotor_quadratic hF hb he (hs0.trans hr1) hfee.one hη hcost
      (h.ub.shrink hs0) (h.ppr.shrink hs0) (hq.shrink hs6)
      (bm.shrink hs6) (bv.shrink hs6)
      (hdE'.shrink (by linarith only [hσ]))
      (hLq.mono (fun _ ht => mem_larger ht hs6))

end KAMRotor

