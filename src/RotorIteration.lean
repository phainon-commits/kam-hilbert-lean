import RotorSchedule
import RotorStep

/-! Construct the full sequence of approximants with simultaneous derivative budgets. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor Filter Topology

namespace KAMRotor

variable {d : ℕ}

structure Stage (w e : Point d) (F : Fn d) (η : ℕ → ℝ) (n : ℕ) (u p : Fn d) : Prop where
  approx : Approx w e F (width n) (η n) u p
  ub : Bnd (width n) u (bank n)
  pb : Bnd (width n) p (bank n)
  du : DBnd (width n) u (bank n)
  dp : DBnd (width n) p (bank n)

theorem stage_zero {w e : Point d} {F : Fn d} {η : ℕ → ℝ}
    (hF : Force e F (η 0)) :
    Stage w e F η 0 0 0 := by
  have h0 : Bnd (width 0) (0 : Fn d) (bank 0) := by
    intro z _
    simp [bank]
  have hd : DBnd (width 0) (0 : Fn d) (bank 0) := by
    intro z _
    simp [bank]
  have h1 : Bnd (width 0) (0 : Fn d) (1/8) := h0.mono (by norm_num [bank])
  refine ⟨⟨RF.zero, RF.zero, h1, h1, hd.mono (by norm_num [bank]),
    hd.mono (by norm_num [bank]), ?_, ?_⟩, h0, h0, hd, hd⟩
  · intro z _
    simp [dir]
  · intro z hz
    simpa [defect, pull, dir] using hF.small z (mem_larger hz (by norm_num [width]))

variable {ω ν : Frequency d} {F u p : Fn d} {η : ℕ → ℝ} {n : ℕ}

set_option maxHeartbeats 1100000 in
theorem Stage.next {γ τ W : ℝ} (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (he : ‖lift ν‖ ≤ 1) (hF : Force (lift ν) F (η 0)) (hb : η 0 ≤ taylorCeiling d)
    (hη : 0 < η n) (hf : Fees d γ τ (slice n) W)
    (hpay : stepPrice W * η n ≤ allowance n) (hq : stepPrice W * (η n)^2 ≤ η (n+1))
    (h : Stage (lift ω) (lift ν) F η n u p) :
    ∃ a b : Fn d, Stage (lift ω) (lift ν) F η (n+1) a b ∧
      Move (width (n+1)) (allowance n) (a-u) (b-p) := by
  obtain ⟨hs, hs1⟩ := slice_bounds n
  have hr : 0 < width n - 16 * slice n := by
    rw [← width_succ]
    exact lt_trans (by norm_num) (width_bounds (n + 1)).1
  have hsub : width (n+1) ≤ width n := by
    rw [width_succ]
    exact sub_le_self _ (by positivity)
  have happ : allowance n ≤ 1/8 := by
    linarith only [bank_succ n, (bank_bounds n).1, (bank_bounds (n+1)).2]
  obtain ⟨m,q,hm,hfirst,herr⟩ := rotor_step hω hγ hτ he hF hb hs hs1 hr
    (width_bounds n).2 hf hη.le (hpay.trans happ) h.approx
  rw [← width_succ] at hm hfirst herr
  have ht := hm.mono hpay
  have hur := h.approx.upr.shrink hsub
  have hpr := h.approx.ppr.shrink hsub
  have hu := (h.ub.shrink hsub).add ht.mb
  have hp := (h.pb.shrink hsub).add ht.qb
  have hdu := (h.du.shrink hsub).add ht.dm hur.reg ht.mr.reg
  have hdp := (h.dp.shrink hsub).add ht.dq hpr.reg ht.qr.reg
  rw [bank_succ] at hu hp hdu hdp
  have hb1 := (bank_bounds (n+1)).2
  refine ⟨u+m, p+q, ⟨⟨hur.add ht.mr, hpr.add ht.qr, hu.mono (hb1.trans (by norm_num)),
    hp.mono (hb1.trans (by norm_num)), hdu.mono (hb1.trans (by norm_num)),
    hdp.mono (hb1.trans (by norm_num)), hfirst, herr.mono hq⟩, hu, hp, hdu, hdp⟩, ?_⟩
  rw [add_sub_cancel_left, add_sub_cancel_left]
  exact ht

theorem rotor_sequence {γ τ : ℝ} {W : ℕ → ℝ}
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (he : ‖lift ν‖ ≤ 1) (hF : Force (lift ν) F (η 0)) (hb : η 0 ≤ taylorCeiling d)
    (hfee : ∀ n, 0 < η n ∧ Fees d γ τ (slice n) (W n) ∧
        stepPrice (W n) * η n ≤ allowance n ∧ stepPrice (W n) * (η n)^2 ≤ η (n+1)) :
    ∃ a b : ℕ → Fn d, (∀ n, Stage (lift ω) (lift ν) F η n (a n) (b n)) ∧
      ∀ n, Move (width (n+1)) (allowance n) (a (n+1) - a n) (b (n+1) - b n) := by
  let X (n : ℕ) := {x : Fn d × Fn d // Stage (lift ω) (lift ν) F η n x.1 x.2}
  have step (n : ℕ) (x : X n) : ∃ y : X (n+1),
      Move (width (n+1)) (allowance n) (y.val.1 - x.val.1) (y.val.2 - x.val.2) := by
    obtain ⟨hη,hfee',hp,hq⟩ := hfee n
    obtain ⟨a,b,h,m⟩ := Stage.next hω hγ hτ he hF hb hη hfee' hp hq x.property
    exact ⟨⟨(a,b),h⟩,m⟩
  let x₀ : X 0 := ⟨(0,0), stage_zero hF⟩
  let x : (n : ℕ) → X n := Nat.rec (motive := X) x₀ (fun n z => Classical.choose (step n z))
  exact ⟨fun n => (x n).val.1, fun n => (x n).val.2,
    fun n => (x n).property, fun n => Classical.choose_spec (step n (x n))⟩

end KAMRotor

