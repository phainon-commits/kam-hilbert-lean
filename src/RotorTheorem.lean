import RotorData
import RotorIteration
import RotorLimit

/-! The analytic rotor theorem from the original scalar force alone. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor Filter Topology

namespace KAMRotor

variable {d : ℕ}

private theorem dir_tendsto {f : ℕ → Fn d} {g : Fn d} {z : Point d} (w : Point d)
    (h : Tendsto (fun n => fderiv ℂ (f n) z) atTop (𝓝 (fderiv ℂ g z))) :
    Tendsto (fun n => dir w (f n) z) atTop (𝓝 (dir w g z)) :=
  ((ContinuousLinearMap.apply ℂ ℂ w).continuous.tendsto (fderiv ℂ g z)).comp h

set_option maxHeartbeats 1100000 in
theorem rotor_converge {w e : Point d} {F : Fn d} {a b : ℕ → Fn d} {η : ℕ → ℝ}
    (he : ‖e‖ ≤ 1) (hF : Force e F (η 0)) (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ n, Stage w e F η n (a n) (b n))
    (hm : ∀ n, Move (width (n+1)) (allowance n) (a (n+1) - a n) (b (n+1) - b n)) :
    ∃ u p : Fn d, Solution w e F u p := by
  obtain ⟨u,hu,bu,du,tu⟩ := rotor_limit (fun n => (h n).approx.upr)
    (fun n => (h n).ub.mono (bank_bounds n).2) (fun n => (h n).du.mono (bank_bounds n).2)
    (fun n => (hm n).mb) (fun n => (hm n).dm)
  obtain ⟨p,hp,bp,dp,tp⟩ := rotor_limit (fun n => (h n).approx.ppr)
    (fun n => (h n).pb.mono (bank_bounds n).2) (fun n => (h n).dp.mono (bank_bounds n).2)
    (fun n => (hm n).qb) (fun n => (hm n).dq)
  have mem {z : Point d} (hz : z ∈ strip d (1/2)) (n : ℕ) :
      z ∈ strip d (width n) := mem_larger hz (width_bounds n).1.le
  refine ⟨u,p,hu,hp,bu,bp,du,dp,?_,?_⟩
  · intro z hz
    have ta := dir_tendsto w (tu z hz).2
    have te : Tendsto (fun n => b n z) atTop (𝓝 (dir w u z)) :=
      ta.congr' (Eventually.of_forall fun n => (h n).approx.first (mem hz n))
    exact tendsto_nhds_unique te (tp z hz).1
  · intro z hz
    have hx := pull_mem he (by norm_num : (1/2:ℝ) ≤ 1) (bu.mono (by norm_num)) hz
    have tx : Tendsto (fun n => z + a n z • e) atTop (𝓝 (z + u z • e)) :=
      tendsto_const_nhds.add ((tu z hz).1.smul tendsto_const_nhds)
    have tf : Tendsto (fun n => pull e (a n) F z) atTop (𝓝 (pull e u F z)) :=
      (hF.regular.diff hx).continuousAt.tendsto.comp tx
    have tb := dir_tendsto w (tp z hz).2
    have te : Tendsto (fun n => ‖defect w e F (a n) (b n) z‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).approx.err z (mem hz n)) hη
    have hz' : ‖pull e u F z - dir w p z‖ = 0 :=
      tendsto_nhds_unique (tf.sub tb).norm te
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz')).symm

/-- Uniform over frequencies with the same divisor data and over all unit directions.
The input involves no sequence of approximate solutions. -/
theorem rotor_kam (d : ℕ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (ω ν : Frequency d) (F : Fn d), Diophantine γ τ ω → ‖lift ν‖ ≤ 1 →
        Force (lift ν) F ε → ∃ u p : Fn d, Solution (lift ω) (lift ν) F u p := by
  obtain ⟨W,η,hb,ht,hfee⟩ := rotor_schedule d hγ hτ (taylorCeiling_pos d)
  refine ⟨η 0,(hfee 0).1,?_⟩
  intro ω ν F hω he hF
  obtain ⟨a,b,h,hm⟩ := rotor_sequence hω hγ hτ he hF hb hfee
  exact rotor_converge he hF ht h hm

end KAMRotor

