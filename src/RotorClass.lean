import RotorAction
import RotorKernel

/-! Choose the cohomology class of the Lagrangian torus, including the zero direction. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

theorem choose_cov (ν : Frequency d) {a : ℂ} (ha : star a = a) (h0 : ν = 0 → a = 0) :
    ∃ c : Cov d, RealCov c ∧ c (lift ν) = a := by
  by_cases hz : ν = 0
  · exact ⟨0, fun _ _ => star_zero _, (h0 hz).symm⟩
  obtain ⟨i,hi⟩ : ∃ i, ν i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let P : Cov d := ContinuousLinearMap.proj i
  have hi' : (ν i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  refine ⟨(a / (ν i : ℂ)) • P, ?_, ?_⟩
  · intro v hv
    change star (a / (ν i : ℂ) * v i) = a / (ν i : ℂ) * v i
    rw [star_mul, star_div₀, ha, hv i, show star (ν i : ℂ) = (ν i : ℂ) from real_lift ν i,
      mul_comm]
  · change a / (ν i : ℂ) * (ν i : ℂ) = a
    exact div_mul_cancel₀ _ hi'

theorem Bnd.sub {r M N : ℝ} {f g : Fn d} (hf : Bnd r f M) (hg : Bnd r g N) :
    Bnd r (f - g) (M + N) :=
  fun z hz => (norm_sub_le (f z) (g z)).trans (add_le_add (hf z hz) (hg z hz))

variable {ω ν : Frequency d} {F u p V S : Fn d} {k : ℂ} {M : ℝ}

theorem Solution.component_rf (h : Solution (lift ω) (lift ν) F u p)
    (hS : Generating (lift ω) (lift ν) u p V S k M)
    {c : Cov d} (hc : RealCov c) {v : Point d} (hv : RealPoint v) :
    RF (1/4) (component u p S c v) := by
  have hdS := rf_dir hS.reg hS.bound (by norm_num) hv
  have hdu := rf_dir h.upr h.ub (by norm_num) hv
  have hconst : RF (1/4) (fun _ : Point d => c v) := RF.const (hc v hv)
  exact (hdS.add hconst).sub ((h.ppr.mul hdu).shrink (by norm_num))

set_option maxHeartbeats 1200000 in
theorem Solution.choose_class {γ τ : ℝ} (h : Solution (lift ω) (lift ν) F u p)
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (he : ‖lift ν‖ ≤ 1) (hV : RF 2 V) (hF : Set.EqOn (dir (lift ν) V) F (strip d 2))
    (hS : Generating (lift ω) (lift ν) u p V S k M) :
    ∃ c : Cov d, RealCov c ∧ Set.EqOn (component u p S c (lift ν)) p (strip d (1/8)) := by
  let e := lift ν
  let w := lift ω
  let D := p - component u p S 0 e
  have hd : RF (1/4) D := (h.ppr.shrink (by norm_num)).sub
    (h.component_rf hS (c := 0) (by intro v _; simp) (real_lift ν))
  have hp := h.pb.shrink (by norm_num : (1/8:ℝ) ≤ 1/2)
  have hDS := (dbnd_of_bnd hS.reg.reg hS.bound (by norm_num) (σ := 1/24)
    (by norm_num) (by norm_num)).direction he
  rw [show (1/4:ℝ) - 3 * (1/24) = 1/8 by norm_num] at hDS
  have hDu := (h.du.direction he).shrink (by norm_num : (1/8:ℝ) ≤ 1/2)
  have hzero : Bnd (1/8) (fun _ : Point d => (0 : Cov d) e) 0 := by
    intro _ _
    simp
  have hb : Bnd (1/8) D (1/64 + (gradCost d (1/24) * M + 0 + (1/64)*(1/64))) :=
    hp.sub ((hDS.add hzero).sub (hp.mul hDu))
  have hnull : Set.EqOn (dir w D) 0 (strip d (1/8)) := by
    intro z hz
    have hz1 : z ∈ strip d (1/2) := mem_larger hz (by norm_num)
    have hz2 : z ∈ strip d (1/4) := mem_larger hz (by norm_num)
    have hI := h.component_rf hS (c := 0) (by intro v _; simp) (real_lift ν)
    have hV' := hF (pull_mem he (by norm_num) (h.ub.mono (by norm_num)) hz1)
    change dir (lift ω) (p - component u p S 0 (lift ν)) z = 0
    rw [dir_sub (lift ω) (h.ppr.diff hz1) (hI.diff hz2), h.second hz1,
      h.component_deriv he hV hF hS 0 (lift ν) hz2]
    unfold pull
    rw [hV', sub_self]
  have hconst := rotor_kernel hω hγ hτ (by norm_num : (0:ℝ) < 1/8)
    (hd.reg.shrink (by norm_num)) hb hnull
  have hvan : ν = 0 → modes D 0 = 0 := by
    intro hz
    have he0 : e = 0 := by
      funext i
      simp [e, lift, hz]
    have heq : D = p := by
      funext x
      simp [D, component, he0]
    rw [heq, ← mode_zero_congr (by norm_num) h.first]
    exact dir_mean_zero h.upr.reg h.ub (by norm_num) ω
  obtain ⟨c,hc,hce⟩ := choose_cov ν hd.real.zeroMode hvan
  refine ⟨c,hc,?_⟩
  intro z hz
  have heq : c (lift ν) = p z - component u p S 0 (lift ν) z :=
    hce.trans (hconst hz).symm
  rw [component_apply, heq, component_apply]
  rw [show (0 : Cov d) (lift ν) = 0 by rfl]
  ring

end KAMRotor

