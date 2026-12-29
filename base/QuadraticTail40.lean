import Tail40
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! At a maximum of the axial generator on the compact angle torus,
the pointwise homological equation gives a bound for the chosen scalar
correction. Thus even an arbitrary chain with zero initial D-row has
a genuinely quadratic total counterterm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {ρ E δ γ γ₀ h e : ℝ}

theorem Wiener40.critical {f : Frequency d → ℝ} (hf : Wiener40 ρ f E) (hr : 0 < ρ) :
    ∃ u, fderiv ℝ f u = 0 := by
  obtain ⟨S,hS,he,_⟩ := hf
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hS.val_cont hr).continuousOn
  obtain ⟨u,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
  have hm : IsLocalMax f u := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [← he,← he]
    exact hp (Set.mem_univ _)
  exact ⟨u,hm.fderiv_eq_zero⟩

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

theorem scalar_point (hh : 0 < h) (n : ℕ) :
    ∃ u, (c.P n).p u + c.ζ n*(c.Q n).p u = 0 ∧ 1/2 ≤ (c.Q n).p u := by
  obtain ⟨u,hu⟩ := (c.g n).t.critical (hh.trans (width40_lt hh (n+1)))
  have ht := (c.solve n).hc u
  rw [hu,zero_apply,sub_zero] at ht
  refine ⟨u,ht.symm,?_⟩
  have hb := (c.q n).p.bound (hh.trans (width40_lt hh n)) u
  dsimp only [centered40,axpy40,unit40] at hb
  linarith [(abs_le.mp hb).1]

theorem scalar_le (hh : 0 < h) (n : ℕ) {B : ℝ} (hP : ∀ u, |(c.P n).p u| ≤ B) :
    |c.ζ n| ≤ 2*B := by
  obtain ⟨u,hu,hq⟩ := c.scalar_point hh n
  have hb := hP u
  rw [eq_neg_of_add_eq_zero_left hu,abs_neg,abs_mul,abs_of_pos (by linarith : 0 < (c.Q n).p u)] at hb
  linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (c.ζ n))]

theorem scalar_zero (hh : 0 < h) (hp : (c.P 0).p = fun _ => 0) : c.ζ 0 = 0 := by
  have hl := c.scalar_le hh 0 (B:=0) (fun u => by simp [hp])
  simpa using hl

theorem scalar_succ (hh : 0 < h) (hg : 0 < γ) (hg₀ : 0 < γ₀) (he : 0 ≤ e)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1) (n : ℕ) :
    |c.ζ (n+1)| ≤ 128*(1+|δ|)*(toll40 γ γ₀ (h/2)*e/(128:ℝ)^n)^2 := by
  have hr := hh.trans (width40_lt hh n)
  have hs := hh.trans (width40_lt hh (n+1))
  have hstep := width40_step hh n
  have hP : Size40 (width40 h (n+1)) (axpy40 (c.P n) (c.ζ n) (c.Q n))
      (toll40 γ γ₀ (h/2)*e/(128:ℝ)^n) := by
    refine ((c.p n).axpy ((c.q n).uncenter hr) hr (c.ζ n)).relax hstep.le ?_
    have hn := budget40_nn he n
    have hl := mul_le_mul_of_nonneg_right (toll40_one hg hg₀ (sub_pos.mpr hstep)) hn
    linarith only [hn,hl,c.small n,toll40_budget hg hg₀ hh he n]
  have hnew := hP.update (c.g n) hs (budget40_half hg hg₀ hh he (abs_nonneg δ) ht n) δ
  rw [← c.stepP n] at hnew
  exact (c.scalar_le hh (n+1) (hnew.p.bound hs)).trans_eq (by ring)

theorem correction_quadratic (hh : 0 < h) (hg : 0 < γ) (hg₀ : 0 < γ₀) (he : 0 ≤ e)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1) (hp : (c.P 0).p = fun _ => 0) :
    |c.correction| ≤ 256*(1+|δ|)*(toll40 γ γ₀ (h/2)*e)^2 := by
  let C := 128*(1+|δ|)*(toll40 γ γ₀ (h/2)*e)^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hz (n : ℕ) : ‖c.ζ (n+1)‖ ≤ C/(128:ℝ)^n := by
    rw [Real.norm_eq_abs]
    refine (c.scalar_succ hh hg hg₀ he ht n).trans ?_
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_left hc (by positivity)
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num : (2:ℕ) ≠ 0))
  have hsum := majorant40_sum C
  have hn : Summable (fun n : ℕ => ‖c.ζ (n+1)‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hz
  rw [← c.residue_zero,c.residue_step,c.scalar_zero hh hp,zero_add,c.residue_tsum,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hz hsum).trans
    ((majorant40_le hc).trans_eq ?_))
  unfold C
  ring

end Chain40
end KAMDrift.MatrixNF
