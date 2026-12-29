import AxisLip40
import AxisProduct40

/-! Closure under finite composition of differentiable maps with
Lipschitz derivative on bounded balls, applied to every partial product. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric
open scoped ContDiff

def JetLip40 (F : Pair25 → Pair25) : Prop :=
  Differentiable ℝ F ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x y : Pair25), ‖x‖ ≤ B → ‖y‖ ≤ B →
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ C * ‖x-y‖

namespace JetLip40
variable {F G : Pair25 → Pair25}

theorem linear (L : Pair25 →L[ℝ] Pair25) : JetLip40 L := by
  refine ⟨L.differentiable,fun _ _ => ⟨0,le_rfl,fun x y _ _ => ?_⟩⟩
  simp only [L.hasFDerivAt.fderiv,sub_self,norm_zero,zero_mul,le_refl]

theorem bounded (h : JetLip40 F) (B : ℝ) (hb : 0 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧
    (∀ x, ‖x‖ ≤ B → ‖fderiv ℝ F x‖ ≤ K) ∧
    ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → ‖F x-F y‖ ≤ K*‖x-y‖ := by
  obtain ⟨C,hc,hC⟩ := h.2 B hb
  let K := C*B + ‖fderiv ℝ F 0‖
  have hd (x : Pair25) (hx : ‖x‖ ≤ B) : ‖fderiv ℝ F x‖ ≤ K := by
    have ht := hC x 0 hx (by simpa only [norm_zero] using hb)
    rw [sub_zero] at ht
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add_left (ht.trans (mul_le_mul_of_nonneg_left hx hc)) _)
  refine ⟨K,by unfold K; positivity,hd,fun x y hx hy => ?_⟩
  refine (convex_closedBall (0:Pair25) B).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.1 z) ?_ ?_ ?_
  · intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact hd z hz
  · rwa [mem_closedBall,dist_zero_right]
  · rwa [mem_closedBall,dist_zero_right]

theorem comp (hf : JetLip40 F) (hg : JetLip40 G) : JetLip40 (F ∘ G) := by
  refine ⟨hf.1.comp hg.1,fun B hb => ?_⟩
  obtain ⟨K,hk,hK,hG⟩ := hg.bounded B hb
  let R := K*B + ‖G 0‖
  have hr : 0 ≤ R := by unfold R; positivity
  have hR (x : Pair25) (hx : ‖x‖ ≤ B) : ‖G x‖ ≤ R := by
    have h := hG x 0 hx (by simpa only [norm_zero] using hb)
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add_left (h.trans (mul_le_mul_of_nonneg_left hx hk)) _)
  obtain ⟨L,hl,hL,_⟩ := hf.bounded R hr
  obtain ⟨C,hc,hC⟩ := hf.2 R hr
  obtain ⟨D,hd,hD⟩ := hg.2 B hb
  refine ⟨C*K*K + L*D,by positivity,fun x y hx hy => ?_⟩
  rw [fderiv_comp _ (hf.1 _) (hg.1 x),fderiv_comp _ (hf.1 _) (hg.1 y)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((fderiv ℝ F (G y)).comp (fderiv ℝ G x)) _).trans ?_
  rw [← ContinuousLinearMap.sub_comp,← ContinuousLinearMap.comp_sub]
  refine (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_
  have he := (hC _ _ (hR _ hx) (hR _ hy)).trans (mul_le_mul_of_nonneg_left (hG _ _ hx hy) hc)
  exact (add_le_add (mul_le_mul he (hK _ hx) (norm_nonneg _) (by positivity))
    (mul_le_mul (hL _ (hR _ hy)) (hD _ _ hx hy) (norm_nonneg _) hl)).trans_eq (by ring)

theorem twist (r : ℝ) : JetLip40 (twist39 r) := by
  refine ⟨(atom40_smooth 1 r).differentiable (by simp),fun B hb => ?_⟩
  exact ⟨8*|r| *B*(3 + 8*|r| *B^2),by positivity,fun _ _ hx hy => twist39_deriv_lip40 r hx hy⟩

theorem atom (j : Fin 3) (r : ℝ) : JetLip40 (atom40 j r) := by
  fin_cases j
  · have h := linear (basis39L.restrictScalars ℝ)
    exact h.comp ((twist r).comp h)
  · exact twist r
  · have h := linear (had40L.restrictScalars ℝ)
    exact h.comp ((twist r).comp h)

theorem front (T : Sequence40) (n : ℕ) : JetLip40 (T.front n) := by
  induction n with
  | zero => exact linear (ContinuousLinearMap.id ℝ Pair25)
  | succ n h => exact (atom _ _).comp h

end JetLip40
end KAMDrift.MatrixNF
