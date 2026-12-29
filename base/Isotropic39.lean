import Thick39

/-! The scalar energy defect is even smaller near the isotropic
Gram matrix. No matching cubic estimate for the force is asserted. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Metric

def center39 (z : Params39) : Params39 := (z.1,z.2.1,0,0,0)

theorem center39_zero (ε : ℝ) (z : Params39) : error39 (ε,center39 z) = 0 := by
  simp [error39,center39,effect39,moved39,turnD39,turnI39,work39]

theorem center39_estimate (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (z : Params39), |t| ≤ 1 → ‖z‖ ≤ R →
      |error39 (t,z)| ≤ C*t^2 * ‖z-center39 z‖ := by
  obtain ⟨C,hC,h⟩ := bounded_jet39 (max R 1)
  refine ⟨C,hC,fun t z ht hz => ?_⟩
  let f : Params39 → ℝ := fun p => error39 (t,p)
  have hf (p : Params39) : HasFDerivAt f
      ((fderiv ℝ error39 (t,p)).comp ((0 : Params39 →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ Params39))) p :=
    (error39_smooth.differentiable (by simp) _).hasFDerivAt.comp p
      ((hasFDerivAt_const (𝕜:=ℝ) t p).prodMk (hasFDerivAt_id _))
  have hb (p : Params39) (hp : p ∈ closedBall (0 : Params39) R) :
      ‖fderiv ℝ f p‖ ≤ C*t^2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    rw [(hf p).fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      zero_apply,ContinuousLinearMap.id_apply,Real.norm_eq_abs]
    exact (h t p ht ((show ‖p‖ ≤ R by simpa using hp).trans (le_max_left _ _))).2 v
      (hv.le.trans (le_max_right _ _))
  have hc : center39 z ∈ closedBall (0 : Params39) R := by
    have hr := (norm_nonneg _).trans hz
    simp only [Prod.norm_def,max_le_iff] at hz
    simp only [center39,mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero,max_le_iff]
    exact ⟨hz.1,hz.2.1,hr,hr,hr⟩
  have ha := (convex_closedBall (0 : Params39) R).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (hf p).differentiableAt) hb hc (show z ∈ closedBall (0 : Params39) R by simpa)
  simpa only [f,center39_zero,sub_zero,Real.norm_eq_abs] using ha

theorem cubic39 {d : ℕ} {S : Signal32 d} {ρ γ : ℝ}
    (hS : S.Good ρ) (hr : 0 < ρ) (hg : 0 < γ) (D R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Frequency d) (δ : ℝ), Safe38 Ω δ γ → |δ| ≤ D →
      ∀ (ε : ℝ) (b : Frequency d) (x : Pair25), |ε| ≤ 1 → ‖x‖ ≤ R →
        |gap38 x - δ| ≤ |ε| → ‖beat38 x‖ ≤ |ε| → |axis39 x| ≤ |ε| →
        |defect39 S Ω δ ε b x| ≤ C * |ε|^3 := by
  let B := max (budget39 S ρ (ρ/2) γ D) (max (4*R^2) (8*R))
  obtain ⟨C,hC,hc⟩ := center39_estimate B
  refine ⟨2*B^2+C,by positivity,fun Ω δ h hd ε b x he hx ht hw hy => ?_⟩
  let z := coords39 S Ω δ (b,x)
  have hz : ‖z‖ ≤ B := (coords39_bounds hS (half_pos hr) (half_lt_self hr) h hg hd b hx).1
  have ha := (Complex.abs_re_le_norm _).trans hw
  have hb := (Complex.abs_im_le_norm _).trans hw
  have h₁ : ‖z-center39 z‖ ≤ |ε| := by
    simp only [center39,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      sub_zero,max_le_iff,Real.norm_eq_abs]
    exact ⟨abs_nonneg _,abs_nonneg _,hy,ha,hb⟩
  have h₂ : |alpha39 S Ω δ b * (total37 x * (beat38 x).im) -
      beta39 S Ω δ b * contrastEnergy38 x| ≤ 2*B^2 * |ε| :=
    cross39_bound hz ha hb
  rw [defect39,residual39_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left
      (mul_le_mul ht h₂ (abs_nonneg _) (abs_nonneg ε)) (abs_nonneg ε)).trans_eq (by ring)
  exact (hc ε z he hz).trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C*ε^2)).trans_eq
    (by rw [← sq_abs]; ring))

end KAMDrift.MatrixNF
