import Tube39

/-! The full defect has a uniformly quadratic first jet in a tube
of radius |ε| in the gap and beat variables. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {S : Signal32 d} {Ω : Frequency d} {ρ γ δ : ℝ}

theorem cross39_bound {z : Params39} {B e : ℝ} (hz : ‖z‖ ≤ B)
    (hr : |z.2.2.2.1| ≤ e) (hi : |z.2.2.2.2| ≤ e) :
    |cross39 z| ≤ (2*B^2) * e := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hz
  have ha := hz.1.1
  have hb := hz.1.2.1
  have hm := hz.2.1
  have he := (abs_nonneg _).trans hr
  have hn := (abs_nonneg _).trans ha
  rw [cross39]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ B*(B*e) + B*(B*e) := by gcongr
    _ = _ := by ring

theorem residual39_factor (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) :
    (fun p : Frequency d × Pair25 => residual38 S Ω δ 1 (base25 p.1) p.2) =
    fun p => (detuning39 ∘ coords39 S Ω δ) p * (cross39 ∘ coords39 S Ω δ) p := by
  funext p
  simp only [residual39_eq,gap39_eq,detuning39,cross39,coords39,inputs39,
    obs39,Function.comp_apply,contrastEnergy38]

theorem tube39 (hS : S.Good ρ) (hr : 0 < ρ) (hg : 0 < γ) (D R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Frequency d) (δ : ℝ), Safe38 Ω δ γ → |δ| ≤ D →
      ∀ (ε : ℝ) (b : Frequency d) (x : Pair25), |ε| ≤ 1 → ‖x‖ ≤ R →
        |gap38 x - δ| ≤ |ε| → ‖beat38 x‖ ≤ |ε| → Small39 S Ω δ C ε b x := by
  let B := max (budget39 S ρ (ρ/2) γ D) (max (4*R^2) (8*R))
  let K := 2*B^2
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨A,hA,ha⟩ := bounded_factor39 (E:=Frequency d × Pair25) detuning39 detuning39_smooth B
  obtain ⟨J,hJ,hj⟩ := bounded_factor39 (E:=Frequency d × Pair25) cross39 cross39_smooth B
  obtain ⟨C,hC,hc⟩ := uniform39 hS hr hg D R
  refine ⟨max K (J+K*A) + C,by positivity,fun Ω δ h hd ε b x he hx ht hw => ?_⟩
  have hu := coords39_diff hS hr h hg (b,x)
  obtain ⟨h₁,h₂⟩ := coords39_bounds hS (half_pos hr) (half_lt_self hr) h hg hd b hx
  have hf := (detuning39_smooth.differentiable (by simp) _).comp (b,x) hu
  have hp := (cross39_smooth.differentiable (by simp) _).comp (b,x) hu
  rw [gap39_eq] at ht
  obtain ⟨hv,hy⟩ := product39 hf hp (ha _ _ hu h₁ h₂) (hj _ _ hu h₁ h₂) he hK ht
    (cross39_bound h₁ ((Complex.abs_re_le_norm _).trans hw) ((Complex.abs_im_le_norm _).trans hw))
  obtain ⟨hw₁,hw₂⟩ := hc _ _ h hd ε b x he hx
  have hsum := ((hf.hasFDerivAt.fun_mul hp.hasFDerivAt).const_mul ε).fun_add
    (rem39_diff hS hr h hg ε (b,x)).hasFDerivAt
  have heq := residual39_factor S Ω δ
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · rw [defect39,show residual38 S Ω δ 1 (base25 b) x = _ from congrFun heq (b,x)]
    apply (abs_add_le _ _).trans
    rw [add_mul]
    exact add_le_add (hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) hw₁
  have ht' : (fun p : Frequency d × Pair25 => defect39 S Ω δ ε p.1 p.2) =
      fun p => ε * ((detuning39 ∘ coords39 S Ω δ) p * (cross39 ∘ coords39 S Ω δ) p) +
        rem39 S Ω δ ε p.1 p.2 := by
    funext p
    exact congrArg (fun y => ε*y + rem39 S Ω δ ε p.1 p.2) (congrFun heq p)
  rw [ht',hsum.fderiv,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hw₂)
  rw [((hf.hasFDerivAt.fun_mul hp.hasFDerivAt).const_mul ε).fderiv] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end KAMDrift.MatrixNF
