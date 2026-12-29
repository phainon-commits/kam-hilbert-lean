import Seed41

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
open Filter Topology
open scoped InnerProductSpace ContDiff

theorem symp41_ext {u v : Pair25}
    (h : ∀ y, pairing21 ((-Complex.I) • u) y = pairing21 ((-Complex.I) • v) y) : u = v := by
  have he (y) : pairing21 ((-Complex.I) • (u-v)) y = 0 := by
    simp only [smul_sub,pairing21_apply,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib]
    simpa only [pairing21_apply,sub_eq_zero] using h y
  have hz := he ((-Complex.I) • (u-v))
  rw [pairing21_apply,Fin.sum_univ_two,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hz
  have hq : (-Complex.I) • (u-v) = 0 := by
    funext j
    change ((-Complex.I) • (u-v)) j = 0
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact le_antisymm (by linarith [sq_nonneg ‖((-Complex.I) • (u-v)) 1‖]) (sq_nonneg _)
    · exact le_antisymm (by linarith [sq_nonneg ‖((-Complex.I) • (u-v)) 0‖]) (sq_nonneg _)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hq).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))

theorem fibre41_deriv {T : Point40 d → Pair25} {b : Frequency d} {x : Pair25}
    (ht : DifferentiableAt ℝ T (b,x)) (v : Pair25) :
    fderiv ℝ T (b,x) (0,v) = fderiv ℝ (fun y => T (b,y)) x v := by
  have hu := (hasFDerivAt_const (𝕜:=ℝ) b x).prodMk (hasFDerivAt_id x)
  have hc := (ht.hasFDerivAt.comp x hu).fderiv
  change _ = fderiv ℝ (T ∘ Prod.mk b) x v
  rw [hc]
  rfl

end KAMDrift.MatrixNF
