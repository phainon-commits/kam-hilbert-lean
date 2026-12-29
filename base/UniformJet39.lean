import Uniform39
noncomputable section
namespace KAMDrift.MatrixNF
open scoped ContDiff

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def jet39 (H : ℝ × Z → ℝ) (p : ℝ × Z × Z) := fderiv ℝ H (p.1,p.2.1) (0,p.2.2)

theorem jet39_analytic {H : ℝ × Z → ℝ} (h : ContDiff ℝ ω H) :
    ContDiff ℝ ω (jet39 H) :=
  ((h.fderiv_right (m:=ω) (by simp)).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

theorem jet39_zero {H : ℝ × Z → ℝ} (h : ContDiff ℝ ω H)
    (h0 : ∀ z, H (0,z) = 0) (z v : Z) : jet39 H (0,z,v) = 0 := by
  have hs : HasDerivAt (fun t : ℝ => ((0:ℝ),z+t • v)) (0,v) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hp : HasDerivAt (fun t : ℝ => H (0,z+t • v)) (jet39 H (0,z,v)) 0 :=
    (h.differentiable (by simp) (0,z)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
  exact hp.unique (by simp only [h0]; exact hasDerivAt_const _ _)

set_option maxHeartbeats 600000 in
theorem jet39_vanish {H : ℝ × Z → ℝ} (h : ContDiff ℝ ω H)
    (h1 : ∀ z, HasDerivAt (fun t => H (t,z)) 0 0) (z v : Z) :
    HasDerivAt (fun t => jet39 H (t,z,v)) 0 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t,z)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hd := (h.fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have ha := ((hd (0,z)).hasFDerivAt.comp_hasDerivAt 0 ht).clm_apply
    (hasDerivAt_const (0:ℝ) ((0:ℝ),v))
  have he (y : Z) : fderiv ℝ H (0,y) (1,0) = 0 :=
    ((h.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ y))).unique (h1 y)
  have hs : HasDerivAt (fun t : ℝ => ((0:ℝ),z+t • v)) (0,v) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hb : HasDerivAt (fun t : ℝ => fderiv ℝ H (0,z+t • v) (1,0))
      (fderiv ℝ (fderiv ℝ H) (0,z) (0,v) (1,0)) 0 := by
    have hw := ((hd (0,z)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)).clm_apply
      (hasDerivAt_const (0:ℝ) ((1:ℝ),(0:Z)))
    simpa only [map_zero,add_zero,Function.comp_def] using hw
  have hz := hb.unique (show HasDerivAt (fun t : ℝ => fderiv ℝ H (0,z+t • v) (1,0)) 0 0 by
    simp only [he]; exact hasDerivAt_const _ _)
  have hh : fderiv ℝ (fderiv ℝ H) (0,z) (1,0) (0,v) = 0 :=
    (h.contDiffAt.isSymmSndFDerivAt_of_omega (1,0) (0,v)).trans hz
  rw [map_zero,add_zero,hh] at ha
  exact ha

end KAMDrift.MatrixNF
