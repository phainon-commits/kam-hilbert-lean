import Forced38
import Closed38

/-! Uniqueness of the observed trajectory under continuous signed
forcing, independently of the common phase coefficient. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem driven38_smooth (h l : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × Matrix38 => drivenODE38 h l p.1 p.2) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have hc (k m : Label38) : ContDiff ℝ 1 (fun p : ℝ × Matrix38 => p.2 k m) :=
    (contDiff_apply ℝ ℂ m).comp ((contDiff_apply ℝ (Label38 → ℂ) k).comp contDiff_snd)
  have hd (k : Fin 2) : ContDiff ℝ 1 (fun p : ℝ × Matrix38 => diag38 p.2 k) :=
    Complex.reCLM.contDiff.comp ((hc (k,0) (k,0)).add (hc (k,1) (k,1)))
  have ho : ContDiff ℝ 1 (fun p : ℝ × Matrix38 => ode38 h l p.2 i j) :=
    (contDiff_apply ℝ ℂ j).comp ((contDiff_apply ℝ (Label38 → ℂ) i).comp
      ((ode38_smooth h l).comp contDiff_snd))
  have ht : ContDiff ℝ 1 (fun p : ℝ × Matrix38 => symbol (gain38 p.2 p.1)) :=
    (contDiff_const (c:=Complex.I)).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul ((hd 0).add (hd 1))))
  exact ho.add (ht.mul ((hc i (crossIndex38 j)).sub (hc (crossIndex38 i) j)))

theorem driven38_unique {U V : ℝ → Matrix38} {f : ℝ → ℝ} {h l : ℝ} (hf : Continuous f)
    (hu : ∀ t, HasDerivAt U (drivenODE38 h l (f t) (U t)) t)
    (hv : ∀ t, HasDerivAt V (drivenODE38 h l (f t) (V t)) t) (h0 : U 0 = V 0) : U = V := by
  funext τ
  let R := |τ| + 1
  have hτ : τ ∈ Set.Ioo (-R) R := by
    unfold R
    exact ⟨by linarith only [neg_le_abs τ],by linarith only [le_abs_self τ]⟩
  have hz : (0:ℝ) ∈ Set.Ioo (-R) R := by
    have hr : 0 < R := by unfold R; positivity
    exact ⟨neg_lt_zero.mpr hr,hr⟩
  let S := (fun t => (f t,U t)) '' Set.Icc (-R) R ∪ (fun t => (f t,V t)) '' Set.Icc (-R) R
  have hc : IsCompact S :=
    (isCompact_Icc.image (hf.prodMk (continuous_iff_continuousAt.mpr fun t =>
      (hu t).continuousAt))).union
      (isCompact_Icc.image (hf.prodMk (continuous_iff_continuousAt.mpr fun t =>
        (hv t).continuousAt)))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (driven38_smooth h l).locallyLipschitz.locallyLipschitzOn
  refine ODE_solution_unique_of_mem_Ioo (v:=fun t => drivenODE38 h l (f t))
    (s:=fun t => Prod.mk (f t) ⁻¹' S) (K:=K) ?_ hz
    (fun t ht => ⟨hu t,Or.inl ⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩⟩)
    (fun t ht => ⟨hv t,Or.inr ⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩⟩) h0 hτ
  intro t _ x hx y hy
  simpa [Prod.edist_eq] using hK (x:=(f t,x)) hx (y:=(f t,y)) hy

end KAMDrift.MatrixNF
