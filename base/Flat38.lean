import Equation38
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff
variable {d : ℕ} {x : Pair25}

theorem merge38_smooth (j : Fin 2) :
    ContDiff ℝ ω (fun x : Pair25 => merge21 x j) := by
  fin_cases j
  · exact (contDiff_apply ℝ V 0).add (contDiff_apply ℝ V 1)
  · exact (contDiff_apply ℝ V 0).sub (contDiff_apply ℝ V 1)

theorem beat38_smooth : ContDiff ℝ ω beat38 :=
  (merge38_smooth 0).inner ℂ (merge38_smooth 1)

theorem gap38_smooth : ContDiff ℝ ω gap38 := by
  unfold gap38 root21 mix20 mass21
  exact (ContDiff.sum fun j _ => contDiff_const.mul ((merge38_smooth j).norm_sq ℂ)).sub
    (ContDiff.sum fun j _ => contDiff_const.mul ((merge38_smooth j).norm_sq ℂ))

theorem probe38_smooth (S : Signal32 d) (j : ℝ) (p : Ang25 d) :
    ContDiff ℝ ω (fun y => S.probe38 j p (beat38 y)) :=
  (contDiff_const.mul (Complex.reCLM.contDiff.comp beat38_smooth)).sub
    (contDiff_const.mul (Complex.imCLM.contDiff.comp beat38_smooth))

theorem anti38_smooth (S : Signal32 d) (j : ℝ) (p : Ang25 d) :
    ContDiff ℝ ω (fun y => S.anti38 j p (beat38 y)) :=
  (contDiff_const.mul (Complex.reCLM.contDiff.comp beat38_smooth)).add
    (contDiff_const.mul (Complex.imCLM.contDiff.comp beat38_smooth))

variable (S : Signal32 d) (Ω : Frequency d) (δ : ℝ) (n : ℕ) (p : Ang25 d)

theorem generator38_smooth : ContDiff ℝ ω (generator38 S Ω δ n p) := by
  have h (j : ℝ) : ContDiff ℝ ω (fun y => S.poly38 Ω δ j (gap38 y) n p (beat38 y)) :=
    ContDiff.sum fun r _ =>
      (((contDiff_const.mul (gap38_smooth.sub contDiff_const))).pow r).mul
        (anti38_smooth (S.div38 Ω δ j (r+1)) j p)
  exact total37_analytic.mul (((h 1).add (h (-1))).div_const 2)

theorem tail38_flat (j : ℝ) (hx : gap38 x = δ) (hw : beat38 x = 0) :
    HasFDerivAt (fun y => S.tail38 Ω δ j (gap38 y) (n+1) p (beat38 y)) (0 : Pair25 →L[ℝ] ℝ) x := by
  have h : ContDiff ℝ ω (fun y => (-j*(gap38 y-δ))^(n+1)) :=
    (contDiff_const.mul (gap38_smooth.sub contDiff_const)).pow _
  have hp := probe38_smooth (S.div38 Ω δ j (n+1)) j p
  have hd := ((h.differentiable (by simp) x).hasFDerivAt).mul
    ((hp.differentiable (by simp) x).hasFDerivAt)
  simp only [hx,hw,sub_self,mul_zero,zero_pow (Nat.succ_ne_zero n),
    Signal32.probe38,Complex.zero_re,Complex.zero_im,zero_smul,add_zero] at hd
  exact hd

theorem residual38_flat (hx : gap38 x = δ) (hw : beat38 x = 0) :
    residual38 S Ω δ (n+1) p x = 0 ∧
    HasFDerivAt (residual38 S Ω δ (n+1) p) (0 : Pair25 →L[ℝ] ℝ) x := by
  have hu : S.error38 Ω δ (gap38 x) (n+1) p (beat38 x) = 0 := by
    simp [Signal32.error38,Signal32.tail38,hx]
  have he : HasFDerivAt (fun y => S.error38 Ω δ (gap38 y) (n+1) p (beat38 y))
      (0 : Pair25 →L[ℝ] ℝ) x := by
    simpa only [Signal32.error38,add_zero,smul_zero,div_eq_mul_inv,Pi.add_apply] using!
      (((tail38_flat S Ω δ n p 1 hx hw).add (tail38_flat S Ω δ n p (-1) hx hw)).mul_const
        (2:ℝ)⁻¹)
  refine ⟨by rw [residual38,hu,mul_zero],?_⟩
  have hm := (hasFDerivAt_total37 x).mul he
  simpa only [hu,smul_zero,zero_smul,add_zero] using! hm

theorem cancelled38 (hx : gap38 x = δ) (hw : beat38 x = 0) :
    HasFDerivAt (fun y => source38 S p y - residual38 S Ω δ (n+1) p y)
      (S.val p • pairing21 ((-Complex.I) • contrastField38 x)) x := by
  have h := ((contrastHamilton38 x).const_mul (S.val p)).sub
    (residual38_flat S Ω δ n p hx hw).2
  simpa only [sub_zero] using! h

end KAMDrift.MatrixNF
