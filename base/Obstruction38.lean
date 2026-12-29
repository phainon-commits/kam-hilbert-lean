import Relative
import Flat38

/-! Isolate the alternating part of the exact v37 defect. The part linear
in the imaginary chord is an unperturbed time derivative. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate

theorem gap38_value (x y : V) :
    gap38 ![x,y] = Real.sqrt 2 * (‖x‖^2 + ‖y‖^2) - 2*(2+Real.sqrt 2)*⟪x,y⟫_ℝ := by
  change gap21 (mass21 (merge21 ![x,y])) = _
  rw [gap21_eq]
  norm_num [merge21,mass21,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem beat38_im (x y : V) : (beat38 ![x,y]).im = -2 * (⟪x,y⟫_ℂ).im := by
  have hs (u : V) : (⟪u,u⟫_ℂ).im = 0 := by
    have he : conj ⟪u,u⟫_ℂ = ⟪u,u⟫_ℂ := inner_conj_symm _ _
    have hh := congrArg Complex.im he
    rw [Complex.conj_im] at hh
    linarith
  simp only [beat38,merge21,Matrix.cons_val_zero,Matrix.cons_val_one,inner_add_left,
    inner_sub_right,Complex.add_im,Complex.sub_im,hs]
  have he : ⟪y,x⟫_ℂ = conj ⟪x,y⟫_ℂ := (inner_conj_symm _ _).symm
  rw [he,Complex.conj_im]
  ring

def alternating38 (x : Pair25) : ℝ := -gap38 x * (beat38 x).im / 4

theorem defect38_split {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x y : V) :
    defect37 z w x y - (conj z*w).im * alternating38 ![x,y] =
      (2+Real.sqrt 2)/2 * (delta37 z w x y)^2 +
      gap38 ![x,y] / 4 * ‖w-z‖^2 * ⟪x,y⟫_ℝ := by
  have hn : ‖w-z‖^2 = 2-2*(conj z*w).re := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hz,hw,mul_comm w]
    ring
  rw [← defect37_expansion hz hw,alternating38,beat38_im,hn,gap38_value,
    linearDefect37,delta37,real_complex22,Complex.mul_re (conj z*w-1),
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

variable {d : ℕ} {ω : Frequency d} {Φ : Time25 d} {δ γ ρ : ℝ} {S : Signal32 d}

theorem Closes38.alternating (H : Closes38 ω Φ) (p : State25 d) (t : ℝ) :
    HasDerivAt (fun s => (beat38 (Φ s p).2).re/4) (alternating38 (Φ t p).2) t := by
  convert! (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (H.deriv t p)).div_const 4 using 1
  simp [alternating38,H.gap,symbol]

def skewBeat38 (x : Pair25) : ℂ := (symbol (gap38 x)/4) * beat38 x

theorem skewBeat38_re (x : Pair25) : (skewBeat38 x).re = alternating38 x := by
  simp [skewBeat38,symbol,alternating38,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem Closes38.skew (H : Closes38 ω Φ) (hS : S.Good ρ) (hr : 0 < ρ)
    (h : Safe38 ω δ γ) (hg : 0 < γ) (n : ℕ) (p : State25 d) (t : ℝ) :
    HasDerivAt (fun s => S.pair38 ω δ (gap38 (Φ s p).2) n (Φ s p).1 (skewBeat38 (Φ s p).2))
      (S.val (Φ t p).1 * alternating38 (Φ t p).2 -
        S.error38 ω δ (gap38 (Φ t p).2) n (Φ t p).1 (skewBeat38 (Φ t p).2)) t := by
  have hw : HasDerivAt (fun s => skewBeat38 (Φ s p).2)
      (symbol (gap38 p.2) * skewBeat38 (Φ t p).2) t := by
    simp only [skewBeat38,H.gap]
    convert! (H.deriv t p).const_mul (symbol (gap38 p.2)/4) using 1
    ring
  rcases p with ⟨a,x⟩
  obtain ⟨b,rfl⟩ := baseCircle19_surj d a
  have hb (s : ℝ) : (Φ s (baseCircle19 b,x)).1 = base25 (b+s • ω) :=
    (H.base _ _).trans (rotate_base20 _ _ _)
  simp only [H.gap,hb,← skewBeat38_re]
  exact Signal32.pair38_deriv hS h hg hr b t hw n

end KAMDrift.MatrixNF
