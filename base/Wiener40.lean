import WienerSum40

/-! Multiplication does not lose strip width.  Resolve each sine product into two
cosines, charging half the product weight to each, then sum twice. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ σ B C : ℝ} {f g : Frequency d → ℝ}

theorem Wiener40.congr (hf : Wiener40 ρ f B) (he : ∀ b, f b = g b) :
    Wiener40 ρ g B := (funext he : f = g) ▸ hf

private theorem stripWeight40_add (k l : Mode d) (hr : 0 < ρ) :
    stripWeight ρ (k + l) ≤ stripWeight ρ k * stripWeight ρ l := by
  unfold stripWeight
  rw [← Real.exp_add,← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hr.le
  unfold length₁
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp only [Pi.add_apply,Int.cast_add]
  exact abs_add_le _ _

private theorem stripWeight40_sub (k l : Mode d) (hr : 0 < ρ) :
    stripWeight ρ (k - l) ≤ stripWeight ρ k * stripWeight ρ l := by
  unfold stripWeight
  rw [← Real.exp_add,← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hr.le
  unfold length₁
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp only [Pi.sub_apply,Int.cast_sub]
  exact abs_sub _ _

theorem wiener40_sin_mul (k l : Mode d) (u v s t : ℝ) (hr : 0 < ρ) :
    Wiener40 ρ (fun b => u * Real.sin (mode k b + s) * (v * Real.sin (mode l b + t)))
      (|u| * stripWeight ρ k * (|v| * stripWeight ρ l)) := by
  have h := (wiener40_cos ρ (u*v/2) (s-t) (k-l)).sub
    (wiener40_cos ρ (u*v/2) (s+t) (k+l)) hr
  refine (h.mono ?_).congr ?_
  · refine (add_le_add (mul_le_mul_of_nonneg_left (stripWeight40_sub k l hr)
        (abs_nonneg (u*v/2))) (mul_le_mul_of_nonneg_left (stripWeight40_add k l hr)
        (abs_nonneg (u*v/2)))).trans ?_
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact le_of_eq (by ring)
  · intro b
    have h1 : mode (k-l) b + (s-t) = (mode k b + s) - (mode l b + t) := by
      simp [mode,sub_mul,Finset.sum_sub_distrib]
      ring
    have h2 : mode (k+l) b + (s+t) = (mode k b + s) + (mode l b + t) := by
      simp [mode,add_mul,Finset.sum_add_distrib]
      ring
    simp only [h1,h2,Real.cos_sub,Real.cos_add]
    ring

theorem Wiener40.mul (hf : Wiener40 ρ f B) (hg : Wiener40 ρ g C) (hr : 0 < ρ) :
    Wiener40 ρ (fun b => f b * g b) (B * C) := by
  obtain ⟨S,hS,eS,cS⟩ := hf
  obtain ⟨T,hT,eT,cT⟩ := hg
  let w (U : Signal32 d) (i : ℕ) := |U.u i| * stripWeight ρ (U.k i)
  have hw (i j : ℕ) :
      Wiener40 ρ (fun b => S.wave i (base25 b) * T.wave j (base25 b)) (w S i * w T j) := by
    simp only [Signal32.wave_base]
    exact wiener40_sin_mul _ _ _ _ _ _ hr
  have hi (i : ℕ) : Wiener40 ρ (fun b => S.wave i (base25 b) * g b) (w S i * T.cost ρ) := by
    have hs : Summable (fun j => w S i * w T j) := hT.weighted.summable.mul_left _
    have h := Wiener40.tsum (hw i) hs hr
    simp only [tsum_mul_left] at h
    exact h.congr fun b => congrArg (S.wave i (base25 b) * ·) (eT b)
  have hs : Summable (fun i => w S i * T.cost ρ) := hS.weighted.summable.mul_right _
  have h := Wiener40.tsum hi hs hr
  simp only [tsum_mul_right] at h
  refine (h.mono (mul_le_mul cS cT (T.cost_nonneg _) ((S.cost_nonneg _).trans cS))).congr ?_
  exact fun b => congrArg (· * g b) (eS b)

theorem Wiener40.pow (hf : Wiener40 ρ f B) (n : ℕ) (hr : 0 < ρ) :
    Wiener40 ρ (fun b => f b ^ n) (B ^ n) := by
  induction n with
  | zero => simpa using wiener40_const d ρ 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf hr

end KAMDrift.MatrixNF
