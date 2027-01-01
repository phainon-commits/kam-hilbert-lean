import GapSpectrum

/-! Integer winding and channel exchange preserve the exact fixed-gap property. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Topology
open scoped InnerProductSpace

variable {d : ℕ} {Ω : Frequency d} {δ τ m ε : ℝ} {f : Frequency d → ℝ}

private theorem FixedGap41.of_normalConjugacy (H : FixedGap41 Ω τ m ε f)
    (T : Point40 d ≃ₜ Point40 d) (hT : GapChart41 T)
    (hs : ∀ z, Shell40 m (T z) ↔ Shell40 m z)
    (hc : ∀ z, Shell40 m z → ∀ t : ℝ,
      T (normalFlow41 Ω m δ t z) = normalFlow41 Ω m τ t (T z)) :
    FixedGap41 Ω δ m ε f := by
  obtain ⟨hm, U, hfst, hperiodic, hShell, hHam, hOrbit⟩ := H
  let V := T.trans U
  have hV : GapChart41 V := hT.trans ⟨hfst, hperiodic⟩
  have hVShell (z : Point40 d) : Shell40 m (V z) ↔ Shell40 m z :=
    (hShell (T z)).trans (hs z)
  refine ⟨hm, V, hV.1, hV.2, hVShell, hHam, ?_⟩
  intro z hz
  have hpreShell : Shell40 m (V.symm z) := (hVShell _).mp (by rwa [V.apply_symm_apply])
  have hpre : T (V.symm z) = U.symm z := by
    apply U.injective
    change V (V.symm z) = U (U.symm z)
    rw [V.apply_symm_apply, U.apply_symm_apply]
  have hflow : (fun t => V (normalFlow41 Ω m δ t (V.symm z))) =
      (fun t => U (normalFlow41 Ω m τ t (U.symm z))) := by
    funext t
    change U (T (normalFlow41 Ω m δ t (V.symm z))) = _
    rw [hc _ hpreShell t, hpre]
  rw [hflow]
  exact hOrbit z hz

/-- An integral winding changes the label while preserving the physical orbit. -/
theorem FixedGap41.shift (H : FixedGap41 Ω τ m ε f) (k : Mode d)
    (hk : τ = δ + 2 * mode k Ω) : FixedGap41 Ω δ m ε f := by
  refine H.of_normalConjugacy (windingLift41 k) ⟨fun _ => rfl, ?_⟩
    (windingLift41_shell k) ?_
  · intro a b hab x
    change hadPhase41 x (windingPhase41 k a) = hadPhase41 x (windingPhase41 k b)
    simp only [windingPhase41, hab]
  · intro z hz t
    exact windingLift41_conjugacy k hk H.1 hz t

private theorem gapDiag_involutive (x : Pair25) : diag41 (diag41 x) = x := by
  funext j
  fin_cases j
  · simp only [diag41_eval, Matrix.cons_val_zero]
  · simp only [diag41_eval, Matrix.cons_val_one, neg_neg]

private def gapNegLift (d : ℕ) : Point40 d ≃ₜ Point40 d where
  toFun z := (z.1, diag41 z.2)
  invFun z := (z.1, diag41 z.2)
  left_inv z := Prod.ext rfl (gapDiag_involutive z.2)
  right_inv z := Prod.ext rfl (gapDiag_involutive z.2)
  continuous_toFun := continuous_fst.prodMk (diag41.continuous.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk (diag41.continuous.comp continuous_snd)

private theorem gapNegLift_shell (z : Point40 d) : Shell40 m (gapNegLift d z) ↔ Shell40 m z := by
  rcases z with ⟨b, x⟩
  have hm : total37 (diag41 x) = total37 x := by
    simp only [total37, Fin.sum_univ_two, mass21, diag41_eval, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_neg]
  have ha : axis39 (diag41 x) = -axis39 x := by
    simp only [axis39, diag41_eval, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_right,
      Complex.neg_re, mul_neg]
  have hr : (beat38 (diag41 x)).re = (beat38 x).re := by
    simp only [beat38_real_torus, mass21, diag41_eval, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_neg]
  have hi : (beat38 (diag41 x)).im = -(beat38 x).im := by
    simp only [beat39_im, diag41_eval, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_right,
      Complex.neg_im, mul_neg]
  change Shell40 m (b, diag41 x) ↔ Shell40 m (b, x)
  simp only [Shell40, hm, ha, hr, hi, neg_eq_zero]

private theorem gapHad_diag (x : Pair25) : had40 (diag41 x) = swap41 (had40 x) := by
  funext j
  fin_cases j
  · change had40 (diag41 x) 0 = had40 x 1
    simp only [diag41_eval, had40, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
  · change had40 (diag41 x) 1 = had40 x 0
    simp only [diag41_eval, had40, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]

private theorem gapDiag_had (x : Pair25) : diag41 (had40 x) = had40 (swap41 x) := by
  apply (show Function.Injective had40 from Function.LeftInverse.injective had40_inv)
  simp only [gapHad_diag, had40_inv]

private theorem gapDiag_phase (x : Pair25) (p : Ang25 2) :
    diag41 (hadPhase41 x p) = hadPhase41 (diag41 x) ![p 1, p 0] := by
  simp only [hadPhase41, gapDiag_had, gapHad_diag]
  apply congrArg had40
  funext j
  fin_cases j <;> rfl

private theorem gapNeg_phases (δ t : ℝ) :
    ![(rot25 (phaseRate41 (-δ)) 1 t) 1, (rot25 (phaseRate41 (-δ)) 1 t) 0] =
      rot25 (phaseRate41 δ) 1 t := by
  funext j
  fin_cases j
  · rfl
  · change Circle.exp (-(-δ)/2*t) * (1 : Circle) = Circle.exp (δ/2*t) * 1
    rw [neg_neg]

private theorem gapNegLift_conjugacy (hm : 0 < m) (z : Point40 d) (hz : Shell40 m z) (t : ℝ) :
    gapNegLift d (normalFlow41 Ω m (-δ) t z) =
      normalFlow41 Ω m δ t (gapNegLift d z) := by
  rcases z with ⟨b, x⟩
  have hy : Shell40 m (b, diag41 x) := (gapNegLift_shell (b, x)).mpr hz
  have hsource := hz.free_hadPhase41 hm (-δ) t 1
  have htarget := hy.free_hadPhase41 hm δ t 1
  rw [hadPhase_one41] at hsource htarget
  refine Prod.ext rfl ?_
  change diag41 (free41 m (-δ) x t) = free41 m δ (diag41 x) t
  rw [hsource, htarget, gapDiag_phase, gapNeg_phases]

/-- Exchanging the two normal channels reverses the gap label. -/
theorem FixedGap41.neg (H : FixedGap41 Ω δ m ε f) : FixedGap41 Ω (-δ) m ε f :=
  H.of_normalConjugacy (gapNegLift d) ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
    gapNegLift_shell (gapNegLift_conjugacy H.1)

end KAMDrift.MatrixNF
