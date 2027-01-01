import GapSpectrum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The sampled orbit admits uniform approximation by finite sums of its coordinate frequencies. -/

noncomputable section

namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Set
open scoped BigOperators

private def gapWave {d : ℕ} (Ω : Frequency d) (δ : ℝ) (k : Mode d) (n : ℤ) (t : ℝ) : ℂ :=
  Circle.exp ((mode k Ω + (n : ℝ) * δ / 2) * t)

private theorem gap_mode_add {d : ℕ} (Ω : Frequency d) (k l : Mode d) :
    mode (k + l) Ω = mode k Ω + mode l Ω := by
  simp [mode, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

private theorem gap_mode_neg {d : ℕ} (Ω : Frequency d) (k : Mode d) :
    mode (-k) Ω = -mode k Ω := by
  simp [mode, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

private theorem gap_wave_add {d : ℕ} (Ω : Frequency d) (δ : ℝ) (k l : Mode d)
    (n m : ℤ) (t : ℝ) : gapWave Ω δ (k + l) (n + m) t =
      gapWave Ω δ k n t * gapWave Ω δ l m t := by
  have he : (mode (k + l) Ω + ((n + m : ℤ) : ℝ) * δ / 2) * t =
      (mode k Ω + (n : ℝ) * δ / 2) * t + (mode l Ω + (m : ℝ) * δ / 2) * t := by
    rw [gap_mode_add, Int.cast_add]
    ring
  unfold gapWave
  rw [he, Circle.exp_add, Circle.coe_mul]

private theorem gap_wave_star {d : ℕ} (Ω : Frequency d) (δ : ℝ) (k : Mode d)
    (n : ℤ) (t : ℝ) : star (gapWave Ω δ k n t) = gapWave Ω δ (-k) (-n) t := by
  have he : (mode (-k) Ω + ((-n : ℤ) : ℝ) * δ / 2) * t =
      -((mode k Ω + (n : ℝ) * δ / 2) * t) := by
    rw [gap_mode_neg, Int.cast_neg]
    ring
  unfold gapWave
  rw [he, Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.star_def]

private def GapPolynomial {d : ℕ} (Ω : Frequency d) (δ : ℝ) (F : C(Ang25 d × Ang25 2, ℂ)) : Prop :=
  ∃ (ι : Type) (hι : Fintype ι) (k : ι → Mode d) (n : ι → ℤ) (c : ι → ℂ),
    ∀ t : ℝ, (∑ i ∈ @Finset.univ ι hι, c i * gapWave Ω δ (k i) (n i) t) = F (gapSample41 Ω δ t)

private theorem gap_one_term {d : ℕ} (Ω : Frequency d) (δ : ℝ)
    (F : C(Ang25 d × Ang25 2, ℂ)) (k : Mode d) (n : ℤ) (c : ℂ)
    (h : ∀ t, F (gapSample41 Ω δ t) = c * gapWave Ω δ k n t) : GapPolynomial Ω δ F := by
  refine ⟨Unit, inferInstance, fun _ => k, fun _ => n, fun _ => c, ?_⟩
  intro t
  simpa using (h t).symm

private theorem gap_constant {d : ℕ} (Ω : Frequency d) (δ : ℝ)
    (F : C(Ang25 d × Ang25 2, ℂ)) (c : ℂ)
    (h : ∀ t, F (gapSample41 Ω δ t) = c) : GapPolynomial Ω δ F := by
  apply gap_one_term Ω δ F 0 0 c
  intro t
  rw [h t]
  simp [gapWave, mode]

private def gapPolynomials {d : ℕ} (Ω : Frequency d) (δ : ℝ) :
    StarSubalgebra ℂ C(Ang25 d × Ang25 2, ℂ) where
  carrier := {F | GapPolynomial Ω δ F}
  zero_mem' := gap_constant Ω δ 0 0 (fun _ => rfl)
  one_mem' := gap_constant Ω δ 1 1 (fun _ => rfl)
  algebraMap_mem' c := gap_constant Ω δ _ c (fun t => by
    simp [ContinuousMap.algebraMap_apply, smul_eq_mul])
  add_mem' := by
    intro F G hF hG
    change GapPolynomial Ω δ F at hF
    change GapPolynomial Ω δ G at hG
    change GapPolynomial Ω δ (F + G)
    obtain ⟨ι, I, k, n, c, h⟩ := hF
    obtain ⟨κ, J, l, m, b, h'⟩ := hG
    let _ := I
    let _ := J
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim k l, Sum.elim n m, Sum.elim c b, ?_⟩
    intro t
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ContinuousMap.add_apply, h t, h' t]
  mul_mem' := by
    intro F G hF hG
    change GapPolynomial Ω δ F at hF
    change GapPolynomial Ω δ G at hG
    change GapPolynomial Ω δ (F * G)
    obtain ⟨ι, I, k, n, c, h⟩ := hF
    obtain ⟨κ, J, l, m, b, h'⟩ := hG
    let _ := I
    let _ := J
    refine ⟨ι × κ, inferInstance, fun p => k p.1 + l p.2, fun p => n p.1 + m p.2,
      fun p => c p.1 * b p.2, ?_⟩
    intro t
    rw [Fintype.sum_prod_type, ContinuousMap.mul_apply, ← h t, ← h' t, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [gap_wave_add]
    ring
  star_mem' := by
    intro F hF
    change GapPolynomial Ω δ F at hF
    change GapPolynomial Ω δ (star F)
    obtain ⟨ι, I, k, n, c, h⟩ := hF
    refine ⟨ι, I, fun i => -k i, fun i => -n i, fun i => star (c i), ?_⟩
    intro t
    rw [ContinuousMap.star_apply, ← h t, star_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [star_mul, gap_wave_star, mul_comm]

private def gapBaseCoord {d : ℕ} (j : Fin d) : C(Ang25 d × Ang25 2, ℂ) :=
  ⟨fun p => (p.1 j : ℂ), continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)⟩

private def gapPhaseCoord (d : ℕ) (j : Fin 2) : C(Ang25 d × Ang25 2, ℂ) :=
  ⟨fun p => (p.2 j : ℂ), continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)⟩

private theorem gap_mode_single {d : ℕ} (Ω : Frequency d) (j : Fin d) :
    mode (Pi.single j (1 : ℤ)) Ω = Ω j := by
  classical
  unfold mode
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem gap_base_mem {d : ℕ} (Ω : Frequency d) (δ : ℝ) (j : Fin d) :
    gapBaseCoord j ∈ gapPolynomials Ω δ := by
  change GapPolynomial Ω δ (gapBaseCoord j)
  apply gap_one_term Ω δ (gapBaseCoord j) (Pi.single j 1) 0 1
  intro t
  change (Circle.exp ((angle41 Ω 0 t) j) : ℂ) = 1 * gapWave Ω δ (Pi.single j 1) 0 t
  simp [gapWave, gap_mode_single, angle41, smul_eq_mul, mul_comm]

private theorem gap_phase_mem {d : ℕ} (Ω : Frequency d) (δ : ℝ) (j : Fin 2) :
    gapPhaseCoord d j ∈ gapPolynomials Ω δ := by
  have hindex : ∃ n : ℤ, phaseRate41 δ j = (n : ℝ) * δ / 2 := by
    fin_cases j
    · refine ⟨-1, ?_⟩
      change -δ / 2 = ((-1 : ℤ) : ℝ) * δ / 2
      norm_num
    · refine ⟨1, ?_⟩
      change δ / 2 = ((1 : ℤ) : ℝ) * δ / 2
      norm_num
  obtain ⟨n, hn⟩ := hindex
  change GapPolynomial Ω δ (gapPhaseCoord d j)
  apply gap_one_term Ω δ (gapPhaseCoord d j) 0 n 1
  intro t
  change ((rot25 (phaseRate41 δ) 1 t j : Circle) : ℂ) = 1 * gapWave Ω δ 0 n t
  simp [rot25, hn, gapWave, mode]

private theorem gap_polynomials_separate {d : ℕ} (Ω : Frequency d) (δ : ℝ) :
    (gapPolynomials Ω δ).SeparatesPoints := by
  classical
  intro x y hxy
  by_cases hbase : x.1 = y.1
  · have hphase : x.2 ≠ y.2 := fun he => hxy (Prod.ext hbase he)
    have hcoord : ∃ j, x.2 j ≠ y.2 j := by
      by_contra h
      exact hphase (funext fun j => not_ne_iff.mp (fun hn => h ⟨j, hn⟩))
    obtain ⟨j, hj⟩ := hcoord
    exact ⟨gapPhaseCoord d j, ⟨gapPhaseCoord d j, gap_phase_mem Ω δ j, rfl⟩,
      fun he => hj (Subtype.ext he)⟩
  · have hcoord : ∃ j, x.1 j ≠ y.1 j := by
      by_contra h
      exact hbase (funext fun j => not_ne_iff.mp (fun hn => h ⟨j, hn⟩))
    obtain ⟨j, hj⟩ := hcoord
    exact ⟨gapBaseCoord j, ⟨gapBaseCoord j, gap_base_mem Ω δ j, rfl⟩,
      fun he => hj (Subtype.ext he)⟩

/-- A continuous complex observable of the orbit can be uniformly approximated by
a finite sum of the frequencies generated by the base and the half-gap. -/
theorem gap_sample_approx {d : ℕ} (Ω : Frequency d) (δ : ℝ) (F : C(Ang25 d × Ang25 2, ℂ)) :
    ∃ (ι : Type) (hι : Fintype ι) (k : ι → Mode d) (n : ι → ℤ) (c : ι → ℂ),
      ∀ t : ℝ, ‖(∑ i ∈ @Finset.univ ι hι,
        c i * (Circle.exp ((mode (k i) Ω + (n i : ℝ) * δ / 2) * t) : ℂ)) -
          F (gapSample41 Ω δ t)‖ < 1 := by
  let A := gapPolynomials Ω δ
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
      (gap_polynomials_separate Ω δ)
  have hclosed : F ∈ closure (A : Set C(Ang25 d × Ang25 2, ℂ)) := by
    change F ∈ A.topologicalClosure
    simp [htop]
  obtain ⟨G, hG, hd⟩ := Metric.mem_closure_iff.mp hclosed 1 zero_lt_one
  change GapPolynomial Ω δ G at hG
  obtain ⟨ι, I, k, n, c, h⟩ := hG
  refine ⟨ι, I, k, n, c, ?_⟩
  intro t
  change ‖(∑ i ∈ @Finset.univ ι I, c i * gapWave Ω δ (k i) (n i) t) -
      F (gapSample41 Ω δ t)‖ < 1
  rw [h t, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := G) (g := F) _).trans_lt
    (by rwa [dist_comm])

end KAMDrift.MatrixNF
