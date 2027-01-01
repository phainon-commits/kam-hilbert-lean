import EndpointWindows

/-! All Melnikov windows, allowing the parameter set and diagonal to change
with the step. The countable index can encode both mode and step. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace KAMEndpoint

def badRayMode (B : Set ℝ) (a : ℕ → ℝ) (d : ℕ → ℝ → ℝ)
    (ω r : ℝ) : Set ℝ :=
  {α | ∃ i j, i ≠ j ∧ α ∈ melnikovWindow B a d ω r i j}

theorem badRayMode_bound {a w : ℕ → ℝ} {d : ℕ → ℝ → ℝ} {c ω r : ℝ}
    {B : Set ℝ} {N : ℕ} (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i)
    (hgap : GapCondition a w c) (hd : SpectralCorrection w c B d)
    (hB : ∀ α ∈ B, 1 ≤ α) (hr : r ≤ c/4)
    (hN : ∀ i, w i ≤ 4*|ω|/c → i < N) :
    volume (badRayMode B a d ω r) ≤ ENNReal.ofReal ((N:ℝ)^2*(8*r/c)) := by
  classical
  let A (p : Fin N × Fin N) : Set ℝ :=
    if p.1.val ≠ p.2.val then melnikovWindow B a d ω r p.1.val p.2.val else ∅
  have hsub : badRayMode B a d ω r ⊆ ⋃ p, A p := by
    rintro α ⟨i,j,hij,h⟩
    have hmax := melnikov_window_weight_bound hc hw hw₁ hgap hd hB hij hr h
    let u : Fin N := ⟨i,hN i ((le_max_left _ _).trans hmax)⟩
    let v : Fin N := ⟨j,hN j ((le_max_right _ _).trans hmax)⟩
    apply mem_iUnion.mpr
    exact ⟨(u,v),by simpa only [A,u,v,if_pos hij] using h⟩
  have hvol (p : Fin N × Fin N) : volume (A p) ≤ ENNReal.ofReal (8*r/c) := by
    unfold A
    split
    · exact melnikov_window_volume hc hw hw₁ hgap hd (by assumption)
    · rw [measure_empty]
      exact zero_le _
  calc
    _ ≤ volume (⋃ p, A p) := measure_mono hsub
    _ ≤ ∑' p, volume (A p) := measure_iUnion_le _
    _ ≤ ∑' _p : Fin N × Fin N, ENNReal.ofReal (8*r/c) := ENNReal.tsum_le_tsum hvol
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul]
      simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, sq]

def badRay {κ : Type} (B : κ → Set ℝ) (a : ℕ → ℝ) (d : κ → ℕ → ℝ → ℝ)
    (ω r : κ → ℝ) : Set ℝ := ⋃ k, badRayMode (B k) a (d k) (ω k) (r k)

theorem badRay_bound {κ : Type} [Countable κ]
    {a w : ℕ → ℝ} {d : κ → ℕ → ℝ → ℝ} {B : κ → Set ℝ} {c : ℝ}
    {ω r : κ → ℝ} {N : κ → ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i)
    (hgap : GapCondition a w c) (hd : ∀ k, SpectralCorrection w c (B k) (d k))
    (hB : ∀ k, ∀ α ∈ B k, 1 ≤ α) (hr₀ : ∀ k, 0 ≤ r k) (hr : ∀ k, r k ≤ c/4)
    (hN : ∀ k i, w i ≤ 4*|ω k|/c → i < N k)
    (hs : Summable (fun k => (N k:ℝ)^2 * r k)) :
    volume (badRay B a d ω r) ≤ ENNReal.ofReal ((8/c)*∑' k, (N k:ℝ)^2*r k) := by
  have hv (k : κ) : volume (badRayMode (B k) a (d k) (ω k) (r k)) ≤
      ENNReal.ofReal ((8/c)*((N k:ℝ)^2*r k)) := by
    refine (badRayMode_bound hc hw hw₁ hgap (hd k) (hB k) (hr k) (hN k)).trans_eq ?_
    congr 1
    ring
  have hn (k : κ) : 0 ≤ (8/c)*((N k:ℝ)^2*r k) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hr₀ k))
  unfold badRay
  calc
    _ ≤ ∑' k, volume (badRayMode (B k) a (d k) (ω k) (r k)) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal ((8/c)*((N k:ℝ)^2*r k)) := ENNReal.tsum_le_tsum hv
    _ = ENNReal.ofReal (∑' k, (8/c)*((N k:ℝ)^2*r k)) :=
      (ENNReal.ofReal_tsum_of_nonneg hn (hs.mul_left (8/c))).symm
    _ = _ := by rw [tsum_mul_left]

end KAMEndpoint

