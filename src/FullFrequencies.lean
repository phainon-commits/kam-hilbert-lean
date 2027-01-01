import EndpointRay
import Mathlib.Tactic.FieldSimp

/-! Measure bounds for the mixed frequency window of two oscillator families. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace KAMFull

def frequencyWindow (a b D E γc : ℝ) : Set ℝ :=
  {α | α ∈ Icc (1 : ℝ) 2 ∧ |a + α * b| < γc / (D^2 * E)}

/-- If the mixed window is occupied, the intercept forces a nonzero slope. -/
theorem frequency_window_slope {a b D E γt γc : ℝ}
    (hD : 1 ≤ D) (hE : 1 ≤ E) (hγc : 0 < γc) (hhalf : γc ≤ γt / 2)
    (ha : γt / D ≤ |a|) (hne : (frequencyWindow a b D E γc).Nonempty) :
    γt / (4 * D) ≤ |b| := by
  obtain ⟨α, hα⟩ := hne
  change α ∈ Icc (1 : ℝ) 2 ∧ |a + α * b| < γc / (D^2 * E) at hα
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hE₀ : 0 < E := zero_lt_one.trans_le hE
  have hγt : 0 < γt := by linarith only [hγc, hhalf]
  have hscale : D ≤ D^2 * E := by
    calc
      D = D * 1 := (mul_one _).symm
      _ ≤ D * D := mul_le_mul_of_nonneg_left hD hD₀.le
      _ = D^2 := (pow_two _).symm
      _ ≤ D^2 * E := le_mul_of_one_le_right (sq_nonneg _) hE
  have hrad : γc / (D^2 * E) ≤ γt / (2 * D) := by
    apply (div_le_div_iff₀ (by positivity : 0 < D^2 * E) (by positivity : 0 < 2 * D)).2
    calc
      γc * (2 * D) ≤ (γt / 2) * (2 * D) := mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = γt * D := by ring
      _ ≤ γt * (D^2 * E) := mul_le_mul_of_nonneg_left hscale hγt.le
  have hrad' : γc / (D^2 * E) ≤ (γt / D) / 2 := by
    rw [div_div, mul_comm D (2 : ℝ)]
    exact hrad
  have hα₀ : 0 ≤ α := zero_le_one.trans hα.1.1
  have htri := abs_sub (a + α * b) (α * b)
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hα₀] at htri
  have hupper : α * |b| ≤ 2 * |b| := mul_le_mul_of_nonneg_right hα.1.2 (abs_nonneg _)
  have hs : (γt / D) / 4 ≤ |b| := by
    linarith only [ha, hα.2, hrad', htri, hupper]
  simpa only [div_div, mul_comm D (4 : ℝ)] using hs

theorem frequency_window_volume {a b D E γt γc : ℝ}
    (hD : 1 ≤ D) (hE : 1 ≤ E) (hγc : 0 < γc) (hhalf : γc ≤ γt / 2)
    (ha : γt / D ≤ |a|) :
    volume (frequencyWindow a b D E γc) ≤ ENNReal.ofReal (8 * γc / (γt * D * E)) := by
  by_cases hn : (frequencyWindow a b D E γc).Nonempty
  · have hD₀ : 0 < D := zero_lt_one.trans_le hD
    have hE₀ : 0 < E := zero_lt_one.trans_le hE
    have hγt : 0 < γt := by linarith only [hγc, hhalf]
    have hb := frequency_window_slope hD hE hγc hhalf ha hn
    have hbpos : 0 < |b| := (div_pos hγt (by positivity : 0 < 4 * D)).trans_le hb
    have hb₀ : b ≠ 0 := abs_pos.mp hbpos
    let c := -a / b
    let R := 4 * γc / (γt * D * E)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hprod : R * (γt / (4 * D)) = γc / (D^2 * E) := by
      dsimp [R]
      field_simp [hD₀.ne', hE₀.ne', hγt.ne'] <;> ring
    have hsub : frequencyWindow a b D E γc ⊆ Icc (c - R) (c + R) := by
      intro α hα
      change α ∈ Icc (1 : ℝ) 2 ∧ |a + α * b| < γc / (D^2 * E) at hα
      have heq : (α - c) * b = a + α * b := by
        dsimp [c]
        rw [sub_mul, div_mul_cancel₀ _ hb₀]
        ring
      have hsmall : |α - c| * |b| < γc / (D^2 * E) := by
        rw [← abs_mul, heq]
        exact hα.2
      have hcap : γc / (D^2 * E) ≤ R * |b| := by
        rw [← hprod]
        exact mul_le_mul_of_nonneg_left hb hR
      have hdist : |α - c| ≤ R :=
        (lt_of_mul_lt_mul_right (hsmall.trans_le hcap) hbpos.le).le
      have hx := abs_le.mp hdist
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    calc
      _ ≤ volume (Icc (c - R) (c + R)) := measure_mono hsub
      _ = _ := by
        rw [Real.volume_Icc, show (c + R) - (c - R) = 8 * γc / (γt * D * E) by
          dsimp [R]
          ring]
  · have he : frequencyWindow a b D E γc = ∅ := by
      ext α
      constructor
      · intro hα
        exact (hn ⟨α, hα⟩).elim
      · simp
    rw [he, measure_empty]
    exact zero_le

private theorem union_volume_budget {ι : Type*} [Countable ι]
    {A : ι → Set ℝ} {p : ι → ℝ} {T P : ℝ}
    (hT : 0 ≤ T) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hP : (∑' i, p i) ≤ P)
    (hv : ∀ i, volume (A i) ≤ ENNReal.ofReal (T * p i)) :
    volume (⋃ i, A i) ≤ ENNReal.ofReal (T * P) := by
  have hnonneg (i : ι) : 0 ≤ T * p i := mul_nonneg hT (hp i)
  calc
    _ ≤ ∑' i, volume (A i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (T * p i) := ENNReal.tsum_le_tsum hv
    _ = ENNReal.ofReal (∑' i, T * p i) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg (hs.mul_left T)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hP hT

def combinedFrequencyBad {ι κ : Type*} (a D : ι → ℝ) (b : ι → κ → ℝ) (E : κ → ℝ)
    (γc : ℝ) : Set ℝ :=
  ⋃ i, ⋃ j, frequencyWindow (a i) (b i j) (D i) (E j) γc

/-- The two reciprocal weight budgets control the union over all mixed indices. -/
theorem combined_frequency_bad_volume {ι κ : Type*} [Countable ι] [Countable κ]
    {a D : ι → ℝ} {b : ι → κ → ℝ} {E : κ → ℝ} {γt γc : ℝ}
    (hD : ∀ i, 1 ≤ D i) (hE : ∀ j, 1 ≤ E j)
    (hγc : 0 < γc) (hhalf : γc ≤ γt / 2) (ha : ∀ i, γt / D i ≤ |a i|)
    (hsD : Summable (fun i => 1 / D i)) (hsE : Summable (fun j => 1 / E j))
    (hDsum : (∑' i, 1 / D i) ≤ 1) (hEsum : (∑' j, 1 / E j) ≤ 2) :
    volume (combinedFrequencyBad a D b E γc) ≤ ENNReal.ofReal (16 * γc / γt) := by
  have hγt : 0 < γt := by linarith only [hγc, hhalf]
  have hD₀ (i : ι) : 0 < D i := zero_lt_one.trans_le (hD i)
  have hE₀ (j : κ) : 0 < E j := zero_lt_one.trans_le (hE j)
  let T := 8 * γc / γt
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hinner (i : ι) : volume (⋃ j, frequencyWindow (a i) (b i j) (D i) (E j) γc) ≤
      ENNReal.ofReal ((2 * T) * (1 / D i)) := by
    have hi : 0 ≤ T * (1 / D i) := mul_nonneg hT (div_nonneg zero_le_one (hD₀ i).le)
    have hv (j : κ) : volume (frequencyWindow (a i) (b i j) (D i) (E j) γc) ≤
        ENNReal.ofReal ((T * (1 / D i)) * (1 / E j)) := by
      refine (frequency_window_volume (hD i) (hE j) hγc hhalf (ha i)).trans_eq ?_
      congr 1
      dsimp [T]
      field_simp [(hD₀ i).ne', (hE₀ j).ne', hγt.ne'] <;> ring
    refine (union_volume_budget hi (fun j => div_nonneg zero_le_one (hE₀ j).le)
      hsE hEsum hv).trans_eq ?_
    congr 1
    ring
  unfold combinedFrequencyBad
  refine (union_volume_budget (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hT)
    (fun i => div_nonneg zero_le_one (hD₀ i).le) hsD hDsum hinner).trans_eq ?_
  congr 1
  dsimp [T]
  ring

end KAMFull
