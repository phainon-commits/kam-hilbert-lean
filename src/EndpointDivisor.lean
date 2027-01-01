import Base41
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar low-frequency divisor estimates at the critical spectral order. -/
noncomputable section

namespace KAMEndpoint

def indexDistance (i j : ℕ) : ℝ := |(i : ℝ) - (j : ℝ)|

def powerWeight (s : ℝ) (i : ℕ) : ℝ := (1 + (i : ℝ))^s

theorem powerWeight_mono {s : ℝ} (hs : 0 ≤ s) : Monotone (powerWeight s) := by
  intro i j hij
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact Real.rpow_le_rpow (by positivity) (add_le_add_left hij' 1) hs

theorem one_le_powerWeight {s : ℝ} (hs : 0 ≤ s) (i : ℕ) : 1 ≤ powerWeight s i := by
  simpa only [powerWeight, Real.one_rpow] using
    Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg i)) hs

def GapCondition (a w : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ i j : ℕ, i < j → c * ((j : ℝ) - (i : ℝ)) * w j ≤ a j - a i

def lowActive (w : ℕ → ℝ) (c b : ℝ) (i j : ℕ) : Prop :=
  i ≠ j ∧ 2*b ≤ c * max (w i) (w j)

def lowDivisor (a : ℕ → ℝ) (ω α : ℝ) (i j : ℕ) : ℝ :=
  ω - α * (a i - a j)

def lowInverse (a w : ℕ → ℝ) (c b ω α : ℝ) (i j : ℕ) : ℝ := by
  classical
  exact if lowActive w c b i j then (lowDivisor a ω α i j)⁻¹ else 0

theorem lowInverse_of_active {a w : ℕ → ℝ} {c b ω α : ℝ} {i j : ℕ}
    (h : lowActive w c b i j) :
    lowInverse a w c b ω α i j = (lowDivisor a ω α i j)⁻¹ := by
  simp [lowInverse, h]

theorem lowInverse_of_inactive {a w : ℕ → ℝ} {c b ω α : ℝ} {i j : ℕ}
    (h : ¬ lowActive w c b i j) : lowInverse a w c b ω α i j = 0 := by
  simp [lowInverse, h]

theorem lowInverse_swap_neg (a w : ℕ → ℝ) (c b ω α : ℝ) (i j : ℕ) :
    lowInverse a w c b (-ω) α j i = -lowInverse a w c b ω α i j := by
  have hact : lowActive w c b j i ↔ lowActive w c b i j := by
    simp only [lowActive, ne_comm, max_comm (w j) (w i)]
  have hdiv : lowDivisor a (-ω) α j i = -lowDivisor a ω α i j := by
    unfold lowDivisor
    ring
  by_cases h : lowActive w c b i j <;> simp [lowInverse, hact, h, hdiv]

theorem one_le_indexDistance {i j : ℕ} (h : i ≠ j) : 1 ≤ indexDistance i j := by
  unfold indexDistance
  obtain hlt | hgt := lt_or_gt_of_ne h
  · have hb : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hlt)
    rw [abs_of_nonpos (by linarith only [hb] : (i : ℝ) - (j : ℝ) ≤ 0)]
    linarith only [hb]
  · have hb : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hgt)
    rw [abs_of_nonneg (by linarith only [hb] : 0 ≤ (i : ℝ) - (j : ℝ))]
    linarith only [hb]

theorem absolute_gap {a w : ℕ → ℝ} {c : ℝ} (hw : Monotone w)
    (hgap : GapCondition a w c) (i j : ℕ) :
    c * indexDistance i j * max (w i) (w j) ≤ |a i - a j| := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    rw [indexDistance, abs_of_neg (sub_neg.mpr hij'), neg_sub, max_eq_right (hw hij.le),
      abs_sub_comm (a i) (a j)]
    exact (hgap i j hij).trans (le_abs_self _)
  · subst j
    simp [indexDistance]
  · have hij' : (j : ℝ) < (i : ℝ) := by exact_mod_cast hij
    rw [indexDistance, abs_of_pos (sub_pos.mpr hij'), max_eq_left (hw hij.le)]
    exact (hgap j i hij).trans (le_abs_self _)

theorem lowDivisor_half_gap {a w : ℕ → ℝ} {c b ω α : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hb : |ω| ≤ b) (hα : 1 ≤ α) (hact : lowActive w c b i j) :
    |a i - a j| / 2 ≤ |lowDivisor a ω α i j| := by
  have hM : 0 ≤ max (w i) (w j) :=
    ((zero_le_one.trans (hw₁ i)).trans (le_max_left _ _))
  have hL := one_le_indexDistance hact.1
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hc.le) hM
  have hm' : c * max (w i) (w j) ≤ c * indexDistance i j * max (w i) (w j) := by
    simpa only [mul_one] using hm
  have hMgap : c * max (w i) (w j) ≤ |a i - a j| :=
    hm'.trans (absolute_gap hw hgap i j)
  have hscale : |a i - a j| ≤ |α * (a i - a j)| := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hα)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα (abs_nonneg (a i - a j))
  have htri : |α * (a i - a j)| ≤ |ω| + |lowDivisor a ω α i j| := by
    have ht := abs_sub ω (lowDivisor a ω α i j)
    rwa [show ω - lowDivisor a ω α i j = α * (a i - a j) by unfold lowDivisor; ring] at ht
  linarith only [hscale, htri, hb, hact.2, hMgap]

theorem lowDivisor_lower {a w : ℕ → ℝ} {c b ω α : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hb : |ω| ≤ b) (hα : 1 ≤ α) (hact : lowActive w c b i j) :
    c * indexDistance i j * max (w i) (w j) / 2 ≤ |lowDivisor a ω α i j| :=
  (div_le_div_of_nonneg_right (absolute_gap hw hgap i j) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (lowDivisor_half_gap hc hw hw₁ hgap hb hα hact)

private theorem active_gap_pos {a w : ℕ → ℝ} {c b : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hact : lowActive w c b i j) : 0 < |a i - a j| :=
  (mul_pos (mul_pos hc (zero_lt_one.trans_le (one_le_indexDistance hact.1)))
    (zero_lt_one.trans_le ((hw₁ i).trans (le_max_left _ _)))).trans_le
    (absolute_gap hw hgap i j)

theorem lowDivisor_ne {a w : ℕ → ℝ} {c b ω α : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hb : |ω| ≤ b) (hα : 1 ≤ α) (hact : lowActive w c b i j) :
    lowDivisor a ω α i j ≠ 0 :=
  abs_pos.mp ((div_pos (active_gap_pos hc hw hw₁ hgap hact) (by norm_num : (0 : ℝ) < 2)).trans_le
    (lowDivisor_half_gap hc hw hw₁ hgap hb hα hact))

private theorem weight_over_gap {a w : ℕ → ℝ} {c b ω z : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hb : |ω| ≤ b) (hz : z ≤ max (w i) (w j) + |ω|) (hact : lowActive w c b i j) :
    z / |a i - a j| ≤ (2/c + 1) / (1 + indexDistance i j) := by
  let W := max (w i) (w j)
  let L := indexDistance i j
  have hW : 0 ≤ W := zero_le_one.trans ((hw₁ i).trans (le_max_left _ _))
  have hL : 1 ≤ L := one_le_indexDistance hact.1
  have hZ : z ≤ (1+c/2)*W := by
    change z ≤ W + |ω| at hz
    have hact' : 2*b ≤ c*W := hact.2
    nlinarith only [hz, hb, hact']
  have hG := active_gap_pos hc hw hw₁ hgap hact
  have h1L : 0 < 1+L := by linarith only [hL]
  apply (div_le_div_iff₀ hG h1L).2
  calc
    z * (1+L) ≤ ((1+c/2)*W) * (1+L) := mul_le_mul_of_nonneg_right hZ h1L.le
    _ ≤ ((1+c/2)*W) * (2*L) :=
      mul_le_mul_of_nonneg_left (by linarith only [hL]) (mul_nonneg (by positivity) hW)
    _ = (2/c+1) * (c*L*W) := by field_simp [hc.ne'] <;> ring
    _ ≤ (2/c+1) * |a i - a j| :=
      mul_le_mul_of_nonneg_left (absolute_gap hw hgap i j) (by positivity)

/-- Includes the unit, either spatial weight, and the temporal frequency as multipliers. -/
theorem lowInverse_weighted {a w : ℕ → ℝ} {c b ω α z : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hb : |ω| ≤ b) (hα : 1 ≤ α) (hz₀ : 0 ≤ z) (hz : z ≤ max (w i) (w j) + |ω|) :
    z * |lowInverse a w c b ω α i j| ≤ (4/c+2)/(1+indexDistance i j) := by
  by_cases hact : lowActive w c b i j
  · let G := |a i - a j|
    have hG : 0 < G := active_gap_pos hc hw hw₁ hgap hact
    have hGhalf : 0 < G/2 := div_pos hG (by norm_num)
    have hD : G/2 ≤ |lowDivisor a ω α i j| := lowDivisor_half_gap hc hw hw₁ hgap hb hα hact
    have hInv : |lowInverse a w c b ω α i j| ≤ 2/G := by
      rw [lowInverse_of_active hact, abs_inv, ← one_div]
      calc
        _ ≤ 1/(G/2) := div_le_div_of_nonneg_left zero_le_one hGhalf hD
        _ = _ := by field_simp [hG.ne'] <;> ring
    have hzG : z/G ≤ (2/c+1)/(1+indexDistance i j) := weight_over_gap hc hw hw₁ hgap hb hz hact
    calc
      _ ≤ z*(2/G) := mul_le_mul_of_nonneg_left hInv hz₀
      _ = (z/G)*2 := by ring
      _ ≤ ((2/c+1)/(1+indexDistance i j))*2 :=
        mul_le_mul_of_nonneg_right hzG (by norm_num)
      _ = _ := by ring
  · rw [lowInverse_of_inactive hact, abs_zero, mul_zero]
    exact div_nonneg (by positivity) (by unfold indexDistance; positivity)

private theorem inverse_abs_sub {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    |x⁻¹ - y⁻¹| = |x-y|/(|x|*|y|) := by
  have h : x⁻¹ - y⁻¹ = (y-x)/(x*y) := by field_simp [hx, hy] <;> ring
  rw [h, abs_div, abs_mul, abs_sub_comm y x]

/-- Divided differences use the same active set and require only the two parameter endpoints. -/
theorem lowInverse_weighted_sub {a w : ℕ → ℝ} {c b ω α β z : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hb : |ω| ≤ b) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hz₀ : 0 ≤ z) (hz : z ≤ max (w i) (w j) + |ω|) :
    z * |lowInverse a w c b ω α i j - lowInverse a w c b ω β i j| ≤
      ((8/c+4)/(1+indexDistance i j)) * |α-β| := by
  by_cases hact : lowActive w c b i j
  · let G := |a i - a j|
    have hG : 0 < G := active_gap_pos hc hw hw₁ hgap hact
    have hGhalf : 0 < G/2 := div_pos hG (by norm_num)
    have hDα : G/2 ≤ |lowDivisor a ω α i j| := lowDivisor_half_gap hc hw hw₁ hgap hb hα hact
    have hDβ : G/2 ≤ |lowDivisor a ω β i j| := lowDivisor_half_gap hc hw hw₁ hgap hb hβ hact
    have hneα := abs_pos.mp (hGhalf.trans_le hDα)
    have hneβ := abs_pos.mp (hGhalf.trans_le hDβ)
    have hFα := lowInverse_of_active (a := a) (ω := ω) (α := α) hact
    have hFβ := lowInverse_of_active (a := a) (ω := ω) (α := β) hact
    have hdiff : lowDivisor a ω α i j - lowDivisor a ω β i j = -(α-β)*(a i-a j) := by
      unfold lowDivisor
      ring
    have hInv : |lowInverse a w c b ω α i j - lowInverse a w c b ω β i j| ≤ 4*|α-β|/G := by
      rw [hFα, hFβ, inverse_abs_sub hneα hneβ, hdiff, abs_mul, abs_neg]
      have hP := mul_le_mul hDα hDβ hGhalf.le (abs_nonneg (lowDivisor a ω α i j))
      calc
        _ ≤ (|α-β|*G)/((G/2)*(G/2)) :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hG.le) (mul_pos hGhalf hGhalf) hP
        _ = _ := by field_simp [hG.ne'] <;> ring
    have hzG : z/G ≤ (2/c+1)/(1+indexDistance i j) := weight_over_gap hc hw hw₁ hgap hb hz hact
    calc
      _ ≤ z*(4*|α-β|/G) := mul_le_mul_of_nonneg_left hInv hz₀
      _ = (z/G)*(4*|α-β|) := by ring
      _ ≤ ((2/c+1)/(1+indexDistance i j))*(4*|α-β|) :=
        mul_le_mul_of_nonneg_right hzG (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = _ := by ring
  · simp only [lowInverse_of_inactive hact, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (div_nonneg (by positivity) (by unfold indexDistance; positivity)) (abs_nonneg _)

end KAMEndpoint
