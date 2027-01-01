import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Short-range quartic frequency gaps for spectra close to the squares. -/

namespace KAMPure

/-- The two pairs agree up to reordering, including repeated entries. -/
def SamePair {α : Type*} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem samePair_of_sum_sq {a b c d : ℝ}
    (hsum : a + b = c + d) (hsq : a^2 + b^2 = c^2 + d^2) :
    SamePair a b c d := by
  have hprod : a * b = c * d := by
    have hs := congrArg (fun x : ℝ => x^2) hsum
    nlinarith only [hs, hsq]
  have hfactor : (a - c) * (a - d) = 0 := by
    calc
      _ = a^2 - a * (c + d) + c * d := by ring
      _ = a^2 - a * (a + b) + a * b := by rw [← hsum, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfactor with hac | had
  · have h := sub_eq_zero.mp hac
    exact Or.inl ⟨h, by linarith only [hsum, h]⟩
  · have h := sub_eq_zero.mp had
    exact Or.inr ⟨h, by linarith only [hsum, h]⟩

private theorem one_le_nat_cast_abs_sub {a b : ℕ} (hne : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr h)
    rw [abs_of_nonpos (by linarith only [h'] : (a : ℝ) - (b : ℝ) ≤ 0)]
    linarith only [h']
  · have h' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr h)
    rw [abs_of_nonneg (by linarith only [h'] : 0 ≤ (a : ℝ) - (b : ℝ))]
    linarith only [h']

/-- At short range, a balanced square relation identifies the two pairs. -/
theorem balanced_square_zero_iff {n D a b c d : ℕ}
    (hn : 4 * D^2 < n) (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) (hd : d ≤ D) :
    (((n + a : ℕ) : ℝ)^2 + ((n + b : ℕ) : ℝ)^2 -
      ((n + c : ℕ) : ℝ)^2 - ((n + d : ℕ) : ℝ)^2 = 0) ↔ SamePair a b c d := by
  constructor
  · intro hzero
    push_cast at hzero
    have hnr : (4 : ℝ) * (D : ℝ)^2 < (n : ℝ) := by exact_mod_cast hn
    have hn₂ : (0 : ℝ) ≤ 2 * (n : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg n)
    have hsquare {j : ℕ} (hj : j ≤ D) : (j : ℝ)^2 ≤ (D : ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hj) 2
    have hsum_nat : a + b = c + d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : (a : ℝ) + b + 1 ≤ (c : ℝ) + d := by
          exact_mod_cast (Nat.succ_le_iff.mpr hlt)
        have hgap : (1 : ℝ) ≤ (c : ℝ) + d - ((a : ℝ) + b) := by linarith only [hstep]
        have hmul := mul_le_mul_of_nonneg_left hgap hn₂
        nlinarith only [hzero, hmul, hnr, hsquare ha, hsquare hb,
          sq_nonneg (c : ℝ), sq_nonneg (d : ℝ), sq_nonneg (D : ℝ)]
      · have hstep : (c : ℝ) + d + 1 ≤ (a : ℝ) + b := by
          exact_mod_cast (Nat.succ_le_iff.mpr hgt)
        have hgap : (1 : ℝ) ≤ (a : ℝ) + b - ((c : ℝ) + d) := by linarith only [hstep]
        have hmul := mul_le_mul_of_nonneg_left hgap hn₂
        nlinarith only [hzero, hmul, hnr, hsquare hc, hsquare hd,
          sq_nonneg (a : ℝ), sq_nonneg (b : ℝ), sq_nonneg (D : ℝ)]
    have hsum : (a : ℝ) + b = (c : ℝ) + d := by exact_mod_cast hsum_nat
    have hsq : (a : ℝ)^2 + (b : ℝ)^2 = (c : ℝ)^2 + (d : ℝ)^2 := by
      linear_combination hzero - (2 * (n : ℝ)) * hsum
    rcases samePair_of_sum_sq hsum hsq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl ⟨by exact_mod_cast hac, by exact_mod_cast hbd⟩
    · exact Or.inr ⟨by exact_mod_cast had, by exact_mod_cast hbc⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

theorem balanced_square_gap {n D a b c d : ℕ}
    (hn : 4 * D^2 < n) (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) (hd : d ≤ D)
    (hne : ¬ SamePair a b c d) :
    (1 : ℝ) ≤ |((n + a : ℕ) : ℝ)^2 + ((n + b : ℕ) : ℝ)^2 -
      ((n + c : ℕ) : ℝ)^2 - ((n + d : ℕ) : ℝ)^2| := by
  let A : ℕ := (n + a)^2 + (n + b)^2
  let B : ℕ := (n + c)^2 + (n + d)^2
  have hAB : A ≠ B := by
    intro he
    have he' : (A : ℝ) = (B : ℝ) := by exact_mod_cast he
    have hzero : ((n + a : ℕ) : ℝ)^2 + ((n + b : ℕ) : ℝ)^2 -
        ((n + c : ℕ) : ℝ)^2 - ((n + d : ℕ) : ℝ)^2 = 0 := by
      simp only [A, B, Nat.cast_add, Nat.cast_pow] at he'
      simp only [Nat.cast_add]
      linarith only [he']
    exact hne ((balanced_square_zero_iff hn ha hb hc hd).mp hzero)
  have hgap := one_le_nat_cast_abs_sub hAB
  simp only [A, B, Nat.cast_add, Nat.cast_pow] at hgap
  simpa only [Nat.cast_add, sub_sub] using hgap

theorem four_positive_square_gap {n a b c d : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) :
    1 ≤ (n + a)^2 + (n + b)^2 + (n + c)^2 + (n + d)^2 := by
  have hna : 1 ≤ n + a := by linarith only [hn, ha]
  have hsq : 1 ≤ (n + a)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hna 2
  linarith only [hsq, sq_nonneg (n + b), sq_nonneg (n + c), sq_nonneg (n + d)]

theorem three_positive_square_gap {n D a b c d : ℝ}
    (hn : 1 ≤ n) (hD : 8 * D < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hdD : d ≤ D) :
    1 ≤ (n + a)^2 + (n + b)^2 + (n + c)^2 - (n + d)^2 := by
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  have hsquare {x : ℝ} (hx : 0 ≤ x) : n^2 ≤ (n + x)^2 :=
    pow_le_pow_left₀ hn₀ (le_add_of_nonneg_right hx) 2
  have hupper : n + d ≤ (5 / 4) * n := by linarith only [hn₀, hD, hdD]
  have hupper_sq := pow_le_pow_left₀ (add_nonneg hn₀ hd) hupper 2
  have hn_sq : 1 ≤ n^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hn 2
  nlinarith only [hsquare ha, hsquare hb, hsquare hc, hupper_sq, hn_sq]

private theorem abs_weighted_difference_le {s x y δ : ℝ} (hs : |s| ≤ 1)
    (h : |x - y| ≤ δ) : |s * (x - y)| ≤ δ := by
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul hs h (abs_nonneg (x - y)) (zero_le_one : (0 : ℝ) ≤ 1)

/-- A unit gap survives four spectral perturbations, for any signs of modulus at most one. -/
theorem four_term_perturbed_gap
    {s₁ s₂ s₃ s₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ}
    (hs₁ : |s₁| ≤ 1) (hs₂ : |s₂| ≤ 1) (hs₃ : |s₃| ≤ 1) (hs₄ : |s₄| ≤ 1)
    (h₁ : |x₁ - y₁| ≤ 1/8) (h₂ : |x₂ - y₂| ≤ 1/8)
    (h₃ : |x₃ - y₃| ≤ 1/8) (h₄ : |x₄ - y₄| ≤ 1/8)
    (hgap : 1 ≤ |s₁ * y₁ + s₂ * y₂ + s₃ * y₃ + s₄ * y₄|) :
    1/2 ≤ |s₁ * x₁ + s₂ * x₂ + s₃ * x₃ + s₄ * x₄| := by
  let X := s₁ * x₁ + s₂ * x₂ + s₃ * x₃ + s₄ * x₄
  let Y := s₁ * y₁ + s₂ * y₂ + s₃ * y₃ + s₄ * y₄
  change 1 ≤ |Y| at hgap
  change 1/2 ≤ |X|
  let z₁ := s₁ * (x₁ - y₁)
  let z₂ := s₂ * (x₂ - y₂)
  let z₃ := s₃ * (x₃ - y₃)
  let z₄ := s₄ * (x₄ - y₄)
  have hz₁ : |z₁| ≤ 1/8 := abs_weighted_difference_le hs₁ h₁
  have hz₂ : |z₂| ≤ 1/8 := abs_weighted_difference_le hs₂ h₂
  have hz₃ : |z₃| ≤ 1/8 := abs_weighted_difference_le hs₃ h₃
  have hz₄ : |z₄| ≤ 1/8 := abs_weighted_difference_le hs₄ h₄
  have hdiff : |X - Y| ≤ 1/2 := by
    rw [show X - Y = z₁ + z₂ + z₃ + z₄ by dsimp [X, Y, z₁, z₂, z₃, z₄]; ring]
    linarith only [abs_add_le (z₁ + z₂ + z₃) z₄, abs_add_le (z₁ + z₂) z₃,
      abs_add_le z₁ z₂, hz₁, hz₂, hz₃, hz₄]
  have htri := abs_sub X (X - Y)
  rw [show X - (X - Y) = Y by ring] at htri
  linarith only [hgap, hdiff, htri]

/-- The comparison bound can be imposed on any spectrum, including repeated indices. -/
def SquareClose (μ : ℕ → ℝ) : Prop :=
  ∀ j, |μ j - (j : ℝ)^2| ≤ 1/8

theorem four_positive_quartic_gap {μ : ℕ → ℝ} (hμ : SquareClose μ)
    {n a b c d : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ)/2 ≤ |μ (n + a) + μ (n + b) + μ (n + c) + μ (n + d)| := by
  have hbase : (1 : ℝ) ≤ |((n + a : ℕ) : ℝ)^2 + ((n + b : ℕ) : ℝ)^2 +
      ((n + c : ℕ) : ℝ)^2 + ((n + d : ℕ) : ℝ)^2| := by
    push_cast
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (four_positive_square_gap hn' (Nat.cast_nonneg a)).trans (le_abs_self _)
  have h := four_term_perturbed_gap (s₁ := 1) (s₂ := 1) (s₃ := 1) (s₄ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hμ (n + a)) (hμ (n + b)) (hμ (n + c)) (hμ (n + d))
    (by simpa only [one_mul] using hbase)
  simpa only [one_mul] using h

theorem three_positive_quartic_gap {μ : ℕ → ℝ} (hμ : SquareClose μ)
    {n D a b c d : ℕ} (hn : 1 ≤ n) (hD : 8 * D < n) (hd : d ≤ D) :
    (1 : ℝ)/2 ≤ |μ (n + a) + μ (n + b) + μ (n + c) - μ (n + d)| := by
  have hbase : (1 : ℝ) ≤ |((n + a : ℕ) : ℝ)^2 + ((n + b : ℕ) : ℝ)^2 +
      ((n + c : ℕ) : ℝ)^2 - ((n + d : ℕ) : ℝ)^2| := by
    push_cast
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hD' : (8 : ℝ) * (D : ℝ) < (n : ℝ) := by exact_mod_cast hD
    have hd' : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd
    exact (three_positive_square_gap hn' hD' (Nat.cast_nonneg a) (Nat.cast_nonneg b)
      (Nat.cast_nonneg c) (Nat.cast_nonneg d) hd').trans (le_abs_self _)
  have h := four_term_perturbed_gap (s₁ := 1) (s₂ := 1) (s₃ := 1) (s₄ := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hμ (n + a)) (hμ (n + b)) (hμ (n + c)) (hμ (n + d))
    (by simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hbase)
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using h

theorem balanced_quartic_gap {μ : ℕ → ℝ} (hμ : SquareClose μ)
    {n D a b c d : ℕ}
    (hn : 4 * D^2 < n) (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) (hd : d ≤ D)
    (hne : ¬ SamePair a b c d) :
    (1 : ℝ)/2 ≤ |μ (n + a) + μ (n + b) - μ (n + c) - μ (n + d)| := by
  have h := four_term_perturbed_gap (s₁ := 1) (s₂ := 1) (s₃ := -1) (s₄ := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hμ (n + a)) (hμ (n + b)) (hμ (n + c)) (hμ (n + d))
    (by simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
      balanced_square_gap hn ha hb hc hd hne)
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using h

theorem balanced_quartic_zero_iff {μ : ℕ → ℝ} (hμ : SquareClose μ)
    {n D a b c d : ℕ}
    (hn : 4 * D^2 < n) (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) (hd : d ≤ D) :
    μ (n + a) + μ (n + b) - μ (n + c) - μ (n + d) = 0 ↔ SamePair a b c d := by
  constructor
  · intro hzero
    by_contra hne
    have hgap := balanced_quartic_gap hμ hn ha hb hc hd hne
    norm_num [hzero] at hgap
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- A resonant balanced monomial is a product of two coordinate pairings. -/
theorem balanced_resonant_monomial {R : Type*} [CommMonoid R] (z ζ : ℕ → R)
    {μ : ℕ → ℝ} (hμ : SquareClose μ) {n D a b c d : ℕ}
    (hn : 4 * D^2 < n) (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) (hd : d ≤ D)
    (hzero : μ (n + a) + μ (n + b) - μ (n + c) - μ (n + d) = 0) :
    z (n + a) * z (n + b) * ζ (n + c) * ζ (n + d) =
      (z (n + a) * ζ (n + a)) * (z (n + b) * ζ (n + b)) := by
  rcases (balanced_quartic_zero_iff hμ hn ha hb hc hd).mp hzero with
    ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · rw [← hac, ← hbd]
    ac_rfl
  · rw [← had, ← hbc]
    ac_rfl

end KAMPure
