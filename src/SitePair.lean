import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace KAMFull

/-- The original onsite quartic energy for a pair of mixed actions. -/
def siteQuartic (a b X Y c : ℝ) : ℝ :=
  ((a * X + b * Y + c)^2 + (b * X + a * Y - c)^2) / 2

/-- The average at four relative phases separated by a quarter turn. -/
def siteQuarterTurnAverage (a b X Y c d : ℝ) : ℝ :=
  (siteQuartic a b X Y c + siteQuartic a b X Y d +
    siteQuartic a b X Y (-c) + siteQuartic a b X Y (-d)) / 4

/-- The averaged quartic, written in the actions with mixing parameter m = ab. -/
def siteMeanTwist (m X Y : ℝ) : ℝ :=
  (1 - 2 * m) * (X^2 + Y^2) / 2 + (4 * m) * (X * Y)

/-- The two quadratures cancel the linear cross term and give the exact mean square. -/
theorem site_quarter_turn_average (a b X Y c d : ℝ) (hab : a + b = 1)
    (hcd : c^2 + d^2 = 4 * a * b * X * Y) :
    siteQuarterTurnAverage a b X Y c d = siteMeanTwist (a * b) X Y := by
  have hb : b = 1 - a := by linarith only [hab]
  calc
    siteQuarterTurnAverage a b X Y c d =
        ((a * X + b * Y)^2 + (b * X + a * Y)^2) / 2 + (c^2 + d^2) / 2 := by
      unfold siteQuarterTurnAverage siteQuartic
      ring
    _ = siteMeanTwist (a * b) X Y := by
      rw [hcd, hb]
      unfold siteMeanTwist
      ring

/-- The quartic energy after applying the real rotation to both quadratures. -/
def siteRotatedQuartic (p q x y u v : ℝ) : ℝ :=
  ((((p * x + q * u)^2 + (p * y + q * v)^2) / 2)^2 +
   (((-q * x + p * u)^2 + (-q * y + p * v)^2) / 2)^2) / 2

theorem site_cross_quadratures (p q x y u v : ℝ) :
    (p * q * (x * u + y * v))^2 + (p * q * (y * u - x * v))^2 =
      4 * p^2 * q^2 * ((x^2 + y^2) / 2) * ((u^2 + v^2) / 2) := by
  ring

/-- The normalized real rotation gives the averaged onsite twist at the four
relative phases obtained by rotating the first input quadrature. -/
theorem site_real_four_phase_average (p q x y u v : ℝ) (hpq : p^2 + q^2 = 1) :
    (siteRotatedQuartic p q x y u v + siteRotatedQuartic p q (-y) x u v +
      siteRotatedQuartic p q (-x) (-y) u v + siteRotatedQuartic p q y (-x) u v) / 4 =
      siteMeanTwist (p^2 * q^2) ((x^2 + y^2) / 2) ((u^2 + v^2) / 2) := by
  calc
    _ = siteQuarterTurnAverage (p^2) (q^2) ((x^2 + y^2) / 2) ((u^2 + v^2) / 2)
          (p * q * (x * u + y * v)) (p * q * (y * u - x * v)) := by
      unfold siteRotatedQuartic siteQuarterTurnAverage siteQuartic
      ring
    _ = _ := site_quarter_turn_average _ _ _ _ _ _ hpq
      (site_cross_quadratures p q x y u v)

/-- The action Hessian of the averaged quartic, acting on a pair of directions. -/
def siteHessian (m : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - 2 * m) * z.1 + (4 * m) * z.2, (4 * m) * z.1 + (1 - 2 * m) * z.2)

private theorem site_affine_derivative (X x : ℝ) :
    HasDerivAt (fun t : ℝ => X + t * x) x 0 := by
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add X)

/-- The first derivative in any action direction is the pairing with the gradient. -/
theorem hasDerivAt_site_mean_twist (m X Y x y : ℝ) :
    HasDerivAt (fun t : ℝ => siteMeanTwist m (X + t * x) (Y + t * y))
      ((siteHessian m (X, Y)).1 * x + (siteHessian m (X, Y)).2 * y) 0 := by
  have hx := site_affine_derivative X x
  have hy := site_affine_derivative Y y
  have hx2 : HasDerivAt (fun t : ℝ => (X + t * x)^2) (2 * X * x) 0 := by
    simpa using hx.fun_pow 2
  have hy2 : HasDerivAt (fun t : ℝ => (Y + t * y)^2) (2 * Y * y) 0 := by
    simpa using hy.fun_pow 2
  have hxy : HasDerivAt (fun t : ℝ => (X + t * x) * (Y + t * y)) (x * Y + X * y) 0 := by
    simpa only [zero_mul, add_zero] using! hx.mul hy
  rw [show (siteHessian m (X, Y)).1 * x + (siteHessian m (X, Y)).2 * y =
      (1 - 2 * m) * (2 * X * x + 2 * Y * y) / 2 + (4 * m) * (x * Y + X * y) by
    dsimp [siteHessian]
    ring]
  exact (((hx2.add hy2).const_mul (1 - 2 * m)).div_const 2).add (hxy.const_mul (4 * m))

/-- Differentiating the gradient gives the same constant Hessian at every action. -/
theorem hasDerivAt_site_gradient (m X Y x y : ℝ) :
    HasDerivAt (fun t : ℝ => siteHessian m (X + t * x, Y + t * y))
      (siteHessian m (x, y)) 0 := by
  have hx := site_affine_derivative X x
  have hy := site_affine_derivative Y y
  exact ((hx.const_mul (1 - 2 * m)).add (hy.const_mul (4 * m))).prodMk
    ((hx.const_mul (4 * m)).add (hy.const_mul (1 - 2 * m)))

/-- The Hessian acts independently on the sum and difference of the actions. -/
theorem site_hessian_modes (m x y : ℝ) :
    ((siteHessian m (x, y)).1 + (siteHessian m (x, y)).2 = (1 + 2 * m) * (x + y)) ∧
    ((siteHessian m (x, y)).1 - (siteHessian m (x, y)).2 = (1 - 6 * m) * (x - y)) := by
  constructor <;> dsimp [siteHessian] <;> ring

theorem site_hessian_quadratic (m x y : ℝ) :
    x * (siteHessian m (x, y)).1 + y * (siteHessian m (x, y)).2 =
      (1 + 2 * m) * (x + y)^2 / 2 + (1 - 6 * m) * (x - y)^2 / 2 := by
  dsimp [siteHessian]
  ring

theorem site_hessian_coercive {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 12) (x y : ℝ) :
    (x^2 + y^2) / 2 ≤ x * (siteHessian m (x, y)).1 + y * (siteHessian m (x, y)).2 := by
  have hplus : 0 ≤ (1 + 2 * m - 1 / 2) * (x + y)^2 :=
    mul_nonneg (by linarith only [hm0]) (sq_nonneg _)
  have hminus : 0 ≤ (1 - 6 * m - 1 / 2) * (x - y)^2 :=
    mul_nonneg (by linarith only [hm1]) (sq_nonneg _)
  rw [site_hessian_quadratic]
  nlinarith only [hplus, hminus]

theorem site_hessian_small_mixing_coercive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hbsmall : b ≤ 1 / 12) (x y : ℝ) :
    (x^2 + y^2) / 2 ≤
      x * (siteHessian (a * b) (x, y)).1 + y * (siteHessian (a * b) (x, y)).2 := by
  have ha1 : a ≤ 1 := by linarith only [hb, hab]
  have hm1 : a * b ≤ b := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 hb
  exact site_hessian_coercive (mul_nonneg ha hb) (hm1.trans hbsmall) x y

/-- Inversion by dividing the sum and difference by their Hessian eigenvalues. -/
def siteHessianInverse (m : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (((z.1 + z.2) / (1 + 2 * m) + (z.1 - z.2) / (1 - 6 * m)) / 2,
   ((z.1 + z.2) / (1 + 2 * m) - (z.1 - z.2) / (1 - 6 * m)) / 2)

theorem site_hessian_inverse {m : ℝ} (hplus : 1 + 2 * m ≠ 0)
    (hminus : 1 - 6 * m ≠ 0) :
    Function.LeftInverse (siteHessianInverse m) (siteHessian m) ∧
      Function.RightInverse (siteHessianInverse m) (siteHessian m) := by
  constructor
  · rintro ⟨x, y⟩
    unfold siteHessianInverse
    rw [(site_hessian_modes m x y).1, (site_hessian_modes m x y).2,
      mul_div_cancel_left₀ _ hplus, mul_div_cancel_left₀ _ hminus]
    apply Prod.ext <;> dsimp <;> ring
  · rintro ⟨x, y⟩
    have hp := div_mul_cancel₀ (x + y) hplus
    have hm := div_mul_cancel₀ (x - y) hminus
    apply Prod.ext
    · dsimp [siteHessian, siteHessianInverse]
      linear_combination hp / 2 + hm / 2
    · dsimp [siteHessian, siteHessianInverse]
      linear_combination hp / 2 - hm / 2

theorem site_hessian_small_mixing_inverse {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 12) :
    Function.LeftInverse (siteHessianInverse m) (siteHessian m) ∧
      Function.RightInverse (siteHessianInverse m) (siteHessian m) := by
  exact site_hessian_inverse (ne_of_gt (by linarith only [hm0]))
    (ne_of_gt (by linarith only [hm1]))

end KAMFull
