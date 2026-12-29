import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz

/- KAMGeneral.Divisor -/
section

/-!
Fourier coefficients of the scalar cohomological equation on a torus of period 2π.
The coefficient equations below make no summability or analyticity assumption.
-/

noncomputable section

namespace KAMGeneral.Divisor

/-- Imaginary Fourier multiplier at real argument x. -/
def symbol (x : ℝ) : ℂ := Complex.I * (x : ℂ)

/-- Inverse multiplier, with value zero on the constant mode. -/
def solve (x : ℝ) (f : ℂ) : ℂ := f / symbol x

theorem norm_symbol (x : ℝ) : ‖symbol x‖ = |x| := by
  rw [symbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem symbol_ne_zero {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) : symbol x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_symbol]
  exact ha.trans_le hx

theorem symbol_solve {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) (f : ℂ) :
    symbol x * solve x f = f :=
  mul_div_cancel₀ f (symbol_ne_zero ha hx)

theorem norm_solve {a x : ℝ} (ha : 0 < a) (hx : a ≤ |x|) (f : ℂ) :
    ‖solve x f‖ ≤ ‖f‖ / a := by
  rw [solve, norm_div, norm_symbol]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ha hx

/-- The numerator and the divisor may both change between frequencies. -/
theorem norm_solve_sub {a x y : ℝ} (ha : 0 < a) (hx : a ≤ |x|) (hy : a ≤ |y|)
    (f g : ℂ) :
    ‖solve x f - solve y g‖ ≤ ‖f - g‖ / a + ‖g‖ * |x - y| / a ^ 2 := by
  rw [← sub_add_sub_cancel (solve x f) (solve x g) (solve y g)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [solve, solve, ← sub_div]
    exact norm_solve ha hx (f - g)
  · have hsub : symbol y - symbol x = symbol (y - x) := by
      rw [symbol, symbol, symbol, Complex.ofReal_sub, mul_sub]
    rw [solve, solve, div_sub_div _ _ (symbol_ne_zero ha hx) (symbol_ne_zero ha hy),
      mul_comm (symbol x) g, ← mul_sub, hsub, norm_div, norm_mul, norm_mul,
      norm_symbol, norm_symbol, norm_symbol, abs_sub_comm y x, sq]
    exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (mul_pos ha ha) (mul_le_mul hx hy ha.le (abs_nonneg _))

abbrev Mode (d : ℕ) := Fin d → ℤ
abbrev Frequency (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def mode (k : Mode d) (ω : Frequency d) : ℝ := ∑ j, (k j : ℝ) * ω j

def length₁ (k : Mode d) : ℝ := ∑ j, |(k j : ℝ)|

theorem mode_sub_le (k : Mode d) (ω ν : Frequency d) :
    |mode k ω - mode k ν| ≤ length₁ k * ‖ω - ν‖ := by
  rw [mode, mode, ← Finset.sum_sub_distrib, length₁, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω - ν) j

/-- A lower bound supplied separately for each nonzero Fourier mode. -/
def Separated (ω : Frequency d) (lower : Mode d → ℝ) : Prop :=
  ∀ k, k ≠ 0 → 0 < lower k ∧ lower k ≤ |mode k ω|

def coeff (ω : Frequency d) (f : Mode d → ℂ) (k : Mode d) : ℂ :=
  solve (mode k ω) (f k)

def IsSolution (ω : Frequency d) (f u : Mode d → ℂ) : Prop :=
  u 0 = 0 ∧ ∀ k, symbol (mode k ω) * u k = f k

variable {ω ν : Frequency d} {lower : Mode d → ℝ} {k : Mode d}

theorem coeff_solution (hω : Separated ω lower) {f : Mode d → ℂ}
    (hf : f 0 = 0) : IsSolution ω f (coeff ω f) := by
  have hzero : coeff ω f 0 = 0 := by simp [coeff, solve, hf]
  refine ⟨hzero, ?_⟩
  intro j
  by_cases hj : j = 0
  · rw [hj, hzero, mul_zero, hf]
  · obtain ⟨ha, hx⟩ := hω j hj
    exact symbol_solve ha hx (f j)

theorem existsUnique_solution (hω : Separated ω lower)
    {f : Mode d → ℂ} (hf : f 0 = 0) : ∃! u, IsSolution ω f u := by
  have hs := coeff_solution hω hf
  refine ⟨coeff ω f, hs, ?_⟩
  intro u hu
  funext j
  by_cases hj : j = 0
  · rw [hj, hu.1, hs.1]
  · obtain ⟨ha, hx⟩ := hω j hj
    exact mul_left_cancel₀ (symbol_ne_zero ha hx) ((hu.2 j).trans (hs.2 j).symm)

theorem norm_coeff (hω : Separated ω lower) (hk : k ≠ 0)
    (f : Mode d → ℂ) : ‖coeff ω f k‖ ≤ ‖f k‖ / lower k := by
  obtain ⟨ha, hx⟩ := hω k hk
  exact norm_solve ha hx (f k)

/-- The second term in the frequency estimate pays for two inverse divisors. -/
theorem norm_coeff_sub (hω : Separated ω lower) (hν : Separated ν lower)
    (hk : k ≠ 0) (f g : Mode d → ℂ) :
    ‖coeff ω f k - coeff ν g k‖ ≤
      ‖f k - g k‖ / lower k +
      ‖g k‖ * (length₁ k * ‖ω - ν‖) / (lower k) ^ 2 := by
  obtain ⟨ha, hx⟩ := hω k hk
  obtain ⟨_, hy⟩ := hν k hk
  refine (norm_solve_sub ha hx hy (f k) (g k)).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mode_sub_le k ω ν) (norm_nonneg _)) (sq_nonneg _)

end KAMGeneral.Divisor

end
end

/- KAMGeneral.Summation -/
section

/-!
Weighted Wiener estimates on the full Fourier lattice. The source and target
weights may be chosen at two strip widths. The width loss must absorb one
divisor for a fixed frequency, and a second divisor and one factor of |k|₁
for frequency differences. Only the target norms are inferred here.
-/

namespace KAMGeneral.Divisor

variable {d : ℕ} {ω ν : Frequency d} {lower source target : Mode d → ℝ}
  {A B : ℝ} {f g : Mode d → ℂ}

private theorem sum_comparison {u : Mode d → ℂ} {b : Mode d → ℝ}
    (ht : ∀ k, 0 < target k) (hb : Summable b)
    (h : ∀ k, target k * ‖u k‖ ≤ b k) :
    Summable (fun k => target k * ‖u k‖) ∧
      (∑' k, target k * ‖u k‖) ≤ ∑' k, b k := by
  have hu := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (ht k).le (norm_nonneg (u k))) h hb
  exact ⟨hu, hu.tsum_le_tsum h hb⟩

private theorem absorb_one {t s a : ℝ} (h : t / a ≤ A * s) (z : ℂ) :
    t * (‖z‖ / a) ≤ A * (s * ‖z‖) := by
  rw [← mul_div_assoc, mul_div_right_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem coeff_zero (ω : Frequency d) (f : Mode d → ℂ) : coeff ω f 0 = 0 := by
  simp [coeff, solve, symbol, mode]

/-- Absolute summability of the inverse and a bound for its weighted sum. -/
theorem weighted_coeff (hω : Separated ω lower)
    (hs : ∀ k, 0 < source k) (ht : ∀ k, 0 < target k)
    (hA : 0 ≤ A) (h₁ : ∀ k, k ≠ 0 → target k / lower k ≤ A * source k)
    (hf : Summable (fun k => source k * ‖f k‖)) :
    Summable (fun k => target k * ‖coeff ω f k‖) ∧
      (∑' k, target k * ‖coeff ω f k‖) ≤ A * ∑' k, source k * ‖f k‖ := by
  rw [← tsum_mul_left]
  refine sum_comparison ht (hf.mul_left A) ?_
  intro k
  by_cases hk : k = 0
  · rw [hk, coeff_zero, norm_zero, mul_zero]
    exact mul_nonneg hA (mul_nonneg (hs _).le (norm_nonneg _))
  · exact (mul_le_mul_of_nonneg_left (norm_coeff hω hk f) (ht k).le).trans
      (absorb_one (h₁ k hk) (f k))

/-- Two changes contribute separately, the Fourier data and the frequency. -/
theorem weighted_coeff_sub (hω : Separated ω lower) (hν : Separated ν lower)
    (hs : ∀ k, 0 < source k) (ht : ∀ k, 0 < target k)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ k, k ≠ 0 → target k / lower k ≤ A * source k)
    (h₂ : ∀ k, k ≠ 0 → target k * length₁ k / (lower k) ^ 2 ≤ B * source k)
    (hfg : Summable (fun k => source k * ‖f k - g k‖))
    (hg : Summable (fun k => source k * ‖g k‖)) :
    Summable (fun k => target k * ‖coeff ω f k - coeff ν g k‖) ∧
      (∑' k, target k * ‖coeff ω f k - coeff ν g k‖) ≤
        A * (∑' k, source k * ‖f k - g k‖) +
        (B * ‖ω - ν‖) * ∑' k, source k * ‖g k‖ := by
  have hleft := hfg.mul_left A
  have hright := hg.mul_left (B * ‖ω - ν‖)
  rw [← tsum_mul_left, ← tsum_mul_left, ← hleft.tsum_add hright]
  refine sum_comparison (u := fun k => coeff ω f k - coeff ν g k)
    ht (hleft.add hright) ?_
  intro k
  by_cases hk : k = 0
  · rw [hk, coeff_zero, coeff_zero, sub_zero, norm_zero, mul_zero]
    exact add_nonneg (mul_nonneg hA (mul_nonneg (hs _).le (norm_nonneg _)))
      (mul_nonneg (mul_nonneg hB (norm_nonneg _)) (mul_nonneg (hs _).le (norm_nonneg _)))
  · refine (mul_le_mul_of_nonneg_left (norm_coeff_sub hω hν hk f g) (ht k).le).trans ?_
    rw [mul_add]
    refine add_le_add (absorb_one (h₁ k hk) (f k - g k)) ?_
    calc
      _ = (target k * length₁ k / (lower k) ^ 2) * (‖ω - ν‖ * ‖g k‖) := by ring
      _ ≤ (B * source k) * (‖ω - ν‖ * ‖g k‖) :=
        mul_le_mul_of_nonneg_right (h₂ k hk) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (B * ‖ω - ν‖) * (source k * ‖g k‖) := by ring

end KAMGeneral.Divisor

end

/- KAMGeneral.Strip -/
section

/-!
Explicit loss of analytic width for a real Diophantine exponent on the
2π-periodic Fourier lattice. The estimates concern weighted coefficient sums.
-/

noncomputable section

namespace KAMGeneral.Divisor

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ a x : ℝ} {f g : Mode d → ℂ}

def stripWeight (ρ : ℝ) (k : Mode d) : ℝ := Real.exp (ρ * length₁ k)

def diophLower (γ τ : ℝ) (k : Mode d) : ℝ := γ / (length₁ k) ^ τ

def Diophantine (γ τ : ℝ) (ω : Frequency d) : Prop :=
  ∀ k, k ≠ 0 → γ ≤ |mode k ω| * (length₁ k) ^ τ

theorem Diophantine.separated (h : Diophantine γ τ ω) (hγ : 0 < γ) :
    Separated ω (diophLower γ τ) := by
  intro k hk
  have hn := pos_of_mul_pos_right (hγ.trans_le (h k hk)) (abs_nonneg _)
  exact ⟨div_pos hγ hn, (div_le_iff₀ hn).mpr (h k hk)⟩

/-- Maximum of x^a exp(-σ x) for positive a and σ. -/
def loss (a σ : ℝ) : ℝ := (a / σ) ^ a * Real.exp (-a)

theorem loss_pos (ha : 0 < a) (hσ : 0 < σ) : 0 < loss a σ :=
  mul_pos (Real.rpow_pos_of_pos (div_pos ha hσ) _) (Real.exp_pos _)

theorem exp_absorption (ρ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hσ : 0 < σ) :
    Real.exp ((ρ - σ) * x) * x ^ a ≤ loss a σ * Real.exp (ρ * x) := by
  have hb : x ≤ (a / σ) * Real.exp (σ * x / a - 1) := by
    calc
      x = (a / σ) * (σ * x / a) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using Real.add_one_le_exp (σ * x / a - 1)) (div_pos ha hσ).le
  calc
    _ ≤ Real.exp ((ρ - σ) * x) * ((a / σ) * Real.exp (σ * x / a - 1)) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hb ha.le) (Real.exp_pos _).le
    _ = (a / σ) ^ a * (Real.exp ((ρ - σ) * x) * Real.exp (σ * x - a)) := by
      rw [Real.mul_rpow (div_pos ha hσ).le (Real.exp_pos _).le, ← Real.exp_mul,
        sub_mul (σ * x / a) 1 a, div_mul_cancel₀ _ ha.ne', one_mul]
      ring
    _ = _ := by
      rw [← Real.exp_add, show (ρ - σ) * x + (σ * x - a) = -a + ρ * x by ring,
        Real.exp_add, loss, mul_assoc]

theorem strip_first (ρ : ℝ) (hγ : 0 < γ) (hτ : 0 < τ) (hσ : 0 < σ) (k : Mode d) :
    stripWeight (ρ - σ) k / diophLower γ τ k ≤
      loss τ σ / γ * stripWeight ρ k := by
  have hx : 0 ≤ length₁ k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [stripWeight, diophLower, div_div_eq_mul_div, stripWeight, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (exp_absorption ρ hx hτ hσ) hγ.le

theorem strip_second (ρ : ℝ) (γ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ) (k : Mode d) :
    stripWeight (ρ - σ) k * length₁ k / diophLower γ τ k ^ 2 ≤
      loss (2 * τ + 1) σ / γ ^ 2 * stripWeight ρ k := by
  have hx : 0 ≤ length₁ k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hp : 0 < 2 * τ + 1 := add_pos (mul_pos zero_lt_two hτ) zero_lt_one
  have hpow : length₁ k ^ (2 * τ + 1) = (length₁ k ^ τ) ^ 2 * length₁ k := by
    rw [two_mul, Real.rpow_add_of_nonneg hx (add_nonneg hτ.le hτ.le) zero_le_one,
      Real.rpow_one, Real.rpow_add_of_nonneg hx hτ.le hτ.le, sq]
  rw [stripWeight, diophLower, div_pow, div_div_eq_mul_div, stripWeight, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h := exp_absorption ρ hx hp hσ
  rw [hpow, mul_comm ((length₁ k ^ τ) ^ 2), ← mul_assoc] at h
  exact h

theorem strip_coeff (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hf : Summable (fun k => stripWeight ρ k * ‖f k‖)) :
    Summable (fun k => stripWeight (ρ - σ) k * ‖coeff ω f k‖) ∧
      (∑' k, stripWeight (ρ - σ) k * ‖coeff ω f k‖) ≤
        loss τ σ / γ * ∑' k, stripWeight ρ k * ‖f k‖ :=
  weighted_coeff (hω.separated hγ) (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (div_pos (loss_pos hτ hσ) hγ).le (fun k _ => strip_first ρ hγ hτ hσ k) hf

theorem strip_coeff_sub (hω : Diophantine γ τ ω) (hν : Diophantine γ τ ν)
    (hγ : 0 < γ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hfg : Summable (fun k => stripWeight ρ k * ‖f k - g k‖))
    (hg : Summable (fun k => stripWeight ρ k * ‖g k‖)) :
    Summable (fun k => stripWeight (ρ - σ) k * ‖coeff ω f k - coeff ν g k‖) ∧
      (∑' k, stripWeight (ρ - σ) k * ‖coeff ω f k - coeff ν g k‖) ≤
        loss τ σ / γ * (∑' k, stripWeight ρ k * ‖f k - g k‖) +
        (loss (2 * τ + 1) σ / γ ^ 2 * ‖ω - ν‖) * ∑' k, stripWeight ρ k * ‖g k‖ := by
  have hp : 0 < 2 * τ + 1 := add_pos (mul_pos zero_lt_two hτ) zero_lt_one
  exact weighted_coeff_sub (hω.separated hγ) (hν.separated hγ)
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (div_pos (loss_pos hτ hσ) hγ).le (div_pos (loss_pos hp hσ) (pow_pos hγ 2)).le
    (fun k _ => strip_first ρ hγ hτ hσ k) (fun k _ => strip_second ρ γ hτ hσ k) hfg hg

end KAMGeneral.Divisor

end
end

/- KAMInfinite.Basic -/
section

noncomputable section
namespace KAMInfinite
open KAMGeneral.Divisor

variable {d : ℕ}

/-- Arithmetic condition for every integer translate at once. -/
def FullGap (γ τ : ℝ) (ω : Frequency d) : Prop :=
  ∀ k : Mode d, k ≠ 0 → ∀ p : ℤ, γ ≤ |mode k ω + p| * length₁ k ^ τ

/-- Unbounded positive square spectrum, indexed from zero. -/
def level (j : ℕ) : ℤ := ((j:ℤ)+1)^2

end KAMInfinite

end
end

/- KAMGeneral.Flow -/
section

noncomputable section

namespace KAMGeneral.Divisor

variable {d : ℕ} {ω : Frequency d} {f u : Mode d → ℂ}

def wave (k : Mode d) (θ : Frequency d) : ℂ :=
  Complex.exp (symbol (mode k θ))

def reconstruct (u : Mode d → ℂ) (θ : Frequency d) : ℂ :=
  ∑' k, wave k θ * u k

theorem wave_norm (k : Mode d) (θ : Frequency d) : ‖wave k θ‖ = 1 := by
  rw [wave, symbol, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem mode_flow (k : Mode d) (θ ω : Frequency d) (t : ℝ) :
    mode k (θ + t • ω) = mode k θ + t * mode k ω := by
  unfold mode
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem wave_hasDerivAt (k : Mode d) (θ ω : Frequency d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wave k (θ + s • ω))
      (wave k (θ + t • ω) * symbol (mode k ω)) t := by
  have h : HasDerivAt (fun s : ℝ => mode k θ + s * mode k ω) (mode k ω) t := by
    simpa using ((hasDerivAt_id' t).mul_const (mode k ω)).const_add (mode k θ)
  simp only [wave, mode_flow, symbol]
  exact (h.ofReal_comp.const_mul Complex.I).cexp

theorem wave_summable (hu : Summable (fun k => ‖u k‖)) (θ : Frequency d) :
    Summable (fun k => wave k θ * u k) := by
  apply Summable.of_norm_bounded hu
  intro k
  rw [norm_mul, wave_norm, one_mul]

/-- The Fourier solution solves the real-time equation along every orbit. -/
theorem IsSolution.flow (h : IsSolution ω f u)
    (hf : Summable (fun k => ‖f k‖)) (hu : Summable (fun k => ‖u k‖))
    (θ : Frequency d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => reconstruct u (θ + s • ω))
      (reconstruct f (θ + t • ω)) t := by
  refine hasDerivAt_tsum
    (g := fun k (s : ℝ) => wave k (θ + s • ω) * u k)
    (g' := fun k (s : ℝ) => wave k (θ + s • ω) * f k)
    (y₀ := t) hf ?_ ?_ (wave_summable hu (θ + t • ω)) t
  · intro k s
    have hd := (wave_hasDerivAt k θ ω s).mul_const (u k)
    rw [mul_assoc, h.2 k] at hd
    exact hd
  · intro k s
    rw [norm_mul, wave_norm, one_mul]

/-- A zero-mean Wiener input with positive width gives a classical orbit derivative. -/
theorem strip_flow {γ τ ρ : ℝ} (hω : Diophantine γ τ ω)
    (hγ : 0 < γ) (hτ : 0 < τ) (hρ : 0 < ρ) (hf0 : f 0 = 0)
    (hf : Summable (fun k => stripWeight ρ k * ‖f k‖))
    (θ : Frequency d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => reconstruct (coeff ω f) (θ + s • ω))
      (reconstruct f (θ + t • ω)) t := by
  refine (coeff_solution (hω.separated hγ) hf0).flow ?_ ?_ θ t
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hf
    intro k
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg hρ.le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  · simpa only [sub_self, stripWeight, zero_mul, Real.exp_zero, one_mul] using
      (strip_coeff hω hγ hτ hρ hf).1

end KAMGeneral.Divisor

end
end

/- KAMGeneral.Wave -/
section

/-!
Complex Fourier waves on a polystrip. We use the sup norm on points and
the dual ℓ¹ length on modes. All real coordinate lifts have period convention 2π.
-/

noncomputable section

namespace KAMGeneral.Band

open KAMGeneral.Divisor

abbrev Point (d : ℕ) := Fin d → ℂ

def strip (d : ℕ) (r : ℝ) : Set (Point d) := {z | ∀ j, |(z j).im| < r}

def lift {d : ℕ} (θ : Frequency d) : Point d := fun i => θ i

def phase {d : ℕ} (k : Mode d) : Point d →L[ℂ] ℂ :=
  Complex.I • ∑ j, (k j : ℂ) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j

def plane {d : ℕ} (k : Mode d) (z : Point d) : ℂ := Complex.exp (phase k z)

theorem phase_apply {d : ℕ} (k : Mode d) (z : Point d) :
    phase k z = Complex.I * ∑ j, (k j : ℂ) * z j := by
  simp only [phase, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

theorem phase_bound {d : ℕ} (k : Mode d) : ‖phase k‖ ≤ length₁ k := by
  refine (phase k).opNorm_le_bound (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ?_
  intro z
  rw [phase_apply, norm_mul, Complex.norm_I, one_mul, length₁, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)

theorem plane_bound {d : ℕ} {r : ℝ} {z : Point d} (hz : z ∈ strip d r) (k : Mode d) :
    ‖plane k z‖ ≤ stripWeight r k := by
  rw [plane, Complex.norm_exp, stripWeight, Real.exp_le_exp, phase_apply, Complex.I_mul_re,
    Complex.im_sum, length₁, Finset.mul_sum]
  refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_))
  intro j _
  rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, abs_mul,
    mul_comm r]
  exact mul_le_mul_of_nonneg_left (hz j).le (abs_nonneg _)

theorem phase_lift {d : ℕ} (k : Mode d) (θ : Frequency d) :
    phase k (lift θ) = symbol (mode k θ) := by
  simp only [phase_apply, lift, symbol, mode, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast]

end KAMGeneral.Band

end
end

/- KAMGeneral.Synthesis -/
section

/-! Banach-valued Fourier synthesis on a complex strip. The coefficient
derivative again takes values in a complex Banach space. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor
variable {d : ℕ} {r ρ σ : ℝ} {z : Point d}

theorem open_strip (d : ℕ) (r : ℝ) : IsOpen (strip d r) := by
  unfold strip
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (Complex.continuous_im.comp (continuous_apply j)).abs continuous_const

theorem mem_larger (hz : z ∈ strip d r) (hr : r ≤ ρ) : z ∈ strip d ρ :=
  fun j => (hz j).trans_le hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : Mode d → E}

def Wiener (ρ : ℝ) (f : Mode d → E) : Prop :=
  Summable (fun k => stripWeight ρ k * ‖f k‖)

def size (ρ : ℝ) (f : Mode d → E) : ℝ :=
  ∑' k, stripWeight ρ k * ‖f k‖

def synth (f : Mode d → E) (z : Point d) : E :=
  ∑' k, plane k z • f k

def grad (f : Mode d → E) (k : Mode d) : Point d →L[ℂ] E :=
  (phase k).smulRight (f k)

omit [NormedSpace ℂ E] in
theorem nonneg_size (ρ : ℝ) (f : Mode d → E) : 0 ≤ size ρ f :=
  tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem norm_grad (f : Mode d → E) (k : Mode d) :
    ‖grad f k‖ ≤ length₁ k * ‖f k‖ := by
  have hn : 0 ≤ length₁ k := (norm_nonneg _).trans (phase_bound k)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn (norm_nonneg _)) ?_
  intro x
  rw [grad, ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (((phase k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (phase_bound k) (norm_nonneg x))) (norm_nonneg _)

theorem Wiener.grad_estimate (hf : Wiener ρ f) (hσ : 0 < σ) :
    Wiener (ρ - σ) (grad f) ∧ size (ρ - σ) (grad f) ≤ loss 1 σ * size ρ f := by
  have hb (k : Mode d) : stripWeight (ρ - σ) k * ‖grad f k‖ ≤
      loss 1 σ * (stripWeight ρ k * ‖f k‖) := by
    have ha := exp_absorption ρ ((norm_nonneg _).trans (phase_bound k)) zero_lt_one hσ
    rw [Real.rpow_one] at ha
    refine (mul_le_mul_of_nonneg_left (norm_grad f k) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  unfold Wiener at hf
  have hsum := hf.mul_left (loss 1 σ)
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _)) hb hsum
  exact ⟨hs, (hs.tsum_le_tsum hb hsum).trans_eq tsum_mul_left⟩

omit [NormedSpace ℂ E] in
theorem Wiener.restrict (hf : Wiener ρ f) (hr : r ≤ ρ) : Wiener r f := by
  unfold Wiener at hf
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _)) ?_ hf
  intro k
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr
    ((norm_nonneg _).trans (phase_bound k)))) (norm_nonneg _)

theorem term_bound (f : Mode d → E) (hz : z ∈ strip d r) (k : Mode d) :
    ‖plane k z • f k‖ ≤ stripWeight r k * ‖f k‖ := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (plane_bound hz k) (norm_nonneg _)

theorem Wiener.norm_synth (hf : Wiener ρ f) (hz : z ∈ strip d ρ) :
    ‖synth f z‖ ≤ size ρ f := by
  unfold Wiener at hf
  exact tsum_of_norm_bounded hf.hasSum (term_bound f hz)

theorem term_derivative (f : Mode d → E) (k : Mode d) (z : Point d) :
    HasFDerivAt (fun x => plane k x • f k) (plane k z • grad f k) z := by
  have he : ((plane k z • phase k).smulRight (f k)) = plane k z • grad f k := by
    ext x
    simp only [grad, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, mul_smul]
  rw [← he]
  exact ((phase k).hasFDerivAt.cexp).smul_const (f k)

variable [CompleteSpace E]

theorem Wiener.summable (hf : Wiener ρ f) (hz : z ∈ strip d ρ) :
    Summable fun k => plane k z • f k :=
  Summable.of_norm_bounded hf (term_bound f hz)

/-- After a width loss, the derivative is represented by another Wiener series. -/
theorem Wiener.derivative (hf : Wiener ρ f) (hσ : 0 < σ) (hz : z ∈ strip d (ρ - σ)) :
    HasFDerivAt (synth f) (synth (grad f) z) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (open_strip d _) z hz
  have hz' := Metric.mem_ball_self (x := z) hε
  exact hasFDerivAt_tsum_of_isPreconnected
    (f := fun k x => plane k x • f k) (f' := fun k x => plane k x • grad f k)
    (hf.grad_estimate hσ).1 Metric.isOpen_ball (convex_ball z ε).isPreconnected
    (fun k x _ => term_derivative f k x) (fun k _ hx => term_bound (grad f) (hball hx) k)
    hz' (hf.summable (mem_larger hz (sub_le_self _ hσ.le))) hz'

theorem Wiener.derivative_bound (hf : Wiener ρ f) (hσ : 0 < σ) (hz : z ∈ strip d (ρ - σ)) :
    ‖fderiv ℂ (synth f) z‖ ≤ loss 1 σ * size ρ f := by
  rw [(hf.derivative hσ hz).fderiv]
  exact ((hf.grad_estimate hσ).1.norm_synth hz).trans (hf.grad_estimate hσ).2

theorem Wiener.second (hf : Wiener ρ f) (hσ : 0 < σ)
    (hz : z ∈ strip d (ρ - σ - σ)) :
    HasFDerivAt (fderiv ℂ (synth f)) (synth (grad (grad f)) z) z ∧
    ‖fderiv ℂ (fderiv ℂ (synth f)) z‖ ≤ loss 1 σ ^ 2 * size ρ f := by
  obtain ⟨hg,hb⟩ := hf.grad_estimate hσ
  have he : HasFDerivAt (fderiv ℂ (synth f)) (synth (grad (grad f)) z) z := by
    refine (hg.derivative hσ hz).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem ((open_strip d _).mem_nhds
      (mem_larger hz (sub_le_self _ hσ.le))) (fun _ hx => (hf.derivative hσ hx).fderiv)
  refine ⟨he, ?_⟩
  rw [he.fderiv, sq, mul_assoc]
  have h := hg.grad_estimate hσ
  exact (h.1.norm_synth hz).trans (h.2.trans
    (mul_le_mul_of_nonneg_left hb (loss_pos zero_lt_one hσ).le))

theorem Wiener.synth_sub (hf : Wiener ρ f) (hg : Wiener ρ g) (hz : z ∈ strip d ρ) :
    synth (f - g) z = synth f z - synth g z := by
  simp only [synth, Pi.sub_apply, smul_sub]
  exact (hf.summable hz).tsum_sub (hg.summable hz)

theorem synth_lift (a : Mode d → ℂ) (θ : Frequency d) :
    synth a (lift θ) = reconstruct a θ := by
  simp only [synth, reconstruct, plane, phase_lift, wave, smul_eq_mul]

end KAMGeneral.Band


end
end

/- KAMGeneral.Decay -/
section

/-!
From an exponential coefficient bound to an absolutely summable Fourier series
on every smaller strip. No integral representation of the coefficients is used.
-/

namespace KAMGeneral.Divisor

variable {d : ℕ} {ρ σ M : ℝ} {f : Mode d → ℂ}

/-- Two geometric series share their constant mode. -/
theorem int_exp_hasSum (hσ : 0 < σ) :
    HasSum (fun n : ℤ => Real.exp (-σ * |(n : ℝ)|))
      ((1 - Real.exp (-σ))⁻¹ + (1 - Real.exp (-σ))⁻¹ - 1) := by
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-σ)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hσ))
  have habs : ∀ j : ℕ, |(j : ℝ)| = j := fun _ => abs_of_nonneg (Nat.cast_nonneg _)
  have hp : HasSum (fun j : ℕ => Real.exp (-σ * |((j : ℤ) : ℝ)|))
      (1 - Real.exp (-σ))⁻¹ := by
    simpa only [Int.cast_natCast, habs, mul_comm (-σ), Real.exp_nat_mul] using hg
  have h := HasSum.of_nat_of_neg (f := fun n : ℤ => Real.exp (-σ * |(n : ℝ)|))
    (g' := (1 - Real.exp (-σ))⁻¹) hp (by simpa only [Int.cast_neg, abs_neg] using hp)
  simpa using h

theorem int_exp_sum_le (hσ : 0 < σ) (hs : σ ≤ 1) (s : Finset ℤ) :
    ∑ n ∈ s, Real.exp (-σ * |(n : ℝ)|) ≤ 3 / σ := by
  have h := int_exp_hasSum hσ
  refine (h.summable.sum_le_tsum s (fun _ _ => (Real.exp_pos _).le)).trans ?_
  rw [h.tsum_eq, le_div_iff₀ hσ]
  have hpos := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hσ))
  have haux : (1 - Real.exp (-σ))⁻¹ * σ ≤ σ + 1 := by
    rw [inv_mul_le_iff₀ hpos]
    have hu : (σ + 1) * Real.exp (-σ) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
      exact Real.add_one_le_exp σ
    linarith only [hu]
  linarith only [haux, hs]

/-- Enclose any finite subset in the product of its coordinate projections. -/
theorem lattice_exp_sum_le (hσ : 0 < σ) (hs : σ ≤ 1) (s : Finset (Mode d)) :
    ∑ k ∈ s, Real.exp (-σ * length₁ k) ≤ (3 / σ) ^ d := by
  let t : Fin d → Finset ℤ := fun j => s.image (fun k => k j)
  have hsub : s ⊆ Fintype.piFinset (δ := fun _ : Fin d => ℤ) t := by
    intro k hk
    exact Fintype.mem_piFinset.mpr (fun j => Finset.mem_image_of_mem _ hk)
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset (δ := fun _ : Fin d => ℤ) t, Real.exp (-σ * length₁ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∏ j, ∑ n ∈ t j, Real.exp (-σ * |(n : ℝ)|) := by
      rw [Finset.prod_univ_sum (κ := fun _ : Fin d => ℤ) t
        (fun _ n => Real.exp (-σ * |(n : ℝ)|))]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [length₁, Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ _j : Fin d, 3 / σ := Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
      (fun j _ => int_exp_sum_le hσ hs (t j))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pointwise exponential decay suffices for a Wiener bound after a width loss. -/
theorem weighted_of_decay (hσ : 0 < σ) (hs : σ ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ k, ‖f k‖ ≤ M * Real.exp (-ρ * length₁ k)) :
    Summable (fun k => stripWeight (ρ - σ) k * ‖f k‖) ∧
      (∑' k, stripWeight (ρ - σ) k * ‖f k‖) ≤ M * (3 / σ) ^ d := by
  have h0 : 0 ≤ (fun k => stripWeight (ρ - σ) k * ‖f k‖) :=
    fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hb : ∀ s : Finset (Mode d),
      (∑ k ∈ s, stripWeight (ρ - σ) k * ‖f k‖) ≤ M * (3 / σ) ^ d := by
    intro s
    calc
      _ ≤ ∑ k ∈ s, M * Real.exp (-σ * length₁ k) := by
        refine Finset.sum_le_sum ?_
        intro k _
        rw [stripWeight]
        refine (mul_le_mul_of_nonneg_left (hf k) (Real.exp_pos _).le).trans ?_
        rw [mul_left_comm, ← Real.exp_add,
          show (ρ - σ) * length₁ k + -ρ * length₁ k = -σ * length₁ k by ring]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (lattice_exp_sum_le hσ hs s) hM
  exact ⟨summable_of_sum_le h0 hb, Real.tsum_le_of_sum_le h0 hb⟩

end KAMGeneral.Divisor

end

/- KAMGeneral.ComplexSolve -/
section

/-! The cohomological equation on an open polystrip, after arbitrary
positive width losses. The input is a coefficient sequence. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor
variable {d : ℕ} {ρ τ γ σ δ M : ℝ} {z : Point d} {ω ν : Frequency d}
    {f g : Mode d → ℂ}

theorem Wiener.direction {u : Mode d → ℂ} (hu : Wiener ρ u)
    (hs : IsSolution ω f u) (hδ : 0 < δ) (hz : z ∈ strip d (ρ - δ)) :
    fderiv ℂ (synth u) z (lift ω) = synth f z := by
  rw [(hu.derivative hδ hz).fderiv]
  let eval := ContinuousLinearMap.apply ℂ ℂ (lift ω)
  change eval (∑' k, plane k z • grad u k) = _
  rw [eval.map_tsum ((hu.grad_estimate hδ).1.summable hz)]
  refine tsum_congr (fun k => ?_)
  change (plane k z • grad u k) (lift ω) = plane k z • f k
  simp only [smul_apply, grad, ContinuousLinearMap.smulRight_apply, phase_lift,
    smul_eq_mul, hs.2 k]

/-- A full complex Fréchet derivative solves the equation, including at
non-real angles. Both value and operator norm are bounded uniformly. -/
theorem solve_strip (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hf : Wiener ρ f) (hf0 : f 0 = 0) (hσ : 0 < σ) (hδ : 0 < δ)
    (hz : z ∈ strip d (ρ - σ - δ)) :
    let u := coeff ω f
    DifferentiableAt ℂ (synth u) z ∧
    fderiv ℂ (synth u) z (lift ω) = synth f z ∧
    ‖synth u z‖ ≤ loss τ σ / γ * size ρ f ∧
    ‖fderiv ℂ (synth u) z‖ ≤ loss 1 δ * (loss τ σ / γ * size ρ f) := by
  obtain ⟨hu, hb⟩ := strip_coeff hω hγ hτ hσ hf
  have hw : Wiener (ρ - σ) (coeff ω f) := hu
  exact ⟨(hw.derivative hδ hz).differentiableAt,
    hw.direction (coeff_solution (hω.separated hγ) hf0) hδ hz,
    (hw.norm_synth (mem_larger hz (sub_le_self _ hδ.le))).trans hb,
    (hw.derivative_bound hδ hz).trans
      (mul_le_mul_of_nonneg_left hb (loss_pos zero_lt_one hδ).le)⟩

/-- The pointwise coefficient hypothesis supplies the input norm as well. -/
theorem solve_decay (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hf : ∀ k, ‖f k‖ ≤ M * Real.exp (-ρ * length₁ k)) (hf0 : f 0 = 0)
    (hm : 0 ≤ M) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hz : z ∈ strip d (ρ - σ - σ - σ)) :
    let u := coeff ω f
    let B := loss τ σ / γ * (M * (3/σ)^d)
    DifferentiableAt ℂ (synth u) z ∧
    fderiv ℂ (synth u) z (lift ω) = synth f z ∧
    ‖synth u z‖ ≤ B ∧ ‖fderiv ℂ (synth u) z‖ ≤ loss 1 σ * B := by
  obtain ⟨hw, hb⟩ := weighted_of_decay hσ hσ' hm hf
  obtain ⟨hd, he, hv, hj⟩ := solve_strip hω hγ hτ hw hf0 hσ hσ hz
  have ht := mul_le_mul_of_nonneg_left hb (div_pos (loss_pos hτ hσ) hγ).le
  exact ⟨hd, he, hv.trans ht,
    hj.trans (mul_le_mul_of_nonneg_left ht (loss_pos zero_lt_one hσ).le)⟩

/-- Dependence of the reconstructed solution on both input and frequency. -/
theorem solution_difference (hω : Diophantine γ τ ω) (hν : Diophantine γ τ ν)
    (hγ : 0 < γ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hf : Wiener ρ f) (hg : Wiener ρ g) (hfg : Wiener ρ (f - g))
    (hz : z ∈ strip d (ρ - σ)) :
    ‖synth (coeff ω f) z - synth (coeff ν g) z‖ ≤
      loss τ σ / γ * size ρ (f-g) +
      (loss (2 * τ + 1) σ / γ ^ 2 * ‖ω - ν‖) * size ρ g := by
  have hw : Wiener (ρ - σ) (coeff ω f) := (strip_coeff hω hγ hτ hσ hf).1
  have hv : Wiener (ρ - σ) (coeff ν g) := (strip_coeff hν hγ hτ hσ hg).1
  have h := strip_coeff_sub (f := f) (g := g) (ρ := ρ) hω hν hγ hτ hσ hfg hg
  have hd : Wiener (ρ - σ) (coeff ω f - coeff ν g) := h.1
  rw [← hw.synth_sub hv hz]
  exact (hd.norm_synth hz).trans h.2

end KAMGeneral.Band


end
end

/- KAMGeneral.Trace -/
section

/-!
Real traces through arbitrary points of the complex strip. The quotient
is normalized to period one, while the original coordinates have period
2π. Continuity descends by the quotient topology, not by a continuous
choice of real representatives.
-/

noncomputable section
namespace KAMGeneral.Band

open KAMGeneral.Divisor

def wrap {d : ℕ} (θ : Frequency d) : UnitAddTorus (Fin d) :=
  fun j => ((θ j / (2 * Real.pi) : ℝ) : UnitAddCircle)

def Periodic {d : ℕ} (F : Point d → ℂ) : Prop :=
  ∀ z : Point d, ∀ m : Mode d, F (z + lift (fun j => 2 * Real.pi * (m j : ℝ))) = F z

variable {d : ℕ} {ρ : ℝ} {z : Point d} {F : Point d → ℂ}

theorem wrap_add (x y : Frequency d) : wrap (x + y) = wrap x + wrap y := by
  funext j
  simp only [wrap, Pi.add_apply, add_div, AddCircle.coe_add]

theorem wrap_open_quotient (d : ℕ) : IsOpenQuotientMap (@wrap d) := by
  have hp : 2 * Real.pi ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hs : IsOpenQuotientMap (fun t : ℝ => t / (2 * Real.pi)) := by
    simp only [div_eq_mul_inv]
    exact (Homeomorph.mulRight₀ _ (inv_ne_zero hp)).isOpenQuotientMap
  have hq : IsOpenQuotientMap (fun t : ℝ => (t : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact IsOpenQuotientMap.piMap
    (f := fun _ : Fin d => fun t : ℝ => ((t / (2 * Real.pi) : ℝ) : UnitAddCircle))
    (fun _ => hq.comp hs)

theorem wrap_surjective (d : ℕ) : Function.Surjective (@wrap d) :=
  (wrap_open_quotient d).surjective

theorem lift_add_mem (hz : z ∈ strip d ρ) (θ : Frequency d) : lift θ + z ∈ strip d ρ := by
  intro j
  simpa only [Pi.add_apply, lift, Complex.add_im, Complex.ofReal_im, zero_add] using hz j

/-- Fibers of the quotient consist of points related by a full period vector. -/
theorem wrap_fiber {x y : Frequency d} (h : wrap x = wrap y) :
    ∃ m : Mode d, x = y + (fun j => 2 * Real.pi * (m j : ℝ)) := by
  have hp : 2 * Real.pi ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have he (j : Fin d) : ∃ n : ℤ, x j = y j + 2 * Real.pi * (n : ℝ) := by
    have h0 : (((x j - y j) / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0 := by
      rw [sub_div, AddCircle.coe_sub, sub_eq_zero]
      exact congrFun h j
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    rw [zsmul_eq_mul, mul_one, eq_div_iff hp, mul_comm] at hn
    exact ⟨n, by rw [hn, add_sub_cancel]⟩
  choose m hm using he
  exact ⟨m, funext hm⟩

theorem Periodic.trace_eq (hp : Periodic F) (z : Point d) {x y : Frequency d}
    (h : wrap x = wrap y) : F (lift x + z) = F (lift y + z) := by
  obtain ⟨m, hm⟩ := wrap_fiber h
  have he : lift x = lift y + lift (fun j => 2 * Real.pi * (m j : ℝ)) := by
    rw [hm]
    funext j
    simp only [lift, Pi.add_apply, Complex.ofReal_add]
  rw [he, add_right_comm]
  exact hp _ m

/-- The trace at z is a continuous function on the normalized real torus. -/
theorem trace_exists (hp : Periodic F) (hc : ContinuousOn F (strip d ρ))
    {z : Point d} (hz : z ∈ strip d ρ) :
    ∃ f : C(UnitAddTorus (Fin d), ℂ), ∀ θ : Frequency d, f (wrap θ) = F (lift θ + z) := by
  let f := fun t : UnitAddTorus (Fin d) => F (lift (Function.surjInv (wrap_surjective d) t) + z)
  have he (θ : Frequency d) : f (wrap θ) = F (lift θ + z) :=
    hp.trace_eq z (Function.surjInv_eq (wrap_surjective d) (wrap θ))
  have hf : Continuous f := by
    apply (wrap_open_quotient d).continuous_comp_iff.mp
    rw [show f ∘ wrap = F ∘ (fun θ => lift θ + z) from funext he]
    have hl : Continuous (@lift d) :=
      continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
    exact hc.comp_continuous (hl.add continuous_const) (lift_add_mem hz)
  exact ⟨⟨f, hf⟩, he⟩

end KAMGeneral.Band

end
end

/- KAMGeneral.Characters -/
section

/-! Unit torus Fourier coefficients in the project's 2π-periodic coordinates. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor UnitAddTorus MeasureTheory

abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)
variable {d : ℕ}

theorem unit_wave (k : Mode d) (θ : Frequency d) :
    mFourier k (wrap θ) = plane k (lift θ) := by
  rw [plane, phase_apply, Finset.mul_sum, Complex.exp_sum]
  simp only [mFourier, ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [wrap, fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp only [lift]
  congr 1
  have h := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem char_translate (k : Mode d) (x y : Tor d) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem char_norm (k : Mode d) (x : Tor d) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def torusMeasure (d : ℕ) : Measure (Tor d) := volume

instance torusProbability (d : ℕ) : IsProbabilityMeasure (torusMeasure d) := by
  unfold torusMeasure
  infer_instance

theorem as_integral (f : Tor d → ℂ) (k : Mode d) :
    mFourierCoeff f k = ∫ x, mFourier (-k) x * f x ∂torusMeasure d := rfl

theorem coeff_le {f : Tor d → ℂ} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) (k : Mode d) :
    ‖mFourierCoeff f k‖ ≤ M := by
  rw [as_integral]
  have he : ∀ x, ‖mFourier (-k) x * f x‖ ≤ M := by
    intro x
    rw [norm_mul, char_norm, one_mul]
    exact hf x
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := torusMeasure d) (Filter.Eventually.of_forall he)

theorem translate_coeff (f : Tor d → ℂ) (k : Mode d) (y : Tor d) :
    mFourierCoeff (fun x => f (x+y)) k = mFourier k y * mFourierCoeff f k := by
  rw [as_integral, as_integral]
  have hz : mFourier k y * mFourier (-k) y = 1 := by
    rw [← mFourier_add, add_neg_cancel, mFourier_zero, ContinuousMap.one_apply]
  have ht := integral_add_right_eq_self (μ := (volume : Measure (Tor d)))
    (fun x => mFourier (-k) x * f x) y
  unfold torusMeasure
  rw [← ht, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [char_translate, ← mul_assoc, mul_left_comm, hz, mul_one]

theorem real_inversion (f : C(Tor d, ℂ)) (hs : Summable (mFourierCoeff f)) (θ : Frequency d) :
    synth (mFourierCoeff f) (lift θ) = f (wrap θ) := by
  rw [← (hasSum_mFourier_series_apply_of_summable hs (wrap θ)).tsum_eq]
  exact tsum_congr fun k => by rw [unit_wave, smul_eq_mul, smul_eq_mul, mul_comm]

end KAMGeneral.Band


end
end

/- KAMGeneral.Compose -/
section

/-!
Composition with a parameter-dependent translation on a smaller domain.
The constants are upper bounds, so these estimates work for open domains
and arbitrary parameter subsets (using subtypes), including singletons.
-/
namespace KAMGeneral.Compose

variable {X Y P : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [PseudoMetricSpace P] {s t : Set X} {f : P → X → Y} {u : P → X → X}

/-- Paired bounds on the supremum and the parameter Lipschitz seminorm. -/
structure Bounds (s : Set X) (f : P → X → Y) (U V : ℝ) : Prop where
  sup : ∀ p, ∀ x ∈ s, ‖f p x‖ ≤ U
  param : ∀ p q, ∀ x ∈ s, ‖f p x - f q x‖ ≤ V * dist p q

/-- Upper bound on the supremum plus γ times the parameter seminorm. -/
def Weighted (s : Set X) (f : P → X → Y) (γ C : ℝ) : Prop :=
  0 ≤ γ ∧ ∃ U V : ℝ, Bounds s f U V ∧ U + γ * V ≤ C

/-- A real-valued local Lipschitz bound, so the coefficient can include
the distance between two parameters. -/
def LocalLip (s : Set X) (g : X → Y) (L : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ L * ‖x - y‖

theorem localLip_of_lipschitzOnWith {g : X → Y} {K : NNReal}
    (h : LipschitzOnWith K g s) : LocalLip s g K := by
  intro x hx y hy
  simpa only [dist_eq_norm] using h.dist_le_mul x hx y hy

/-- The two increment errors cancel at equal parameters. -/
theorem increment_pair {g h : X → Y} {x a b : X} {D L : ℝ}
    (hx : x ∈ s) (ha : x + a ∈ s) (hb : x + b ∈ s)
    (hd : LocalLip s (fun z => g z - h z) D) (hl : LocalLip s h L) :
    ‖(g (x + a) - g x) - (h (x + b) - h x)‖ ≤ D * ‖a‖ + L * ‖a - b‖ := by
  have H := hd _ ha _ hx
  have G := hl _ ha _ hb
  rw [add_sub_cancel_left] at H
  rw [add_sub_add_left_eq_sub] at G
  rw [show (g (x + a) - g x) - (h (x + b) - h x) =
      ((g (x + a) - h (x + a)) - (g x - h x)) + (h (x + a) - h (x + b)) by abel]
  exact (norm_add_le _ _).trans (add_le_add H G)

variable {U V F G L D γ : ℝ}

/-- The shifted argument must stay within s. No global extension is used. -/
theorem shifted_bounds (hf : Bounds s f F G) (hu : Bounds t u U V)
    (hl : ∀ q, LocalLip s (f q) L) (hL : 0 ≤ L)
    (hin : ∀ p, ∀ x ∈ t, x + u p x ∈ s) :
    Bounds t (fun p x => f p (x + u p x)) F (G + L * V) := by
  refine ⟨fun p x hx => hf.sup p _ (hin p x hx), ?_⟩
  intro p q x hx
  have H := hl q _ (hin p x hx) _ (hin q x hx)
  rw [add_sub_add_left_eq_sub] at H
  have G' := H.trans (mul_le_mul_of_nonneg_left (hu.param p q x hx) hL)
  rw [add_mul, mul_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f q (x + u p x)) _).trans
    (add_le_add (hf.param p q _ (hin p x hx)) G')

/-- The difference bound uses the spatial Lipschitz constant of each
parameter difference, as supplied for example by an inner-strip estimate. -/
theorem increment_bounds (hu : Bounds t u U V) (ht : t ⊆ s)
    (hl : ∀ q, LocalLip s (f q) L) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hd : ∀ p q, LocalLip s (fun z => f p z - f q z) (D * dist p q))
    (hin : ∀ p, ∀ x ∈ t, x + u p x ∈ s) :
    Bounds t (fun p x => f p (x + u p x) - f p x) (L * U) (D * U + L * V) := by
  constructor
  · intro p x hx
    have H := hl p _ (hin p x hx) x (ht hx)
    rw [add_sub_cancel_left] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hu.sup p x hx) hL)
  · intro p q x hx
    refine (increment_pair (ht hx) (hin p x hx) (hin q x hx) (hd p q) (hl q)).trans ?_
    calc
      _ ≤ D * dist p q * U + L * (V * dist p q) :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.sup p x hx) (mul_nonneg hD dist_nonneg))
            (mul_le_mul_of_nonneg_left (hu.param p q x hx) hL)
      _ = _ := by ring

theorem shifted_weighted (hf : Bounds s f F G) (hu : Bounds t u U V)
    (hl : ∀ q, LocalLip s (f q) L) (hL : 0 ≤ L)
    (hin : ∀ p, ∀ x ∈ t, x + u p x ∈ s) (hγ : 0 ≤ γ) :
    Weighted t (fun p x => f p (x + u p x)) γ (F + γ * G + γ * L * V) := by
  exact ⟨hγ, _, _, shifted_bounds hf hu hl hL hin, le_of_eq (by ring)⟩

theorem increment_weighted (hu : Bounds t u U V) (ht : t ⊆ s)
    (hl : ∀ q, LocalLip s (f q) L) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hd : ∀ p q, LocalLip s (fun z => f p z - f q z) (D * dist p q))
    (hin : ∀ p, ∀ x ∈ t, x + u p x ∈ s) (hγ : 0 ≤ γ) (hV : 0 ≤ V) :
    Weighted t (fun p x => f p (x + u p x) - f p x) γ
      ((L + γ * D) * (U + γ * V)) := by
  refine ⟨hγ, _, _, increment_bounds hu ht hl hL hD hd hin, ?_⟩
  calc
    _ ≤ L * U + γ * (D * U + L * V) + γ ^ 2 * D * V :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg γ) hD) hV)
    _ = _ := by ring

end KAMGeneral.Compose

end

/- KAMGeneral.Geometry -/
section

/-!
Pointwise algebra for the Lagrangian graph method in finite dimension.
The hypotheses on Jacobians, means and remainders are explicit. Analytic
differentiation, Fourier inversion and estimates are separate obligations.
All transposes are bilinear, including when the scalar field is complex.
-/

namespace KAMGeneral.Geometry

open Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]

/-- If the derivative of the pulled-back momentum increment is symmetric,
subtracting the symmetric Hessian contraction leaves a symmetric product. -/
theorem shift_symmetry (A C W : Matrix ι ι 𝕜)
    (hW : Wᵀ = W) (hη : (W + Aᵀ * C)ᵀ = W + Aᵀ * C) :
    Aᵀ * C = Cᵀ * A := by
  rw [transpose_add, hW, transpose_mul, transpose_transpose] at hη
  exact (add_left_cancel hη).symm

/-- The Lagrangian condition survives the vertical shift and reparametrization.
Here D is the Jacobian of the change of angles, C the derivative of the shift,
and W the contraction of the Hessians of the old angles with the shift. -/
theorem lagrangian_step (A B C D W : Matrix ι ι 𝕜)
    (hL : Aᵀ * B = Bᵀ * A) (hW : Wᵀ = W)
    (hη : (W + Aᵀ * C)ᵀ = W + Aᵀ * C) :
    (A * D)ᵀ * ((B + C) * D) = ((B + C) * D)ᵀ * (A * D) := by
  have hs : Aᵀ * (B + C) = (B + C)ᵀ * A := by
    rw [Matrix.mul_add, hL, shift_symmetry A C W hW hη, transpose_add, Matrix.add_mul]
  rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᵀ, hs, Matrix.mul_assoc]

variable [DecidableEq ι]

/-- The mean twist alone determines the constant correction. -/
theorem twist_constant (S : Matrix ι ι 𝕜) (b : ι → 𝕜) (hS : IsUnit S.det) :
    b + S *ᵥ (-(S⁻¹ *ᵥ b)) = 0 := by
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv S hS, one_mulVec, add_neg_cancel]

/-- A physical action increment obtained by inverse transpose adds exactly η
to the pulled-back momentum. -/
theorem pullback_momentum (A : Matrix ι ι 𝕜) (p η : ι → 𝕜) (hA : IsUnit A.det) :
    Aᵀ *ᵥ (p + (Aᵀ)⁻¹ *ᵥ η) = Aᵀ *ᵥ p + η := by
  rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose A hA), one_mulVec]

omit [DecidableEq ι] in
/-- Scalar defect after the action shift, before reparametrization.
The constant terms disappear after subtracting the new mean. -/
theorem energy_residual (A : Matrix ι ι 𝕜) (ω g c ds v Hp : ι → 𝕜)
    (E F R : 𝕜) (hp : Hp = A *ᵥ (ω + g)) (hv : Aᵀ *ᵥ v = c + ds)
    (hs : ω ⬝ᵥ ds = -F) :
    E + F + Hp ⬝ᵥ v + R = E + ω ⬝ᵥ c + (g ⬝ᵥ (c + ds) + R) := by
  have h : Hp ⬝ᵥ v = ω ⬝ᵥ c + -F + g ⬝ᵥ (c + ds) := by
    rw [hp, dotProduct_comm, ← dotProduct_transpose_mulVec, hv,
      add_dotProduct, dotProduct_add ω, hs]
  rw [h]
  calc
    _ = E + ω ⬝ᵥ c + (F + -F) + (g ⬝ᵥ (c + ds) + R) := by ac_rfl
    _ = _ := by rw [add_neg_cancel, add_zero]

/-- U = Du, h = Dωu and hφ is h at the changed angle.
The uncorrected term disappears from the new angular error. -/
theorem angular_residual (U : Matrix ι ι 𝕜) (ω h hφ R : ι → 𝕜)
    (hinv : IsUnit (1 + U).det) (hu : U *ᵥ ω = h) :
    (1 + U)⁻¹ *ᵥ (ω + hφ + R) - ω = (1 + U)⁻¹ *ᵥ (hφ - h + R) := by
  have hω : (1 + U)⁻¹ *ᵥ (ω + h) = ω := by
    have he : (1 + U) *ᵥ ω = ω + h := by rw [add_mulVec, one_mulVec, hu]
    rw [← he, mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec]
  have he : ω + hφ + R = (hφ - h + R) + (ω + h) := by
    rw [sub_eq_add_neg]
    calc
      _ = ω + hφ + R + (-h + h) := by rw [neg_add_cancel, add_zero]
      _ = _ := by ac_rfl
  rw [he, mulVec_add, hω, add_sub_cancel_right]

/-- At a Lagrangian graph of full angular rank, constant energy and the
angular equation imply the missing Hamilton equation pointwise. -/
theorem hamiltonian_normal (A B : Matrix ι ι 𝕜) (Hq Hp ω : ι → 𝕜)
    (hA : IsUnit A.det) (hL : Aᵀ * B = Bᵀ * A)
    (hE : Aᵀ *ᵥ Hq + Bᵀ *ᵥ Hp = 0) (hω : Hp = A *ᵥ ω) :
    Hq = -(B *ᵥ ω) := by
  have hAt : IsUnit Aᵀ := ((Aᵀ).isUnit_iff_isUnit_det).mpr (isUnit_det_transpose A hA)
  apply mulVec_injective_iff_isUnit.mpr hAt
  rw [mulVec_neg, mulVec_mulVec, hL, ← mulVec_mulVec, ← hω]
  exact eq_neg_of_add_eq_zero_left hE

end KAMGeneral.Geometry

end

/- KAMGeneral.Step -/
section

/-!
Exact graph correction on an arbitrary angle set Ω.  The scalar mean is
a normalized linear functional, applied entrywise to vectors and matrices.
The identities require no change-of-variables formula for the mean.

The scalar and vector Taylor remainders are *defined* by subtraction.
Bounding them and solving the two cohomological equations are separate
analytic tasks.  All transposes here are bilinear.
-/

noncomputable section
namespace KAMGeneral.Step

open Matrix

variable {Ω ι 𝕜 : Type*} [Field 𝕜]

def center (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (f : Ω → 𝕜) (x : Ω) : 𝕜 :=
  f x - μ f

def meanVec (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (v : Ω → ι → 𝕜) : ι → 𝕜 :=
  fun i => μ (fun x => v x i)

def meanMat (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (S : Ω → Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => μ (fun x => S x i j)

/-- Subtract the mean *after* composing with φ, which need not preserve μ. -/
theorem center_after_comp (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (hμ : μ 1 = 1)
    (φ : Ω → Ω) (f r : Ω → 𝕜) (c : 𝕜) (hf : ∀ x, f x = c + r x) :
    center μ (f ∘ φ) = center μ (r ∘ φ) := by
  have he : f ∘ φ = c • (1 : Ω → 𝕜) + r ∘ φ := by
    funext x
    simpa only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] using hf (φ x)
  funext x
  rw [center, center, he, map_add, map_smul, hμ, Pi.add_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, add_sub_add_left_eq_sub]

variable [Fintype ι]

/-- Applying a field of matrices to a constant vector commutes with averaging. -/
theorem meanMat_mulVec (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (S : Ω → Matrix ι ι 𝕜)
    (c : ι → 𝕜) :
    meanVec μ (fun x => S x *ᵥ c) = meanMat μ S *ᵥ c := by
  funext i
  have he : (fun x => (S x *ᵥ c) i) =
      ∑ j, c j • (fun x => S x i j) := by
    funext x
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [meanVec, he, map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct, meanMat, of_apply, mul_comm]

/-- Right hand side of the second cohomological equation. -/
def source (S : Ω → Matrix ι ι 𝕜) (g ds : Ω → ι → 𝕜) (c : ι → 𝕜) (x : Ω) : ι → 𝕜 :=
  g x + S x *ᵥ (c + ds x)

theorem mean_source (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (S : Ω → Matrix ι ι 𝕜)
    (g ds : Ω → ι → 𝕜) (c : ι → 𝕜) :
    meanVec μ (source S g ds c) =
      meanVec μ (source S g ds 0) + meanMat μ S *ᵥ c := by
  have he : source S g ds c = source S g ds 0 + (fun x => S x *ᵥ c) := by
    funext x
    rw [source, Pi.add_apply, source, zero_add, add_comm c, mulVec_add, add_assoc]
  rw [he, ← meanMat_mulVec]
  funext i
  exact map_add μ (fun x => source S g ds 0 x i) (fun x => (S x *ᵥ c) i)

variable [DecidableEq ι]

/-- Only the mean twist needs to be invertible. -/
theorem existsUnique_constant (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (S : Ω → Matrix ι ι 𝕜)
    (g ds : Ω → ι → 𝕜) (hS : IsUnit (meanMat μ S).det) :
    ∃! c, meanVec μ (source S g ds c) = 0 := by
  let b := meanVec μ (source S g ds 0)
  let c := -((meanMat μ S)⁻¹ *ᵥ b)
  have hc := Geometry.twist_constant (meanMat μ S) b hS
  refine ⟨c, (mean_source μ S g ds c).trans hc, ?_⟩
  intro y hy
  rw [mean_source] at hy
  apply mulVec_injective_iff_isUnit.mpr (((meanMat μ S).isUnit_iff_isUnit_det).mpr hS)
  exact add_left_cancel (hy.trans hc.symm)

/-- Physical momentum increment at an old angle. -/
def shift (A : Matrix ι ι 𝕜) (η : ι → 𝕜) : ι → 𝕜 :=
  (Aᵀ)⁻¹ *ᵥ η

def velocity (A : Matrix ι ι 𝕜) (Hp ω : ι → 𝕜) : ι → 𝕜 :=
  A⁻¹ *ᵥ Hp - ω

def twist (A Hpp : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  A⁻¹ * Hpp * (Aᵀ)⁻¹

/-- E₁ and Hp₁ refer to the shifted momentum before changing angles. -/
def energyTail (E E₁ : 𝕜) (Hp v : ι → 𝕜) : 𝕜 :=
  E₁ - (E + Hp ⬝ᵥ v)

def gradientTail (Hp Hp₁ : ι → 𝕜) (Hpp : Matrix ι ι 𝕜) (v : ι → 𝕜) : ι → 𝕜 :=
  Hp₁ - (Hp + Hpp *ᵥ v)

theorem energy_split (A : Matrix ι ι 𝕜) (ω Hp c ds : ι → 𝕜) (m E E₁ : 𝕜)
    (hA : IsUnit A.det) (hs : ω ⬝ᵥ ds = -(E - m)) :
    E₁ = m + ω ⬝ᵥ c + (velocity A Hp ω ⬝ᵥ (c + ds) +
      energyTail E E₁ Hp (shift A (c + ds))) := by
  have hp : Hp = A *ᵥ (ω + velocity A Hp ω) := by
    rw [velocity, add_comm ω, sub_add_cancel, mulVec_mulVec,
      mul_nonsing_inv _ hA, one_mulVec]
  have hv : Aᵀ *ᵥ shift A (c + ds) = c + ds := by
    rw [shift, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose A hA), one_mulVec]
  rw [← Geometry.energy_residual A ω _ c ds _ Hp m (E - m) _ hp hv hs,
    add_comm m (E - m), sub_add_cancel, energyTail, add_comm _ (E₁ - _), sub_add_cancel]

theorem velocity_split (A Hpp : Matrix ι ι 𝕜) (ω Hp Hp₁ η : ι → 𝕜) :
    A⁻¹ *ᵥ Hp₁ =
      ω + (velocity A Hp ω + twist A Hpp *ᵥ η) +
        A⁻¹ *ᵥ gradientTail Hp Hp₁ Hpp (shift A η) := by
  rw [velocity, ← add_assoc, add_comm ω, sub_add_cancel, gradientTail,
    twist, shift, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add, ← mulVec_add,
    add_comm _ (Hp₁ - _), sub_add_cancel]

/-- Joint algebraic step. A is Dq, Hp and Hpp are momentum derivatives of
H on the old graph, and E is its energy. The first cohomological equation
is imposed on ds. The chosen c makes the second source have mean zero.
For any solution U = Du of the second equation and φ = id + u the two
identities below are exact. The same identities hold for independent U, φ
satisfying the displayed hypotheses. -/
theorem graph_step (μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜) (hμ : μ 1 = 1)
    (A Hpp : Ω → Matrix ι ι 𝕜) (E : Ω → 𝕜) (Hp ds : Ω → ι → 𝕜) (ω : ι → 𝕜)
    (hA : ∀ x, IsUnit (A x).det)
    (hS : IsUnit (meanMat μ (fun x => twist (A x) (Hpp x))).det)
    (hs : ∀ x, ω ⬝ᵥ ds x = -center μ E x) :
    let S := fun x => twist (A x) (Hpp x)
    let g := fun x => velocity (A x) (Hp x) ω
    ∃ c : ι → 𝕜,
      let h := source S g ds c
      let v := fun x => shift (A x) (c + ds x)
      meanVec μ h = 0 ∧
      ∀ (E₁ : Ω → 𝕜) (Hp₁ : Ω → ι → 𝕜) (φ : Ω → Ω) (U : Ω → Matrix ι ι 𝕜),
        (∀ x, IsUnit (1 + U x).det) →
        (∀ x, U x *ᵥ ω = h x) →
        center μ (E₁ ∘ φ) =
          center μ ((fun y => g y ⬝ᵥ (c + ds y) +
            energyTail (E y) (E₁ y) (Hp y) (v y)) ∘ φ) ∧
        (∀ x, velocity (A (φ x) * (1 + U x)) (Hp₁ (φ x)) ω =
          (1 + U x)⁻¹ *ᵥ (h (φ x) - h x +
            (A (φ x))⁻¹ *ᵥ gradientTail (Hp (φ x)) (Hp₁ (φ x)) (Hpp (φ x)) (v (φ x)))) := by
  intro S g
  obtain ⟨c, hc, _⟩ := existsUnique_constant μ S g ds hS
  refine ⟨c, hc, ?_⟩
  intro E₁ Hp₁ φ U hU hu
  constructor
  · apply center_after_comp μ hμ φ _ _ (μ E + ω ⬝ᵥ c)
    intro y
    exact energy_split (A y) ω (Hp y) c (ds y) (μ E) (E y) (E₁ y) (hA y) (hs y)
  · intro x
    rw [velocity, Matrix.mul_inv_rev, ← mulVec_mulVec,
      velocity_split (A (φ x)) (Hpp (φ x)) ω (Hp (φ x)) (Hp₁ (φ x)) (c + ds (φ x))]
    exact Geometry.angular_residual (U x) ω _ _ _ (hU x) (hu x)

end KAMGeneral.Step

end
end

/- KAMGeneral.Taylor -/
section

/-!
Quadratic estimates for scalar or vector momentum increments, with an
additional two-increment bound. The proof uses the mean value inequality
on the intersection of the original domain with a closed ball.
-/

namespace KAMGeneral.Taylor

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} {f : E → F} {D : E → E →L[𝕜] F} {x u v : E} {M : ℝ}

/-- At fixed x, the nonlinear remainder is Lipschitz in the increment with
a constant vanishing linearly with the size of the increments. -/
theorem remainder_sub (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, HasFDerivWithinAt f (D z) s z)
    (hM : 0 ≤ M) (hD : ∀ z ∈ s, ‖D z - D x‖ ≤ M * ‖z - x‖)
    (hu : x + u ∈ s) (hv : x + v ∈ s) :
    ‖(f (x + u) - f x - D x u) - (f (x + v) - f x - D x v)‖ ≤
      M * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  let r := max ‖u‖ ‖v‖
  let t := s ∩ Metric.closedBall x r
  have ht : Convex ℝ t := hs.inter (convex_closedBall x r)
  have hx : x + u ∈ t := ⟨hu, by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact le_max_left _ _⟩
  have hy : x + v ∈ t := ⟨hv, by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact le_max_right _ _⟩
  have hb : ∀ z ∈ t, ‖D z - D x‖ ≤ M * r := by
    intro z hz
    apply (hD z hz.1).trans
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hz.2) hM
  have h := ht.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hf z hz.1).mono Set.inter_subset_left) hb hy hx
  rw [add_sub_add_left_eq_sub, map_sub] at h
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right]
  exact h

/-- Real or complex Fréchet derivatives, with a scalar or vector output. -/
theorem quadratic (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, HasFDerivWithinAt f (D z) s z)
    (hM : 0 ≤ M) (hD : ∀ z ∈ s, ‖D z - D x‖ ≤ M * ‖z - x‖)
    (hx : x ∈ s) (hu : x + u ∈ s) :
    ‖f (x + u) - f x - D x u‖ ≤ M * ‖u‖ ^ 2 := by
  have h := remainder_sub hs hf hM hD hu (v := 0) (by rwa [add_zero])
  simpa only [add_zero, sub_self, map_zero, sub_zero, norm_zero,
    max_eq_left (norm_nonneg u), sq, mul_assoc] using h

/-- A bound on the second derivative gives the needed Lipschitz estimate. -/
theorem quadratic_of_second (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, HasFDerivWithinAt f (D z) s z)
    {D₂ : E → E →L[𝕜] (E →L[𝕜] F)}
    (h₂ : ∀ z ∈ s, HasFDerivWithinAt D (D₂ z) s z)
    (hM : 0 ≤ M) (hb : ∀ z ∈ s, ‖D₂ z‖ ≤ M)
    (hx : x ∈ s) (hu : x + u ∈ s) :
    ‖f (x + u) - f x - D x u‖ ≤ M * ‖u‖ ^ 2 :=
  quadratic hs hf hM
    (fun _ hz => hs.norm_image_sub_le_of_norm_hasFDerivWithin_le h₂ hb hx hz) hx hu

open Matrix

variable {ι : Type*} [Fintype ι] {U : Set (ι → 𝕜)} {p w : ι → 𝕜}

/-- The scalar tail in Step.graph_step at fixed position and varying momentum. -/
theorem energyTail_le {H : (ι → 𝕜) → 𝕜} {DH : (ι → 𝕜) → (ι → 𝕜) →L[𝕜] 𝕜}
    (hU : Convex ℝ U) (hf : ∀ z ∈ U, HasFDerivWithinAt H (DH z) U z)
    (hM : 0 ≤ M) (hD : ∀ z ∈ U, ‖DH z - DH p‖ ≤ M * ‖z - p‖)
    (hp : p ∈ U) (hw : p + w ∈ U) {Hp : ι → 𝕜} (hHp : DH p w = Hp ⬝ᵥ w) :
    ‖Step.energyTail (H p) (H (p + w)) Hp w‖ ≤ M * ‖w‖ ^ 2 := by
  rw [Step.energyTail, ← hHp, ← sub_sub]
  exact quadratic hU hf hM hD hp hw

/-- The gradient tail in Step.graph_step, for the vector function Hp. -/
theorem gradientTail_le {Hp : (ι → 𝕜) → (ι → 𝕜)}
    {DHp : (ι → 𝕜) → (ι → 𝕜) →L[𝕜] (ι → 𝕜)}
    (hU : Convex ℝ U) (hf : ∀ z ∈ U, HasFDerivWithinAt Hp (DHp z) U z)
    (hM : 0 ≤ M) (hD : ∀ z ∈ U, ‖DHp z - DHp p‖ ≤ M * ‖z - p‖)
    (hp : p ∈ U) (hw : p + w ∈ U) {Hpp : Matrix ι ι 𝕜}
    (hHpp : DHp p w = Hpp *ᵥ w) :
    ‖Step.gradientTail (Hp p) (Hp (p + w)) Hpp w‖ ≤ M * ‖w‖ ^ 2 := by
  rw [Step.gradientTail, ← hHpp, ← sub_sub]
  exact quadratic hU hf hM hD hp hw

end KAMGeneral.Taylor

end

/- KAMGeneral.Nonlinear -/
section

/-! Concrete nonlinear bounds for Wiener synthesis. The domain shrinks
explicitly in order to control the derivative and accommodate the shift. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor KAMGeneral.Compose

variable {d : ℕ} {r ρ σ δ : ℝ} {z a : Point d}

theorem strip_convex (d : ℕ) (r : ℝ) : Convex ℝ (strip d r) := by
  intro x hx y hy a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, smul_eq_mul]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h : max |(x j).im| |(y j).im| < r := max_lt (hx j) (hy j)
  refine lt_of_le_of_lt ?_ h
  conv_rhs => rw [← one_mul (max _ _), ← hab, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

theorem strip_shift (hz : z ∈ strip d (r - δ)) (ha : ‖a‖ ≤ δ) : z + a ∈ strip d r := by
  intro j
  rw [Pi.add_apply, Complex.add_im]
  refine (abs_add_le _ _).trans_lt ?_
  have hb := (Complex.abs_im_le_norm (a j)).trans ((norm_le_pi_norm a j).trans ha)
  exact (add_lt_add_of_lt_of_le (hz j) hb).trans_eq (sub_add_cancel _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : Mode d → E}

/-- Use the strip derivative to give the spatial Lipschitz constant. -/
theorem Wiener.spatial (hf : Wiener ρ f) (hσ : 0 < σ) :
    LocalLip (strip d (ρ - σ)) (synth f) (loss 1 σ * size ρ f) := by
  intro x hx y hy
  have hd := fun z (hz : z ∈ strip d (ρ - σ)) =>
    (hf.derivative hσ hz).hasFDerivWithinAt (s := strip d (ρ - σ))
  have hb := fun z (hz : z ∈ strip d (ρ - σ)) =>
    ((hf.grad_estimate hσ).1.norm_synth hz).trans (hf.grad_estimate hσ).2
  exact (strip_convex d _).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hy hx

/-- No derivative or remainder estimate is postulated here. -/
theorem Wiener.quadratic (hf : Wiener ρ f) (hσ : 0 < σ)
    (hz : z ∈ strip d (ρ - σ - σ - δ)) (hδ : 0 ≤ δ) (ha : ‖a‖ ≤ δ) :
    ‖synth f (z+a) - synth f z - fderiv ℂ (synth f) z a‖ ≤
      loss 1 σ ^ 2 * size ρ f * ‖a‖ ^ 2 := by
  have hh := hf.grad_estimate hσ
  have h₂ := hh.1.grad_estimate hσ
  have hx := mem_larger hz (sub_le_self _ hδ)
  rw [(hf.derivative hσ (mem_larger hx (sub_le_self _ hσ.le))).fderiv]
  refine Taylor.quadratic_of_second (strip_convex d (ρ-σ-σ))
    (D := synth (grad f)) (D₂ := synth (grad (grad f))) ?_ ?_
    (mul_nonneg (sq_nonneg _) (nonneg_size ρ f)) ?_ hx (strip_shift hz ha)
  · exact fun _ hy => (hf.derivative hσ (mem_larger hy (sub_le_self _ hσ.le))).hasFDerivWithinAt
  · exact fun _ hy => (hh.1.derivative hσ hy).hasFDerivWithinAt
  · intro y hy
    rw [sq, mul_assoc]
    exact (h₂.1.norm_synth hy).trans
      (h₂.2.trans (mul_le_mul_of_nonneg_left hh.2 (loss_pos zero_lt_one hσ).le))

variable {P : Type*} [PseudoMetricSpace P] {F G U V γ : ℝ}
    {c : P → Mode d → E} {u : P → Point d → Point d}

/-- Coefficient bounds for a Lipschitz family. The parameter space can be
a closed set of nonresonant frequencies. -/
structure CoeffBounds (ρ : ℝ) (c : P → Mode d → E) (F G : ℝ) : Prop where
  abs : ∀ p, Wiener ρ (c p)
  sup : ∀ p, size ρ (c p) ≤ F
  param : ∀ p q, size ρ (c p - c q) ≤ G * dist p q

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem Wiener.sub {g : Mode d → E} (hf : Wiener ρ f) (hg : Wiener ρ g) :
    Wiener ρ (f - g) := by
  unfold Wiener at *
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _)) ?_ (hf.add hg)
  intro k
  rw [Pi.sub_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le

theorem CoeffBounds.on_strip (h : CoeffBounds ρ c F G) (hr : r ≤ ρ) :
    Bounds (strip d r) (fun p => synth (c p)) F G := by
  constructor
  · exact fun p _ hx => ((h.abs p).norm_synth (mem_larger hx hr)).trans (h.sup p)
  · intro p q x hx
    have hx' := mem_larger hx hr
    rw [← (h.abs p).synth_sub (h.abs q) hx']
    exact (((h.abs p).sub (h.abs q)).norm_synth hx').trans (h.param p q)

theorem CoeffBounds.local (h : CoeffBounds ρ c F G) (hσ : 0 < σ) (p : P) :
    LocalLip (strip d (ρ - σ)) (synth (c p)) (loss 1 σ * F) := by
  intro x hx y hy
  exact ((h.abs p).spatial hσ _ hx _ hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.sup p) (loss_pos zero_lt_one hσ).le) (norm_nonneg _))

theorem CoeffBounds.difference (h : CoeffBounds ρ c F G) (hσ : 0 < σ) (p q : P) :
    LocalLip (strip d (ρ - σ)) (fun z => synth (c p) z - synth (c q) z)
      (loss 1 σ * G * dist p q) := by
  intro x hx y hy
  dsimp only
  rw [← (h.abs p).synth_sub (h.abs q) (mem_larger hx (sub_le_self _ hσ.le)),
      ← (h.abs p).synth_sub (h.abs q) (mem_larger hy (sub_le_self _ hσ.le)),
      mul_assoc (loss 1 σ) G]
  exact (((h.abs p).sub (h.abs q)).spatial hσ _ hx _ hy).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.param p q) (loss_pos zero_lt_one hσ).le)
      (norm_nonneg _))

/-- Quantitative composition loss. Neither spatial Lipschitz bounds nor
a strip image hypothesis are needed once the coefficients and shift are controlled. -/
theorem CoeffBounds.increment (h : CoeffBounds ρ c F G) (hσ : 0 < σ)
    (hu : Bounds (strip d (ρ - σ - δ)) u U V) (hU : U ≤ δ) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hγ : 0 ≤ γ) (hV : 0 ≤ V) :
    Weighted (strip d (ρ - σ - δ))
      (fun p x => synth (c p) (x + u p x) - synth (c p) x) γ
      (loss 1 σ * (F + γ * G) * (U + γ * V)) := by
  have hc := (loss_pos zero_lt_one hσ).le
  rw [show loss 1 σ * (F + γ * G) = loss 1 σ * F + γ * (loss 1 σ * G) by ring]
  exact increment_weighted (f := fun p => synth (c p)) hu
    (fun _ hx => mem_larger hx (sub_le_self _ hδ)) (h.local hσ)
    (mul_nonneg hc hF) (mul_nonneg hc hG) (h.difference hσ)
    (fun p x hx => strip_shift hx ((hu.sup p x hx).trans hU)) hγ hV

end KAMGeneral.Band


end
end

/- KAMGeneral.Identity -/
section

/-!
Uniqueness of a holomorphic extension from the real slice.
For a prescribed z, the complex line through its real and imaginary parts
contains z at parameter i. Convexity gives a connected parameter domain.
-/

namespace KAMGeneral.Band

open KAMGeneral.Divisor

/-- The real points near zero already determine a holomorphic function on
a connected open set containing the real axis. -/
theorem line_identity {s : Set ℂ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hR : ∀ t : ℝ, (t : ℂ) ∈ s) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s)
    (he : ∀ t : ℝ, f t = g t) : Set.EqOn f g s := by
  have hz : (0 : ℂ) ∈ s := by simpa only [Complex.ofReal_zero] using hR 0
  refine (hf.analyticOnNhd hs).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd hs) hconn hz (Metric.mem_closure_iff.mpr ?_)
  intro ε hε
  refine ⟨((ε / 2 : ℝ) : ℂ), ⟨he _, Complex.ofReal_ne_zero.mpr (half_pos hε).ne'⟩, ?_⟩
  rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

theorem strip_open (d : ℕ) (ρ : ℝ) : IsOpen (strip d ρ) := by
  rw [strip, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (Complex.continuous_im.comp (continuous_apply j)).abs continuous_const

/-- Equality on the whole real slice implies equality throughout the strip.
No additional positivity assumption is needed, even in dimension zero. -/
theorem polystrip_identity {d : ℕ} {ρ : ℝ} {F G : Point d → ℂ}
    (hf : DifferentiableOn ℂ F (strip d ρ)) (hg : DifferentiableOn ℂ G (strip d ρ))
    (he : ∀ θ : Frequency d, F (lift θ) = G (lift θ)) :
    Set.EqOn F G (strip d ρ) := by
  intro z hz
  let x : Frequency d := fun j => (z j).re
  let y : Frequency d := fun j => (z j).im
  let L : ℂ → Point d := fun t => lift x + t • lift y
  let s := L ⁻¹' strip d ρ
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hs : IsOpen s := (strip_open d ρ).preimage hL.continuous
  have hc : Convex ℝ s := by
    intro t ht u hu a b ha hb hab
    have hlin : L (a • t + b • u) = a • L t + b • L u := by
      simp only [L, add_smul, smul_assoc, smul_add]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    change L (a • t + b • u) ∈ strip d ρ
    rw [hlin]
    exact strip_convex d ρ ht hu ha hb hab
  have hreal (t : ℝ) : L t = lift (fun j => x j + t * y j) := by
    funext j
    simp only [L, lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul]
  have hR (t : ℝ) : (t : ℂ) ∈ s := by
    change L t ∈ strip d ρ
    rw [hreal]
    intro j
    simp only [lift, Complex.ofReal_im, abs_zero]
    exact (abs_nonneg _).trans_lt (hz j)
  have hi : L Complex.I = z := by
    funext j
    simp only [L, x, y, lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, Complex.re_add_im]
  have hm : Set.MapsTo L s (strip d ρ) := fun _ ht => ht
  have hfg : Set.EqOn (F ∘ L) (G ∘ L) s := by
    apply line_identity hs hc.isPreconnected hR
      (hf.comp hL.differentiableOn hm) (hg.comp hL.differentiableOn hm)
    intro t
    rw [Function.comp_apply, Function.comp_apply, hreal]
    exact he _
  have hi' : Complex.I ∈ s := by
    change L Complex.I ∈ strip d ρ
    rwa [hi]
  simpa only [Function.comp_apply, hi] using hfg hi'

end KAMGeneral.Band

end

/- KAMGeneral.MeanAnalytic -/
section

/-!
Holomorphy of an average over a finite measure space. The derivative of each
slice is measurable by difference quotients and locally bounded by Cauchy's
estimate, so the required domination holds on a common smaller disk.
-/

namespace KAMGeneral.MeanAnalytic

open MeasureTheory Metric Filter
open scoped Topology

/-- The parameter derivative is measurable without assuming joint measurability. -/
theorem measurable_slice_deriv {X : Type*} [MeasurableSpace X] {s : Set ℂ}
    (hs : IsOpen s) (F : ℂ → X → ℂ) (hm : ∀ z ∈ s, Measurable (F z))
    (hf : ∀ x, DifferentiableOn ℂ (fun z => F z x) s) {z : ℂ} (hz : z ∈ s) :
    Measurable (fun x => deriv (fun w => F w x) z) := by
  classical
  let q (w : ℂ) (x : X) := if w ∈ s then (F w x - F z x) / (w - z) else 0
  refine measurable_of_tendsto_metrizable' (f := q) (𝓝[≠] z) ?_ ?_
  · intro w
    by_cases hw : w ∈ s
    · simp only [q, if_pos hw]
      exact ((hm w hw).sub (hm z hz)).div_const (w - z)
    · simp only [q, if_neg hw]
      exact measurable_const
  · refine tendsto_pi_nhds.mpr ?_
    intro x
    refine ((hf x).differentiableAt (hs.mem_nhds hz)).hasDerivAt.tendsto_slope.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz)] with w hw
    simp only [slope_def_field, q, if_pos hw]

/-- Differentiation commutes with the integral at each interior point. -/
theorem average_hasDerivAt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {s : Set ℂ} (hs : IsOpen s) (F : ℂ → X → ℂ)
    (hm : ∀ z ∈ s, Measurable (F z)) (hf : ∀ x, DifferentiableOn ℂ (fun z => F z x) s)
    {M : ℝ} (hb : ∀ z ∈ s, ∀ x, ‖F z x‖ ≤ M) {z : ℂ} (hz : z ∈ s) :
    HasDerivAt (fun w => ∫ x, F w x ∂μ) (∫ x, deriv (fun w => F w x) z ∂μ) z := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hz)
  have hlocal (w : ℂ) (hw : w ∈ ball z (ε / 2)) : closedBall w (ε / 2) ⊆ s := by
    refine (closedBall_subset_ball' ?_).trans hsub
    exact (add_lt_add_right (mem_ball.mp hw) (ε / 2)).trans_eq (add_halves ε)
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ := by
    filter_upwards [hs.mem_nhds hz] with w hw
    exact (hm w hw).aestronglyMeasurable
  have hint : Integrable (F z) μ :=
    (integrable_const M).mono' (hm z hz).aestronglyMeasurable (Eventually.of_forall (hb z hz))
  have hderiv : ∀ x, ∀ w ∈ ball z (ε / 2), ‖deriv (fun u => F u x) w‖ ≤ M / (ε / 2) := by
    intro x w hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hε)
      ((hf x).diffContOnCl_ball (hlocal w hw))
      (fun u hu => hb u (hlocal w hw (sphere_subset_closedBall hu)) x)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun w x => deriv (fun u => F u x) w)
    (bound := fun _ => M / (ε / 2)) (ball_mem_nhds z (half_pos hε)) hmeas hint
    (measurable_slice_deriv hs F hm hf hz).aestronglyMeasurable
    (Eventually.of_forall hderiv) (integrable_const _) ?_).2
  refine Eventually.of_forall ?_
  intro x w hw
  exact ((hf x).differentiableAt
    (hs.mem_nhds (hlocal w hw (mem_closedBall_self (half_pos hε).le)))).hasDerivAt

theorem average_diff {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {s : Set ℂ} (hs : IsOpen s) (F : ℂ → X → ℂ) (hm : ∀ z ∈ s, Measurable (F z))
    (hf : ∀ x, DifferentiableOn ℂ (fun z => F z x) s) {M : ℝ}
    (hb : ∀ z ∈ s, ∀ x, ‖F z x‖ ≤ M) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) s :=
  fun _ hz => (average_hasDerivAt μ hs F hm hf hb hz).differentiableAt.differentiableWithinAt

end KAMGeneral.MeanAnalytic

end

/- KAMGeneral.Shift -/
section

/-! Analytically continue the real translation law into the complex strip.
The integral is a Haar probability integral. No contour-shift identity
or coefficient estimate is assumed. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor UnitAddTorus MeasureTheory
variable {d : ℕ} {ρ M : ℝ} {F : Point d → ℂ} {z : Point d}

structure Regular (ρ : ℝ) (F : Point d → ℂ) : Prop where
  periodic : Periodic F
  hol : DifferentiableOn ℂ F (strip d ρ)

def sectionAt (F : Point d → ℂ) (z : Point d) (x : Tor d) : ℂ :=
  F (lift (Function.surjInv (wrap_surjective d) x) + z)

def modes (F : Point d → ℂ) : Mode d → ℂ :=
  mFourierCoeff (sectionAt F 0)

theorem Periodic.on_trace (hp : Periodic F) (z : Point d) (θ : Frequency d) :
    sectionAt F z (wrap θ) = F (lift θ + z) :=
  hp.trace_eq z (Function.surjInv_eq (wrap_surjective d) (wrap θ))

theorem Regular.continuous_trace (h : Regular ρ F) (hz : z ∈ strip d ρ) :
    Continuous (sectionAt F z) := by
  obtain ⟨f, hf⟩ := trace_exists h.periodic h.hol.continuousOn hz
  have he : sectionAt F z = f := by
    funext x
    obtain ⟨θ,rfl⟩ := wrap_surjective d x
    exact (h.periodic.on_trace z θ).trans (hf θ).symm
  rw [he]
  exact f.continuous

theorem zero_mem (d : ℕ) (hρ : 0 < ρ) : (0 : Point d) ∈ strip d ρ := by
  intro j
  simpa only [Pi.zero_apply, Complex.zero_im, abs_zero] using hρ

theorem Periodic.translated (hp : Periodic F) (θ : Frequency d) (k : Mode d) :
    mFourierCoeff (sectionAt F (lift θ)) k = plane k (lift θ) * modes F k := by
  have ht : sectionAt F (lift θ) = fun x => sectionAt F 0 (x + wrap θ) := by
    funext x
    obtain ⟨v,rfl⟩ := wrap_surjective d x
    rw [hp.on_trace, ← wrap_add, hp.on_trace, add_zero]
    have hl : lift (v + θ) = lift v + lift θ := by
      funext j
      simp only [lift, Pi.add_apply, Complex.ofReal_add]
    rw [hl]
  rw [ht, translate_coeff, unit_wave, modes]

/-- The identity holds all the way out to every admissible imaginary shift. -/
theorem Regular.shift (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ x ∈ strip d ρ, ‖F x‖ ≤ M) (v : Frequency d) (k : Mode d)
    {t : ℂ} (ht : t • lift v ∈ strip d ρ) :
    mFourierCoeff (sectionAt F (t • lift v)) k =
      plane k (t • lift v) * modes F k := by
  let L : ℂ → Point d := fun u => u • lift v
  let s := L ⁻¹' strip d ρ
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hs : IsOpen s := (open_strip d ρ).preimage hL.continuous
  have hc : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y) • lift v ∈ strip d ρ
    rw [add_smul, smul_assoc, smul_assoc]
    exact strip_convex d ρ hx hy ha hb hab
  have hv (u : ℝ) : L u = lift (u • v) := by
    funext j
    simp only [L, lift, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hr (u : ℝ) : (u : ℂ) ∈ s := by
    change L u ∈ strip d ρ
    rw [hv]
    simpa only [add_zero] using lift_add_mem (zero_mem d hρ) (u • v)
  let J := fun u x => mFourier (-k) x * sectionAt F (L u) x
  have hj : DifferentiableOn ℂ (fun u => mFourierCoeff (sectionAt F (L u)) k) s := by
    change DifferentiableOn ℂ (fun u => ∫ x, J u x ∂torusMeasure d) s
    refine MeanAnalytic.average_diff (torusMeasure d) hs J ?_ ?_ (M := M) ?_
    · intro u hu
      exact ((mFourier (-k)).continuous.mul (h.continuous_trace hu)).measurable
    · intro x
      let a := lift (Function.surjInv (wrap_surjective d) x)
      have ha : Differentiable ℂ (fun u => a + L u) := differentiable_const _ |>.add hL
      have he : Set.MapsTo (fun u => a + L u) s (strip d ρ) :=
        fun _ hu => lift_add_mem hu (Function.surjInv (wrap_surjective d) x)
      exact (differentiableOn_const (mFourier (-k) x)).mul
        (h.hol.comp ha.differentiableOn he)
    · intro u hu x
      unfold J
      rw [norm_mul, char_norm, one_mul]
      exact hb _ (lift_add_mem hu _)
  have hd : DifferentiableOn ℂ (fun u => plane k (L u) * modes F k) s := by
    unfold plane
    exact (((phase k).differentiable.comp hL).cexp.mul_const _).differentiableOn
  exact line_identity hs hc.isPreconnected hr hj hd
    (fun u => by rw [hv]; exact h.periodic.translated _ k) ht

end KAMGeneral.Band


end
end
