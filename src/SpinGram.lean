import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed Gram dynamics and the reduced polar rates at positive transverse radius. -/
noncomputable section

namespace KAMSpin

structure Spin where
  D : ℝ
  R : ℝ
  I : ℝ

def spinNormSq (s : Spin) : ℝ := s.D^2 + s.R^2 + s.I^2

def transverseSq (s : Spin) : ℝ := s.R^2 + s.I^2

/-- With inner products linear in the second slot, `I = -2 Im ⟪x₀,x₁⟫`.
The signed equation is `ṡ = -4 Fₛ × s` in the order `D, R, I`. -/
def gramRate (g s : Spin) : Spin :=
  ⟨-4 * (g.R*s.I - g.I*s.R),
   -4 * (g.I*s.D - g.D*s.I),
   -4 * (g.D*s.R - g.R*s.D)⟩

theorem polarizationRate_zero (g s : Spin) :
    2 * (s.D*(gramRate g s).D + s.R*(gramRate g s).R + s.I*(gramRate g s).I) = 0 := by
  simp only [gramRate]
  ring

/-- Polar velocity of `R+iI` determined by its algebraic velocity.
The coordinate identity below is restricted to a nonzero transverse radius. -/
def angleRate (s v : Spin) : ℝ := (s.R*v.I - s.I*v.R) / transverseSq s

theorem gram_angleRate (g s : Spin) (hρ : 0 < transverseSq s) :
    angleRate s (gramRate g s) = -4*g.D + 4*s.D*(g.R*s.R + g.I*s.I) / transverseSq s := by
  have h := ne_of_gt hρ
  unfold angleRate gramRate
  field_simp [h] <;> unfold transverseSq <;> ring

/-- The two derivatives of the perturbation after taking the polar slice
and multiplying the reduced Hamiltonian by `-4`. -/
def perturbAngle (P s : Spin) : ℝ := -4 * (-P.R*s.I + P.I*s.R)

def perturbAction (P s : Spin) : ℝ :=
  -4 * (P.D - s.D*(P.R*s.R + P.I*s.I) / transverseSq s)

def energyGradient (η β ε : ℝ) (P s : Spin) : Spin :=
  ⟨(-η + β*s.D)/4 + ε*P.D, ε*P.R, ε*P.I⟩

theorem reduced_rates (η β ε : ℝ) (P s : Spin) (hρ : 0 < transverseSq s) :
    let v := gramRate (energyGradient η β ε P s) s
    v.D = -ε * perturbAngle P s ∧
      angleRate s v = η - β*s.D + ε*perturbAction P s := by
  dsimp only
  constructor
  · unfold gramRate energyGradient perturbAngle
    ring
  · rw [gram_angleRate _ _ hρ]
    unfold energyGradient perturbAction
    field_simp [ne_of_gt hρ] <;> unfold transverseSq <;> ring

/-- The original v40 perturbation has derivative `m*f` in the `R` channel. -/
theorem original_actionRate (η β ε m f : ℝ) (s : Spin) :
    (gramRate (energyGradient η β ε ⟨0,m*f,0⟩ s) s).D = -4*ε*m*f*s.I := by
  unfold gramRate energyGradient
  ring

def beta : ℝ := 2 + Real.sqrt 2

theorem beta_bounds : (3:ℝ) < beta ∧ beta < 4 := by
  have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have h₁ : (1:ℝ) < Real.sqrt 2 := by
    by_contra hh
    have h := le_of_not_gt hh
    have hsq := pow_le_pow_left₀ hn h 2
    norm_num at hsq
    linarith only [hs,hsq]
  have h₂ : Real.sqrt 2 < (2:ℝ) := by
    by_contra hh
    have h := le_of_not_gt hh
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
    norm_num at hsq
    linarith only [hs,hsq]
  unfold beta
  constructor <;> linarith only [h₁,h₂]

def unperturbedFrequency (η D : ℝ) : ℝ := η - beta*D

theorem twist_difference (η D₁ D₂ : ℝ) :
    unperturbedFrequency η D₂ - unperturbedFrequency η D₁ = -beta*(D₂-D₁) := by
  unfold unperturbedFrequency
  ring

theorem twist_strong (η : ℝ) {D₁ D₂ : ℝ} (h : D₁ < D₂) :
    unperturbedFrequency η D₂ - unperturbedFrequency η D₁ < -3*(D₂-D₁) := by
  rw [twist_difference]
  exact mul_lt_mul_of_pos_right (neg_lt_neg beta_bounds.1) (sub_pos.mpr h)

theorem twist_solve (η ν : ℝ) : unperturbedFrequency η ((η-ν)/beta) = ν := by
  have hb : beta ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 3).trans beta_bounds.1)
  unfold unperturbedFrequency
  field_simp [hb] <;> ring

/-- Determinant of `(m 1 + D S₁ + R S₂ + I S₃)/2` in the signed Gram coordinates. -/
def gramDet (m : ℝ) (s : Spin) : ℝ :=
  ((m+s.R)/2)*((m-s.R)/2) - (s.D/2)^2 - (s.I/2)^2

theorem gramDet_formula (m : ℝ) (s : Spin) : gramDet m s = (m^2 - spinNormSq s)/4 := by
  unfold gramDet spinNormSq
  ring

theorem gram_massCone (m : ℝ) (s : Spin) : 0 ≤ gramDet m s ↔ spinNormSq s ≤ m^2 := by
  rw [gramDet_formula]
  constructor <;> intro h <;> linarith only [h]

theorem gram_diagonal_nonnegative (m : ℝ) (s : Spin) (hm : 0 ≤ m)
    (hdet : 0 ≤ gramDet m s) : 0 ≤ (m+s.R)/2 ∧ 0 ≤ (m-s.R)/2 := by
  have hcone := (gram_massCone m s).mp hdet
  have hR₁ : s.R ≤ m := by
    by_contra hh
    have h := lt_of_not_ge hh
    have hp : 0 < (s.R-m)*(s.R+m) := mul_pos (sub_pos.mpr h) (by linarith only [h,hm])
    unfold spinNormSq at hcone
    nlinarith only [hp,hcone,sq_nonneg s.D,sq_nonneg s.I]
  have hR₂ : -m ≤ s.R := by
    by_contra hh
    have h := lt_of_not_ge hh
    have hp : 0 < (-s.R-m)*(-s.R+m) := mul_pos (by linarith only [h]) (by linarith only [h,hm])
    unfold spinNormSq at hcone
    nlinarith only [hp,hcone,sq_nonneg s.D,sq_nonneg s.I]
  constructor <;> linarith only [hR₁,hR₂]

theorem gram_transverse (r : ℝ) (s : Spin) (hs : spinNormSq s = r^2) :
    transverseSq s = r^2 - s.D^2 := by
  unfold spinNormSq at hs
  unfold transverseSq
  linarith only [hs]

theorem split_mass (m r : ℝ) (hr : 0 ≤ r) (hm : r ≤ m) :
    0 ≤ (m+r)/2 ∧ 0 ≤ (m-r)/2 ∧
      (m+r)/2 + (m-r)/2 = m ∧ (m+r)/2 - (m-r)/2 = r := by
  constructor
  · linarith only [hr,hm]
  constructor
  · linarith only [hm]
  exact ⟨by ring,by ring⟩

end KAMSpin
