import EndpointRay
import EndpointLattice
import Mathlib.Data.Finsupp.Encodable

/-! Explicit linear measure budget for countably many forcing modes and
iterates. The number of possible spatial indices is charged separately. -/
noncomputable section
open MeasureTheory Set KAMModeSums
open scoped BigOperators ENNReal

namespace KAMEndpoint

def rayBudget {κ : Type} (N : κ → ℕ) (p : κ → ℝ) (γ : ℝ) (n : ℕ) (k : κ) : ℝ :=
  γ * (1 / (index n)^2) * p k / (index (N k))^2

private theorem indexFactor {i : ℕ} : 1 / (index i)^2 ≤ 1 := by
  have h : 1 ≤ (index i)^2 := one_le_pow₀ (index_one_le i)
  exact (div_le_iff₀ (pow_pos (index_pos i) 2)).mpr (by simpa only [one_mul] using h)

private theorem rayBudget_range {κ : Type} {N : κ → ℕ} {p : κ → ℝ} {γ : ℝ} {k : κ}
    {n : ℕ} (hg : 0 ≤ γ) (hp : 0 ≤ p k) (hp' : p k ≤ 1) :
    rayBudget N p γ n k ∈ Icc 0 γ := by
  have hi := index_pos n
  have hj := index_pos (N k)
  have h₁ : 0 ≤ γ * (1/(index n)^2) := by positivity
  have h₂ : γ * (1/(index n)^2) ≤ γ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (indexFactor (i := n)) hg
  have h₃ : γ * (1/(index n)^2) * p k ≤ γ * (1/(index n)^2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp' h₁
  unfold rayBudget
  refine ⟨by positivity, (div_le_iff₀ (pow_pos hj 2)).mpr ?_⟩
  exact (h₃.trans h₂).trans (le_mul_of_one_le_right hg (one_le_pow₀ (index_one_le _)))

private theorem rayBudget_cost {κ : Type} {N : κ → ℕ} {p : κ → ℝ} {γ : ℝ} {k : κ}
    {n : ℕ} (hg : 0 ≤ γ) (hp : 0 ≤ p k) :
    (N k:ℝ)^2 * rayBudget N p γ n k ≤ (γ * (1/(index n)^2)) * p k := by
  have hi := index_pos n
  have hj := index_pos (N k)
  have hh : (N k:ℝ) ≤ index (N k) := le_add_of_nonneg_right zero_le_one
  unfold rayBudget
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hj 2)).mpr
  rw [mul_comm ((N k:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2) (by positivity)

def rayExclusion {κ : Type} (B : ℕ → Set ℝ) (a : ℕ → ℝ) (d : ℕ → ℕ → ℝ → ℝ)
    (ω : κ → ℝ) (N : κ → ℕ) (p : κ → ℝ) (γ : ℝ) : Set ℝ :=
  ⋃ n, badRay (fun _ => B n) a (fun _ => d n) ω (rayBudget N p γ n)

variable {a w : ℕ → ℝ} {d : ℕ → ℕ → ℝ → ℝ} {B : ℕ → Set ℝ} {c γ : ℝ}

theorem rayExclusion_bound {κ : Type} [Countable κ] {ω p : κ → ℝ} {N : κ → ℕ} {D : ℝ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i)
    (hgap : GapCondition a w c) (hd : ∀ n, SpectralCorrection w c (B n) (d n))
    (hB : ∀ n, ∀ α ∈ B n, 1 ≤ α)
    (hN : ∀ k i, w i ≤ 4*|ω k|/c → i < N k)
    (hg : 0 ≤ γ) (hg' : γ ≤ c/4)
    (hp₀ : ∀ k, 0 ≤ p k) (hp₁ : ∀ k, p k ≤ 1)
    (hs : Summable p) (hD : (∑' k, p k) ≤ D) :
    volume (rayExclusion B a d ω N p γ) ≤ ENNReal.ofReal (16*γ*D/c) := by
  have hD₀ : 0 ≤ D := (tsum_nonneg hp₀).trans hD
  let T := 8/c*γ*D
  have hT : 0 ≤ T := by unfold T; positivity
  let A (n : ℕ) := badRay (fun _ => B n) a (fun _ => d n) ω (rayBudget N p γ n)
  have hstep (n : ℕ) : volume (A n) ≤ ENNReal.ofReal (T * (1/(index n)^2)) := by
    have hi := index_pos n
    have hr (k : κ) : rayBudget N p γ n k ∈ Icc 0 γ :=
      rayBudget_range hg (hp₀ k) (hp₁ k)
    have hn (k : κ) : 0 ≤ (N k:ℝ)^2 * rayBudget N p γ n k :=
      mul_nonneg (sq_nonneg _) (hr k).1
    have hm (k : κ) : (N k:ℝ)^2 * rayBudget N p γ n k ≤ γ * (1/(index n)^2) * p k :=
      rayBudget_cost hg (hp₀ k)
    have hv := hs.mul_left (γ * (1/(index n)^2))
    have hs' := Summable.of_nonneg_of_le hn hm hv
    apply (badRay_bound (B := fun _ => B n) (d := fun _ => d n)
      (r := rayBudget N p γ n) (ω := ω) hc hw hw₁ hgap (fun _ => hd n) (fun _ => hB n)
      (fun k => (hr k).1) (fun k => (hr k).2.trans hg') hN hs').trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (8/c) * ∑' k, γ * (1/(index n)^2) * p k :=
        mul_le_mul_of_nonneg_left (hs'.tsum_le_tsum hm hv) (by positivity)
      _ ≤ (8/c) * (γ * (1/(index n)^2) * D) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity))
          (by positivity)
      _ = _ := by unfold T; ring
  have hnn (n : ℕ) : 0 ≤ T * (1/(index n)^2) :=
    mul_nonneg hT (div_nonneg zero_le_one (sq_nonneg _))
  have hh : Summable (fun n => 1/(index n)^2) ∧
      (∑' n, 1/(index n)^2) ≤ (2:ℝ) :=
    ⟨(index_power_sum 1 (by decide)).1,
      (index_power_sum 1 (by decide)).2.trans_eq (by norm_num)⟩
  calc
    _ ≤ ∑' n, volume (A n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (T * (1/(index n)^2)) := ENNReal.tsum_le_tsum hstep
    _ = ENNReal.ofReal (∑' n, T * (1/(index n)^2)) :=
      (ENNReal.ofReal_tsum_of_nonneg hnn (hh.1.mul_left T)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hh.2 hT).trans_eq (by unfold T; ring)

/-- Countably many angular frequencies, modes and iterative diagonals.
The spectral weight is allowed to grow nonpolynomially. -/
theorem lattice_ray_bound {ω : (ℕ →₀ ℤ) → ℝ} {N : (ℕ →₀ ℤ) → ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i)
    (hgap : GapCondition a w c) (hd : ∀ n, SpectralCorrection w c (B n) (d n))
    (hB : ∀ n, ∀ α ∈ B n, 1 ≤ α)
    (hN : ∀ k i, w i ≤ 4*|ω k|/c → i < N k)
    (hg : 0 ≤ γ) (hg' : γ ≤ c/4) :
    volume (rayExclusion B a d ω N latticeBudget γ) ≤
      ENNReal.ofReal (16*γ*Real.exp (48/11)/c) :=
  rayExclusion_bound hc hw hw₁ hgap hd hB hN hg hg' (fun k => (latticeBudget_pos k).le)
    latticeBudget_le_one latticeBudget_sum.1 latticeBudget_sum.2

end KAMEndpoint

