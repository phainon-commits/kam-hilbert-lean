import WindingNear
import WindingLabels

/-! Finite frequency detection and the winding class of the half-gap. -/
noncomputable section
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

namespace KAMDrift.MatrixNF

private def frequencyPhase (w t : ℝ) : ℂ := Circle.exp (w*t)

private theorem phase_time_add (w t T : ℝ) :
    frequencyPhase w (t+T) = frequencyPhase w t * frequencyPhase w T := by
  unfold frequencyPhase
  rw [mul_add, Circle.exp_add, Circle.coe_mul]

private theorem phase_opposite_one {w : ℝ} (hw : w ≠ 0) :
    ∃ T : ℝ, frequencyPhase w T = -1 := by
  have hn : (0 : ℝ) ≠ -2*w := by
    intro he
    exact hw (by linarith only [he])
  obtain ⟨T, hT⟩ := opposite_time hn
  have he : -(-2*w)/2 = w := by ring
  exact ⟨T, by simpa only [frequencyPhase, he, neg_zero, zero_div, zero_mul,
    Circle.exp_zero, Circle.coe_one] using hT⟩

private theorem zero_frequency_mem {ι : Type} (s : Finset ι) (w : ι → ℝ) (c : ι → ℂ)
    (h : ∀ t : ℝ, ‖(∑ i ∈ s, c i * frequencyPhase (w i) t) - 1‖ < 1) :
    ∃ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    have h0 := h 0
    simp only [Finset.sum_empty, zero_sub, norm_neg, norm_one, lt_irrefl] at h0
  | @insert i s hi ih =>
    by_cases hw : w i = 0
    · exact ⟨i, Finset.mem_insert_self i s, hw⟩
    obtain ⟨T, hT⟩ := phase_opposite_one hw
    let c' : ι → ℂ := fun j => c j * (1 + frequencyPhase (w j) T) / 2
    have havg (t : ℝ) :
        (∑ j ∈ insert i s, c j * frequencyPhase (w j) t) +
          (∑ j ∈ insert i s, c j * frequencyPhase (w j) (t+T)) =
          2 * (∑ j ∈ s, c' j * frequencyPhase (w j) t) := by
      rw [Finset.sum_insert hi, Finset.sum_insert hi, phase_time_add (w i) t T, hT]
      calc
        _ = (∑ j ∈ s, c j * frequencyPhase (w j) t) +
            (∑ j ∈ s, c j * frequencyPhase (w j) (t+T)) := by ring
        _ = _ := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [phase_time_add (w j) t T]
          dsimp [c']
          ring
    have h' (t : ℝ) : ‖(∑ j ∈ s, c' j * frequencyPhase (w j) t) - 1‖ < 1 := by
      have hu :
          ((∑ j ∈ insert i s, c j * frequencyPhase (w j) t) - 1) +
            ((∑ j ∈ insert i s, c j * frequencyPhase (w j) (t+T)) - 1) =
            2 * ((∑ j ∈ s, c' j * frequencyPhase (w j) t) - 1) := by
        linear_combination havg t
      have ht := norm_add_le
        ((∑ j ∈ insert i s, c j * frequencyPhase (w j) t) - 1)
        ((∑ j ∈ insert i s, c j * frequencyPhase (w j) (t+T)) - 1)
      rw [hu, norm_mul, Complex.norm_ofNat] at ht
      linarith only [ht, h t, h (t+T)]
    obtain ⟨j, hj, hz⟩ := ih c' h'
    exact ⟨j, Finset.mem_insert_of_mem hj, hz⟩

/-- A uniformly closer-than-one trigonometric polynomial contains the target frequency. -/
theorem pure_frequency_mem {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → ℝ) (u : ℝ)
    (h : ∀ t : ℝ,
      ‖(∑ i ∈ s, c i * (Circle.exp (w i * t) : ℂ)) - (Circle.exp (u*t) : ℂ)‖ < 1) :
    ∃ i ∈ s, w i = u := by
  have h' (t : ℝ) : ‖(∑ i ∈ s, c i * frequencyPhase (w i-u) t) - 1‖ < 1 := by
    have hphase (v : ℝ) :
        frequencyPhase (v-u) t = frequencyPhase (-u) t * frequencyPhase v t := by
      unfold frequencyPhase
      rw [show (v-u)*t = (-u)*t+v*t by ring, Circle.exp_add, Circle.coe_mul]
    have htarget : frequencyPhase (-u) t * frequencyPhase u t = 1 := by
      unfold frequencyPhase
      rw [← Circle.coe_mul, ← Circle.exp_add, show (-u)*t+u*t = 0 by ring,
        Circle.exp_zero, Circle.coe_one]
    have hsum : (∑ i ∈ s, c i * frequencyPhase (w i-u) t) =
        frequencyPhase (-u) t * (∑ i ∈ s, c i * frequencyPhase (w i) t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hphase]
      ring
    have hnorm : ‖frequencyPhase (-u) t‖ = 1 := Circle.norm_coe _
    rw [hsum, ← htarget, ← mul_sub, norm_mul, hnorm, one_mul]
    exact h t
  obtain ⟨i, hi, he⟩ := zero_frequency_mem s (fun i => w i-u) c h'
  exact ⟨i, hi, sub_eq_zero.mp he⟩

/-- Mutual integer winding relations with the half-gap force its signed winding class. -/
theorem half_winding_class {τ : ℝ}
    (h : ∃ (k : Mode 2) (n : ℤ), τ = 2*mode k silver40 + (n : ℝ)*(1/2))
    (g : ∃ (k : Mode 2) (n : ℤ), 1/2 = 2*mode k silver40 + (n : ℝ)*τ) :
    ∃ k : Mode 2, τ = 1/2 + 2*mode k silver40 ∨ τ = -(1/2) + 2*mode k silver40 := by
  obtain ⟨k, n, hn⟩ := h
  obtain ⟨l, m, hm⟩ := g
  have hodd : n % 2 = 1 := by
    by_contra hnot
    let a : ℤ := n/2
    have ha : n = 2*a := by
      dsimp [a]
      omega
    let v : ℤ := 2*l 0 + m*(2*k 0+a)
    let w : ℤ := 2*l 1 + m*(2*k 1)
    have hhalf : (1 : ℝ)/2 = (v : ℝ) + (w : ℝ)*Real.sqrt 2 := by
      rw [hm, hn, ha]
      simp only [silver40_mode]
      dsimp [v, w]
      push_cast
      ring
    have hnorm := KAMWinding.half_integer_norm_lower v w 0 0
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hnorm
    rw [← hhalf, sub_self, abs_zero, zero_mul] at hnorm
    norm_num at hnorm
  by_cases hmod : n % 4 = 1
  · let a : ℤ := n/4
    have ha : n = 4*a+1 := by
      dsimp [a]
      omega
    refine ⟨![k 0+a, k 1], Or.inl ?_⟩
    rw [hn, ha]
    simp only [silver40_mode, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  · let a : ℤ := (n+1)/4
    have ha : n = 4*a-1 := by
      dsimp [a]
      omega
    refine ⟨![k 0+a, k 1], Or.inr ?_⟩
    rw [hn, ha]
    simp only [silver40_mode, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring

end KAMDrift.MatrixNF
