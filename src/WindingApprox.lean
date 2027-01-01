import WindingLabels
import Mathlib.Algebra.Order.Floor.Ring

/-! Approximation by winding labels with a uniform loss in the divisor constant. -/
noncomputable section
open Filter Set KAMGeneral.Band KAMGeneral.Divisor KAMInfinite KAMDrift.MatrixNF
open scoped Topology

namespace KAMWinding

private theorem pell_winding_pair (n : ℕ) (a b : ℤ) :
    ∃ c d : ℤ,
      pellPower n * ((a : ℝ) + (b : ℝ)*Real.sqrt 2) = (c : ℝ) + (d : ℝ)*Real.sqrt 2 ∧
      pellConjugate n * ((a : ℝ) - (b : ℝ)*Real.sqrt 2) = (c : ℝ) - (d : ℝ)*Real.sqrt 2 := by
  obtain ⟨A, B, hA, hB⟩ := pellPower_lattice n
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨(1+4*A)*a + 8*B*b, (1+4*A)*b + 4*B*a, ?_, ?_⟩
  · rw [hA]
    push_cast
    linear_combination (4*(B : ℝ)*(b : ℝ)) * hs
  · rw [hB]
    push_cast
    linear_combination (4*(B : ℝ)*(b : ℝ)) * hs

set_option maxHeartbeats 720000 in
private theorem winding_safe_nearby {x y η q γ : ℝ} {a b : ℤ}
    (hg : 0 < γ) (hg' : γ ≤ 1) (hs : Safe38 silver40 x γ)
    (hyx : |y-x| ≤ 10*q) (hη : q*|η| ≤ 14)
    (hy : y = 1/2 + (a : ℝ) + (b : ℝ)*Real.sqrt 2)
    (hη' : η = 1/2 + (a : ℝ) - (b : ℝ)*Real.sqrt 2) :
    Safe38 silver40 y (γ/4096) := by
  have hsub (u v : ℤ) :
      3*(γ/4096) ≤ |(u : ℝ) + (v : ℝ)*Real.sqrt 2 - y| *
        (|(u : ℝ)| + |(v : ℝ)| + 1)^6 := by
    let L := |(u : ℝ)| + |(v : ℝ)| + 1
    let W := (u : ℝ) + (v : ℝ)*Real.sqrt 2
    let Z := (u : ℝ) - (v : ℝ)*Real.sqrt 2 - η
    have hL : 1 ≤ L := by
      dsimp [L]
      linarith only [abs_nonneg (u : ℝ), abs_nonneg (v : ℝ)]
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hPow : L ≤ L^6 := le_self_pow₀ hL (by norm_num : (6 : ℕ) ≠ 0)
    have hPow₀ : 0 ≤ L^6 := pow_nonneg hL₀ _
    have hbase : 3*γ ≤ |W-x| * L^6 := by
      simpa [L, W, divisor38, silver40_mode, length₁, Fin.sum_univ_two, sub_eq_add_neg] using
        hs (-1) (by norm_num) (![u,v] : Mode 2)
    change 3*(γ/4096) ≤ |W-y| * L^6
    by_cases hsmall : 10*q*L^6 ≤ γ
    · have hsum : (W-y) + (y-x) = W-x := by ring
      have htri : |W-x| ≤ |W-y| + |y-x| := by
        simpa only [hsum] using abs_add_le (W-y) (y-x)
      have hT := mul_le_mul_of_nonneg_right htri hPow₀
      have hE := mul_le_mul_of_nonneg_right hyx hPow₀
      nlinarith only [hT, hE, hbase, hsmall, hg]
    · have hlΣ := mul_le_mul_of_nonneg_right (lt_of_not_ge hsmall).le (abs_nonneg η)
      have hηΣ := mul_le_mul_of_nonneg_right hη
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hPow₀)
      have hηG : γ*|η| ≤ 140*L^6 := by nlinarith only [hlΣ, hηΣ]
      have hC₀ : |(u : ℝ) - (v : ℝ)*Real.sqrt 2| ≤ 2*(|(u : ℝ)| + |(v : ℝ)|) := by
        simpa only [sub_zero, add_zero] using abs_shifted_conjugate_le u v (η := 0) le_rfl
      have hC : |Z| ≤ 2*L + |η| := by
        have ht : |Z| ≤ |(u : ℝ) - (v : ℝ)*Real.sqrt 2| + |η| := abs_sub _ _
        dsimp [L]
        linarith only [ht, hC₀]
      have hCL := mul_le_mul_of_nonneg_left hC hg.le
      have hLG := mul_le_mul_of_nonneg_left hg' hL₀
      have hCG : γ*|Z| ≤ 142*L^6 := by nlinarith only [hCL, hLG, hηG, hPow]
      have hN : (1 : ℝ)/4 ≤ |W-y| * |Z| := by
        dsimp [W, Z]
        rw [hy, hη']
        exact half_integer_norm_lower u v a b
      have hNγ := mul_le_mul_of_nonneg_left hN hg.le
      have hPC := mul_le_mul_of_nonneg_left hCG (abs_nonneg (W-y))
      nlinarith only [hNγ, hPC, hg]
  have hplus (u v : ℤ) :
      3*(γ/4096) ≤ |(u : ℝ) + (v : ℝ)*Real.sqrt 2 + y| *
        (|(u : ℝ)| + |(v : ℝ)| + 1)^6 := by
    have h := hsub (-u) (-v)
    have he : -(u : ℝ) + -(v : ℝ)*Real.sqrt 2 - y =
        -((u : ℝ) + (v : ℝ)*Real.sqrt 2 + y) := by ring
    simpa only [Int.cast_neg, he, abs_neg] using h
  intro j hj k
  have hlen : |(k 0 : ℝ)| + |(k 1 : ℝ)| + 1 = length₁ k + 1 := by
    simp [length₁, Fin.sum_univ_two]
  rcases sq_eq_one_iff.mp hj with rfl | rfl
  · simpa only [divisor38, silver40_mode, one_mul, hlen] using hplus (k 0) (k 1)
  · simpa only [divisor38, silver40_mode, neg_one_mul, sub_eq_add_neg, hlen] using hsub (k 0) (k 1)

/-- Every safe label admits distinct, arbitrarily close winding labels in the same interval. -/
theorem winding_approx {x γ r : ℝ} (hx : x ∈ Set.Icc (1/2 : ℝ) 1)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hs : Safe38 silver40 x γ) (hr : 0 < r) :
    ∃ y : ℝ, y ∈ Set.Icc (1/2 : ℝ) 1 ∧ 0 < |y-x| ∧ |y-x| < r ∧
      Safe38 silver40 y (γ/4096) ∧ ∃ k : Mode 2, y = 1/2 + 2*mode k silver40 := by
  have hlim : Tendsto pellPower atTop (𝓝 (0 : ℝ)) := by
    simpa only [pellPower] using tendsto_pow_atTop_nhds_zero_of_lt_one pellUnit_pos.le
      (pellUnit_lt_quarter.trans (by norm_num : (1 : ℝ)/4 < 1))
  obtain ⟨n, hn⟩ := (hlim.eventually
    (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1/40)
      (div_pos hr (by norm_num : (0 : ℝ) < 10))))).exists
  let q := pellPower n
  have hq : 0 < q := pellPower_pos n
  have hqI : q < 1/40 := hn.trans_le (min_le_left _ _)
  have hqr : q < r/10 := hn.trans_le (min_le_right _ _)
  let α := (x-1/2)/(4*q)
  let a₀ : ℤ := Int.floor α
  let b : ℤ := Int.floor (α/Real.sqrt 2)
  let a : ℤ := if x ≤ 3/4 then a₀+4 else a₀-1
  let z := (a : ℝ) + (b : ℝ)*Real.sqrt 2 - 2*α
  let w := (a : ℝ) - (b : ℝ)*Real.sqrt 2
  have hα : 4*q*α = x-1/2 := by
    dsimp [α]
    field_simp [hq.ne'] <;> ring
  have ha₀ : (a₀ : ℝ) ≤ α := Int.floor_le _
  have ha₁ : α < (a₀ : ℝ)+1 := Int.lt_floor_add_one _
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt₂ : Real.sqrt 2 ≤ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 2)]
  have hb₀ : (b : ℝ)*Real.sqrt 2 ≤ α :=
    (le_div_iff₀ hsqrt).1 (Int.floor_le _)
  have hb₁ : α-Real.sqrt 2 < (b : ℝ)*Real.sqrt 2 := by
    have hb : α/Real.sqrt 2 < (b : ℝ)+1 := Int.lt_floor_add_one _
    have hc := (div_lt_iff₀ hsqrt).1 hb
    nlinarith only [hc]
  have hround : |z| ≤ 5 ∧ |w| ≤ 6 ∧
      (x ≤ 3/4 → 0 < z) ∧ (3/4 < x → z < 0) := by
    by_cases hmid : x ≤ 3/4
    · have ha : (a : ℝ) = (a₀ : ℝ)+4 := by simp [a, hmid]
      dsimp [z, w]
      rw [ha]
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · linarith only [ha₁, hb₁, hsqrt₂]
      · linarith only [ha₀, hb₀]
      · linarith only [ha₁, hb₀]
      · linarith only [ha₀, hb₁, hsqrt₂]
      · intro _
        linarith only [ha₁, hb₁, hsqrt₂]
      · exact fun h => (h.not_ge hmid).elim
    · have ha : (a : ℝ) = (a₀ : ℝ)-1 := by simp [a, hmid]
      dsimp [z, w]
      rw [ha]
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · linarith only [ha₁, hb₁, hsqrt₂]
      · linarith only [ha₀, hb₀]
      · linarith only [ha₁, hb₀]
      · linarith only [ha₀, hb₁, hsqrt₂]
      · exact fun h => (hmid h).elim
      · intro _
        linarith only [ha₀, hb₀]
  let y := 1/2 + 2*(q*((a : ℝ) + (b : ℝ)*Real.sqrt 2))
  let η := 1/2 + 2*(pellConjugate n * w)
  have hyDiff : y-x = 2*q*z := by
    dsimp [y, z]
    linear_combination hα
  have h2q : 0 < 2*q := mul_pos (by norm_num) hq
  have hclose : |y-x| ≤ 10*q := by
    rw [hyDiff, abs_mul, abs_of_pos h2q]
    have ht := mul_le_mul_of_nonneg_left hround.1 h2q.le
    linarith only [ht]
  have hyI : y ∈ Set.Icc (1/2 : ℝ) 1 ∧ 0 < |y-x| := by
    have h := abs_le.mp hclose
    by_cases hmid : x ≤ 3/4
    · have hd : 0 < y-x := by
        rw [hyDiff]
        exact mul_pos h2q (hround.2.2.1 hmid)
      exact ⟨⟨by linarith only [hx.1, hd], by linarith only [h.2, hmid, hqI]⟩,
        abs_pos.mpr hd.ne'⟩
    · have hmid' : 3/4 < x := lt_of_not_ge hmid
      have hd : y-x < 0 := by
        rw [hyDiff]
        exact mul_neg_of_pos_of_neg h2q (hround.2.2.2 hmid')
      exact ⟨⟨by linarith only [h.1, hmid', hqI], by linarith only [hx.2, hd]⟩,
        abs_pos.mpr hd.ne⟩
  have hη : q*|η| ≤ 14 := by
    have hT : |η| ≤ 1/2 + 2*(pellConjugate n * |w|) := by
      simpa only [η, abs_mul, abs_of_pos (pellConjugate_pos n),
        abs_of_pos (by norm_num : (0 : ℝ) < 1/2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        using abs_add_le (1/2 : ℝ) (2*(pellConjugate n * w))
    have hprod : q * pellConjugate n = 1 := pellPower_mul_conjugate n
    calc
      _ ≤ q*(1/2 + 2*(pellConjugate n * |w|)) := mul_le_mul_of_nonneg_left hT hq.le
      _ = q/2 + 2*|w| := by
        rw [show q*(1/2 + 2*(pellConjugate n * |w|)) =
          q/2 + 2*(q * pellConjugate n)*|w| by ring, hprod]
        ring
      _ ≤ _ := by linarith only [hround.2.1, hqI]
  obtain ⟨c, d, hc, hd⟩ := pell_winding_pair n a b
  have hyCoeff : y = 1/2 + ((2*c : ℤ) : ℝ) + ((2*d : ℤ) : ℝ)*Real.sqrt 2 := by
    dsimp [y, q]
    rw [hc]
    push_cast
    ring
  have hηCoeff : η = 1/2 + ((2*c : ℤ) : ℝ) - ((2*d : ℤ) : ℝ)*Real.sqrt 2 := by
    dsimp [η, w]
    rw [hd]
    push_cast
    ring
  refine ⟨y, hyI.1, hyI.2, by linarith only [hclose, hqr],
    winding_safe_nearby hg hg' hs hclose hη hyCoeff hηCoeff, ![c,d], ?_⟩
  simp only [silver40_mode, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp [y, q]
  rw [hc]

end KAMWinding
