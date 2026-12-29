import Seed40

/-! External scalar inversion in the presence of arbitrarily many
zero modes. The primitive sets their coefficients to zero. -/
noncomputable section
namespace KAMDrift.MatrixNF.Signal32
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff

variable {d : ℕ} {S : Signal32 d} {Ω : Frequency d} {ρ σ γ : ℝ}

def stationary40 (S : Signal32 d) (i : ℕ) :=
  if S.k i = 0 then S.u i * Real.sin (S.shift i) else 0

def mean40 (S : Signal32 d) := ∑' i, S.stationary40 i

theorem stationary40_le (S : Signal32 d) (i : ℕ) :
    ‖S.stationary40 i‖ ≤ |S.u i| := by
  unfold stationary40
  split
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · simp

theorem Good.mean40_le (hS : S.Good ρ) (hr : 0 < ρ) : |S.mean40| ≤ S.cost ρ := by
  rw [← Real.norm_eq_abs]
  refine le_trans ?_ (hS.cost_mono hr.le)
  rw [cost_zero]
  exact majorize (hS.weighted.plain hr.le) S.stationary40_le

theorem mode40_zero (b : Frequency d) : mode 0 b = 0 := by simp [mode]

theorem primitive40_le (S : Signal32 d) (h : Free18 Ω γ 6) (hg : 0 < γ)
    (σ : ℝ) (i : ℕ) :
    |(S.primitive37 Ω).u i| * stripWeight σ ((S.primitive37 Ω).k i) ≤
      (|S.u i| * stripWeight σ (S.k i) * length₁ (S.k i)^6) / (3*γ) := by
  by_cases hk : S.k i = 0
  · simp [primitive37,hk,mode40_zero,length₁]
  have ha := mul_le_mul_of_nonneg_left (h.divisor37 hg hk)
    (mul_nonneg (abs_nonneg (S.u i)) (Real.exp_pos (σ * length₁ (S.k i))).le)
  simp only [primitive37,abs_div,stripWeight]
  convert! ha using 1 <;> ring

theorem Good.primitive40 (hS : S.Good ρ) (ht : σ < ρ) (h : Free18 Ω γ 6) (hg : 0 < γ) :
    (S.primitive37 Ω).Good σ ∧
    (S.primitive37 Ω).cost σ ≤ (720 / (ρ-σ)^6 * S.cost ρ) / (3*γ) := by
  obtain ⟨hm,hc⟩ := hS.weighted.moment ht 6
  have hs : (S.primitive37 Ω).Good σ :=
    (hm.div_const (3*γ)).of_nonneg_of_le
      (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (S.primitive40_le h hg σ)
  refine ⟨hs,(hs.weighted.summable.tsum_le_tsum (S.primitive40_le h hg σ)
    (hm.div_const (3*γ))).trans ?_⟩
  rw [tsum_div_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num [Nat.factorial] at hc
  exact hc

theorem primitive40_speed (S : Signal32 d) (h : Free18 Ω γ 6) (hg : 0 < γ)
    (b : Frequency d) (i : ℕ) :
    (S.primitive37 Ω).speed i Ω (base25 b) = S.wave i (base25 b) - S.stationary40 i := by
  rw [speed_base,wave_base,stationary40]
  by_cases hk : S.k i = 0
  · simp [primitive37,hk,mode40_zero]
  simp only [primitive37,if_neg hk,sub_zero,div_mul_cancel₀ _ (h.mode_ne37 hg hk),
    ← add_sub_assoc,Real.cos_sub_pi_div_two]

theorem Good.primitive40_rate (hS : S.Good ρ) (hr : 0 < ρ)
    (h : Free18 Ω γ 6) (hg : 0 < γ) (b : Frequency d) :
    (S.primitive37 Ω).rate Ω (base25 b) = S.val (base25 b) - S.mean40 := by
  have hz : Summable S.stationary40 :=
    Summable.of_norm_bounded (hS.weighted.plain hr.le) S.stationary40_le
  rw [val,mean40,← (hS.wave_sum hr _).tsum_sub hz]
  exact tsum_congr (S.primitive40_speed h hg b)

theorem Good.scalar40 (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Free18 Ω γ 6) (hg : 0 < γ) :
    ∃ (T : Signal32 d) (c : ℝ), T.Good σ ∧
      T.cost σ ≤ (720 / (ρ-σ)^6 * S.cost ρ) / (3*γ) ∧ |c| ≤ S.cost ρ ∧
      ContDiff ℝ ∞ (fun b => T.val (base25 b)) ∧
      ∀ b, fderiv ℝ (fun y => T.val (base25 y)) b Ω = S.val (base25 b) - c := by
  obtain ⟨hT,hb⟩ := hS.primitive40 ht h hg
  refine ⟨S.primitive37 Ω,S.mean40,hT,hb,hS.mean40_le (hs.trans ht),
    hT.val39_smooth hs,fun b => ?_⟩
  have hh := hT.trace37_rate hs 1 b Ω
  simpa only [one_mul,hS.primitive40_rate (hs.trans ht) h hg] using hh

end KAMDrift.MatrixNF.Signal32
