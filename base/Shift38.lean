import KAMGauge

/-! A polynomial inverse at one frozen frequency gap. No spectral
nonresonance is imposed at nearby states. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ} {γ ρ σ δ j : ℝ} {ω : Frequency d}

def divisor38 (k : Mode d) (ω : Frequency d) (δ j : ℝ) := mode k ω + j*δ

def Safe38 (ω : Frequency d) (δ γ : ℝ) : Prop :=
  ∀ j : ℝ, j^2 = 1 → ∀ k : Mode d, 3*γ ≤ |divisor38 k ω δ j| * (length₁ k + 1)^6

theorem Safe38.ne (h : Safe38 ω δ γ) (hg : 0 < γ) (hj : j^2 = 1)
    (k : Mode d) : divisor38 k ω δ j ≠ 0 := by
  intro e
  have hn := h j hj k
  rw [e,abs_zero,zero_mul] at hn
  linarith

theorem Safe38.pow (h : Safe38 ω δ γ) (hg : 0 < γ) (hj : j^2 = 1)
    (k : Mode d) (n : ℕ) :
    1 / |divisor38 k ω δ j| ^ n ≤ (length₁ k + 1)^(6*n) / (3*γ)^n := by
  have ha : 1 / |divisor38 k ω δ j| ≤ (length₁ k + 1)^6 / (3*γ) := by
    rw [div_le_div_iff₀ (abs_pos.mpr (h.ne hg hj k)) (by positivity),one_mul,mul_comm ((length₁ k + 1)^6)]
    exact h j hj k
  rw [pow_mul,← div_pow]
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) ha n


namespace Signal32
def div38 (S : Signal32 d) (ω : Frequency d) (δ j : ℝ) (n : ℕ) : Signal32 d where
  k := S.k
  u i := S.u i / (divisor38 (S.k i) ω δ j)^n
  shift := S.shift

def quad38 (S : Signal32 d) : Signal32 d where
  k := S.k
  u := S.u
  shift i := S.shift i - Real.pi/2

theorem div38_zero (S : Signal32 d) (ω : Frequency d) (δ j : ℝ) :
    S.div38 ω δ j 0 = S := by simp [div38]

def probe38 (S : Signal32 d) (j : ℝ) (p : Ang25 d) (w : ℂ) :=
  S.val p * w.re - j * S.quad38.val p * w.im

def anti38 (S : Signal32 d) (j : ℝ) (p : Ang25 d) (w : ℂ) :=
  S.quad38.val p * w.re + j * S.val p * w.im

variable {S : Signal32 d}

theorem Good.quad38 (h : S.Good ρ) : S.quad38.Good ρ := h

theorem rate38_sin (h : S.Good σ) (hs : 0 < σ) (g j : ℝ) (ω : Frequency d)
    (p : Ang25 d) (T : Signal32 d) (ht : T.Good σ) (U : Signal32 d) (hu : U.Good σ)
    (a : ℝ) (hk : T.k = S.k) (hx : U.k = S.k)
    (hb : T.shift = S.shift) (hy : U.shift = S.shift)
    (he : ∀ i, S.u i * (mode (S.k i) ω + j*g) = T.u i + a * U.u i) :
    S.quad38.rate ω p + j*g*S.val p = T.val p + a * U.val p := by
  have H := (h.quad38.speed_sum hs ω p).tsum_add ((h.wave_sum hs p).mul_left (j*g))
  have G := (ht.wave_sum hs p).tsum_add ((hu.wave_sum hs p).mul_left a)
  simp only [tsum_mul_left] at H G
  rw [rate,val,val,val,← H,← G]
  apply tsum_congr
  intro i
  obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
  simp only [speed_base,wave_base,quad38,hk,hx,hb,hy,← add_sub_assoc,Real.cos_sub_pi_div_two]
  linear_combination Real.sin (mode (S.k i) b + S.shift i) * he i

theorem rate38_cos (h : S.Good σ) (hs : 0 < σ) (g j : ℝ) (ω : Frequency d)
    (p : Ang25 d) (T : Signal32 d) (ht : T.Good σ) (U : Signal32 d) (hu : U.Good σ)
    (a : ℝ) (hk : T.k = S.k) (hx : U.k = S.k)
    (hb : T.shift = S.shift) (hy : U.shift = S.shift)
    (he : ∀ i, S.u i * (mode (S.k i) ω + j*g) = T.u i + a * U.u i) :
    S.rate ω p - j*g*S.quad38.val p = -(T.quad38.val p + a * U.quad38.val p) := by
  have H := (h.speed_sum hs ω p).tsum_sub ((h.quad38.wave_sum hs p).mul_left (j*g))
  have G := (ht.quad38.wave_sum hs p).tsum_add ((hu.quad38.wave_sum hs p).mul_left a)
  simp only [tsum_mul_left] at H G
  rw [rate,val,val,val,← H,← G,← tsum_neg]
  apply tsum_congr
  intro i
  obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
  simp only [speed_base,wave_base,quad38,hk,hx,hb,hy,← add_sub_assoc,Real.sin_sub_pi_div_two]
  linear_combination Real.cos (mode (S.k i) b + S.shift i) * he i

end Signal32
end KAMDrift.MatrixNF
