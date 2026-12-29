import KAMGauge

/-! Sidebands of a countable Fourier signal. Appending an angle lets the
scalar inverse of version 37 handle either sign of the frequency shift.
The extra variable is exactly first harmonic also after inversion. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ} {ρ σ γ Δ : ℝ} {ω : Frequency d}

def add38 (b : Frequency d) (β : ℝ) : Frequency (d+1) :=
  Fin.append b (fun _ : Fin 1 => β)

theorem add38_path (b ω : Frequency d) (β Δ t : ℝ) :
    add38 (b+t • ω) (β+t*Δ) = add38 b β + t • add38 ω Δ := by
  funext i
  refine Fin.addCases (m := d) (n := 1) ?_ ?_ i
  · intro k
    simp [add38]
  · intro k
    simp [add38]

namespace Signal32

def side38 (S : Signal32 d) (j : ℤ) : Signal32 (d+1) where
  k i := Fin.append (S.k i) (fun _ : Fin 1 => j)
  u := S.u
  shift := S.shift

theorem side38_ne (S : Signal32 d) {j : ℤ} (hj : j ≠ 0) (i : ℕ) :
    (S.side38 j).k i ≠ 0 := by
  intro he
  exact hj (by simpa [side38] using congrFun he (Fin.natAdd d (0 : Fin 1)))

theorem side38_mode (S : Signal32 d) (j : ℤ) (i : ℕ) (b : Frequency d) (β : ℝ) :
    mode ((S.side38 j).k i) (add38 b β) = mode (S.k i) b + (j:ℝ) * β := by
  rw [mode,Fin.sum_univ_add]
  simp [side38,add38,mode]

theorem side38_length (S : Signal32 d) (j : ℤ) (i : ℕ) :
    length₁ ((S.side38 j).k i) = length₁ (S.k i) + |(j:ℝ)| := by
  rw [length₁,Fin.sum_univ_add]
  simp [side38,length₁]

theorem side38_weight (S : Signal32 d) (j : ℤ) (ρ : ℝ) (i : ℕ) :
    |(S.side38 j).u i| * stripWeight ρ ((S.side38 j).k i) =
      |S.u i| * stripWeight ρ (S.k i) * Real.exp (ρ * |(j:ℝ)|) := by
  rw [stripWeight,side38_length,mul_add,Real.exp_add,← mul_assoc]
  rfl

theorem side38_cost (S : Signal32 d) (j : ℤ) (ρ : ℝ) :
    (S.side38 j).cost ρ = S.cost ρ * Real.exp (ρ * |(j:ℝ)|) := by
  simp only [cost,side38_weight,tsum_mul_right]

variable {S : Signal32 d}

theorem Good.side38 (h : S.Good ρ) (j : ℤ) : (S.side38 j).Good ρ := by
  simp only [Good,Weighted31,side38_weight]
  exact h.weighted.summable.mul_right _

theorem side38_wave (S : Signal32 d) (j : ℤ) (i : ℕ) (b : Frequency d) (β : ℝ) :
    (S.side38 j).wave i (base25 (add38 b β)) =
      S.u i * Real.sin (mode (S.k i) b + S.shift i + (j:ℝ) * β) := by
  rw [wave_base,side38_mode,add_right_comm]
  rfl

theorem Good.side38_sum (h : S.Good ρ) (hr : 0 < ρ) (b : Frequency d) (β : ℝ) :
    (S.side38 1).val (base25 (add38 b β)) + (S.side38 (-1)).val (base25 (add38 b β)) =
      2 * (S.val (base25 b) * Real.cos β) := by
  rw [val,val,val,← ((h.side38 1).wave_sum hr _).tsum_add ((h.side38 (-1)).wave_sum hr _),
    ← tsum_mul_right,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [side38_wave,side38_wave,wave_base]
  simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,Real.sin_add,Real.sin_neg,Real.cos_neg]
  ring

def sidePrim38 (S : Signal32 d) (j : ℤ) (ω : Frequency d) (Δ : ℝ) : Signal32 (d+1) :=
  (S.side38 j).primitive37 (add38 ω Δ)

def cosPrim38 (S : Signal32 d) (ω : Frequency d) (Δ : ℝ) (b : Frequency d) (β : ℝ) : ℝ :=
  ((S.sidePrim38 1 ω Δ).val (base25 (add38 b β)) +
    (S.sidePrim38 (-1) ω Δ).val (base25 (add38 b β))) / 2

theorem Good.sidePrim38 (h : S.Good ρ) (hw : Free18 (add38 ω Δ) γ 6) (hg : 0 < γ)
    (hs : σ < ρ) {j : ℤ} (hj : j ≠ 0) : (S.sidePrim38 j ω Δ).Good σ :=
  (h.side38 j).primitive37 (S.side38_ne hj) hw hg hs

theorem Good.sidePrim38_cost (h : S.Good ρ) (hw : Free18 (add38 ω Δ) γ 6)
    (hg : 0 < γ) (hs : σ < ρ) {j : ℤ} (hj : j ≠ 0) :
    (S.sidePrim38 j ω Δ).cost σ ≤
      (720 / (ρ-σ)^6 * (S.cost ρ * Real.exp (ρ * |(j:ℝ)|))) / (3*γ) := by
  rw [← S.side38_cost]
  exact (h.side38 j).primitive37_cost (S.side38_ne hj) hw hg hs

theorem Good.sidePrim38_deriv (h : S.Good ρ) (hr : 0 < ρ) (hw : Free18 (add38 ω Δ) γ 6)
    (hg : 0 < γ) {j : ℤ} (hj : j ≠ 0) (b : Frequency d) (β t : ℝ) :
    HasDerivAt (fun s : ℝ => (S.sidePrim38 j ω Δ).val (base25 (add38 (b+s • ω) (β+s*Δ))))
      ((S.side38 j).val (base25 (add38 (b+t • ω) (β+t*Δ)))) t := by
  simp only [add38_path]
  have hd := (h.sidePrim38 hw hg (half_lt_self hr) hj).deriv (half_pos hr)
    (add38 ω Δ) (add38 b β) t
  rw [Signal32.sidePrim38,primitive37_rate (S.side38_ne hj) hw hg] at hd
  exact hd

theorem Good.cosPrim38_deriv (h : S.Good ρ) (hr : 0 < ρ) (hw : Free18 (add38 ω Δ) γ 6)
    (hg : 0 < γ) (b : Frequency d) (β t : ℝ) :
    HasDerivAt (fun s : ℝ => S.cosPrim38 ω Δ (b+s • ω) (β+s*Δ))
      (S.val (base25 (b+t • ω)) * Real.cos (β+t*Δ)) t := by
  have hd := ((h.sidePrim38_deriv hr hw hg (j := 1) one_ne_zero b β t).add
    (h.sidePrim38_deriv hr hw hg (j := -1) (by decide) b β t)).div_const 2
  rw [h.side38_sum hr, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  exact hd

theorem sidePrim38_wave (S : Signal32 d) (j : ℤ) (ω : Frequency d) (Δ : ℝ)
    (i : ℕ) (b : Frequency d) (β : ℝ) :
    (S.sidePrim38 j ω Δ).wave i (base25 (add38 b β)) =
      S.u i / (mode (S.k i) ω + (j:ℝ)*Δ) *
        Real.sin ((mode (S.k i) b + (S.shift i - Real.pi/2)) + (j:ℝ)*β) := by
  rw [wave_base]
  simp only [sidePrim38,primitive37,side38_mode]
  rw [add_right_comm (mode (S.k i) b)]
  rfl

theorem Good.sidePrim38_split (h : S.Good ρ) (hr : 0 < ρ)
    (hw : Free18 (add38 ω Δ) γ 6) (hg : 0 < γ) {j : ℤ} (hj : j = 1 ∨ j = -1)
    (b : Frequency d) (β : ℝ) :
    (S.sidePrim38 j ω Δ).val (base25 (add38 b β)) =
      (S.sidePrim38 j ω Δ).val (base25 (add38 b 0)) * Real.cos β +
      (S.sidePrim38 j ω Δ).val (base25 (add38 b (Real.pi/2))) * Real.sin β := by
  have hn : j ≠ 0 := by omega
  have hs := (h.sidePrim38 hw hg (half_lt_self hr) hn).wave_sum (half_pos hr)
  rw [val,val,val,← tsum_mul_right,← tsum_mul_right,
    ← ((hs _).mul_right _).tsum_add ((hs _).mul_right _)]
  apply tsum_congr
  intro i
  rw [sidePrim38_wave,sidePrim38_wave,sidePrim38_wave]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,Real.sin_add,Real.sin_neg,
      Real.cos_neg,Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,Real.cos_pi_div_two] <;> ring

theorem Good.cosPrim38_split (h : S.Good ρ) (hr : 0 < ρ) (hw : Free18 (add38 ω Δ) γ 6)
    (hg : 0 < γ) (b : Frequency d) (β : ℝ) :
    S.cosPrim38 ω Δ b β =
      S.cosPrim38 ω Δ b 0 * Real.cos β + S.cosPrim38 ω Δ b (Real.pi/2) * Real.sin β := by
  unfold cosPrim38
  rw [h.sidePrim38_split hr hw hg (j := 1) (Or.inl rfl) b β,
    h.sidePrim38_split hr hw hg (j := -1) (Or.inr rfl) b β]
  ring

theorem Good.cosPrim38_bound (h : S.Good ρ) (hw : Free18 (add38 ω Δ) γ 6)
    (hg : 0 < γ) (hp : 0 < σ) (hs : σ < ρ) (b : Frequency d) (β : ℝ) :
    |S.cosPrim38 ω Δ b β| ≤ (720 / (ρ-σ)^6 * (S.cost ρ * Real.exp ρ)) / (3*γ) := by
  have hb (j : ℤ) (hj : j = 1 ∨ j = -1) :
      |(S.sidePrim38 j ω Δ).val (base25 (add38 b β))| ≤
        (720 / (ρ-σ)^6 * (S.cost ρ * Real.exp ρ)) / (3*γ) := by
    have hn : j ≠ 0 := by omega
    refine ((h.sidePrim38 hw hg hs hn).val_le hp _).trans ?_
    have ht := h.sidePrim38_cost hw hg hs hn
    have hj' : |(j:ℝ)| = 1 := by rcases hj with rfl | rfl <;> simp
    rwa [hj',mul_one] at ht
  rw [cosPrim38,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (abs_add_le _ _).trans ((add_le_add (hb 1 (Or.inl rfl)) (hb (-1) (Or.inr rfl))).trans_eq
    (by ring))

end Signal32

/-- Pair each spatial harmonic with the relative internal phase. The
integer map (k,j) ↦ (-j,j,k) is injective and increases ℓ¹ length at most
by a factor of two. No new frequency exclusion is necessary. -/
theorem Free18.gap38 {ν : Frequency 2} (h : Free18 (Fin.append ν ω) γ 6) :
    Free18 (add38 ω (ν 1 - ν 0)) (γ / 64) 6 := by
  intro k hk
  let a : Mode d := fun i => k (Fin.castAdd 1 i)
  let j := k (Fin.natAdd d (0 : Fin 1))
  let l : Mode (2+d) := Fin.append ![-j,j] a
  have hn : l ≠ 0 := by
    intro he
    apply hk
    funext i
    refine Fin.addCases (m := d) (n := 1) ?_ ?_ i
    · intro t
      simpa [l,a] using congrFun he (Fin.natAdd 2 t)
    · intro t
      fin_cases t
      simpa [l,j] using congrFun he (Fin.castAdd d (1:Fin 2))
  have hm : mode l (Fin.append ν ω) = mode k (add38 ω (ν 1 - ν 0)) := by
    rw [mode,Fin.sum_univ_add,mode,Fin.sum_univ_add]
    simp [l,add38,Fin.sum_univ_two,a,j]
    ring
  have hl : length₁ l ≤ 2 * length₁ k := by
    have ha := length31_nonneg a
    rw [length₁,Fin.sum_univ_add,length₁,Fin.sum_univ_add]
    simp [l,Fin.sum_univ_two,a,j]
    simp only [length₁,a] at ha
    linarith
  have hh := h l hn
  rw [hm] at hh
  norm_num at hh ⊢
  have he := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (length31_nonneg l) hl 6)
    (abs_nonneg _))
  rw [mul_pow] at he
  linarith only [he]

end KAMDrift.MatrixNF
