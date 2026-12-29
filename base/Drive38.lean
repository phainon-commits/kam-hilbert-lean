import Common38

/-! The exchange term in field24 is shared. Its size and rank never enter
the Gram system. At zero detuning this yields exact closure on every orbit. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {ω b : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
  {Ψ : Flows24 d} {u : ℝ → Bank21 2} {h l : ℝ}

theorem merge38_field (h l : ℝ) (x : Pair25) :
    merge21 (field24 h l x) = cross24 h l (merge21 x) := by
  have he := field24_split h l (merge21 x)
  rw [split21_merge21] at he
  rw [he,merge21_split21]

theorem Physical21.merge38 (hu : Physical21 ω a P b (field24 h l) u) :
    Physical21 ω a P b (cross24 h l) (fun s => merge21 (u s)) := by
  refine ⟨continuous_merge21.comp hu.1,fun t j i => ?_⟩
  rw [← merge38_field]
  fin_cases j
  · simp [merge21]
    convert! (hu.2 t 0 i).add (hu.2 t 1 i) using 1
    ring
  · simp [merge21]
    convert! (hu.2 t 0 i).sub (hu.2 t 1 i) using 1
    ring

theorem continuous_cross38 (h l : ℝ) : Continuous (cross24 h l) := by
  have he : cross24 h l = fun x => merge21 (field24 h l (split21 x)) := by
    funext x
    rw [field24_split,merge21_split21]
  rw [he]
  exact continuous_merge21.comp ((field24_law h l).smooth.continuous.comp continuous_split21)

theorem cross38_value (l : ℝ) (x : Pair25) (j : Fin 2) :
    cross24 0 l x j = spin21 root21 x j + symbol l • flip24 (x j) := by
  have he (v : V) : det24 0 v = 0 := by
    apply norm_eq_zero.mp
    simp [det24_norm]
  fin_cases j <;> simp [cross24,cross23,he]

variable (hu : Physical21 ω a P b (field24 0 l) u)
  (hp : Continuous (fun t => P (path ω (lift b) t)))
  (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))

section
include hu hp ha

theorem Physical21.exchange38 (t : ℝ) (j k : Fin 2) :
    HasDerivAt (fun s => ⟪merge21 (u s) j,merge21 (u s) k⟫_ℂ)
      (symbol (root21 (mass21 (merge21 (u t))) k - root21 (mass21 (merge21 (u t))) j)
        * ⟪merge21 (u t) j,merge21 (u t) k⟫_ℂ) t := by
  convert! hu.merge38.gram38 hp ha (continuous_cross38 _ _) t j k using 1
  simp only [cross38_value,spin21,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,flip24_symm _ _,symbol,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_sub]
  ring

theorem Physical21.exchange38_mass (t : ℝ) :
    mass21 (merge21 (u t)) = mass21 (merge21 (u 0)) := by
  funext j
  have hd (s : ℝ) :
      HasDerivAt (fun r => ⟪merge21 (u r) j,merge21 (u r) j⟫_ℂ) 0 s := by
    simpa [symbol] using hu.exchange38 hp ha s j j
  have he := is_const_of_deriv_eq_zero (f := fun r => ⟪merge21 (u r) j,merge21 (u r) j⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  unfold mass21
  exact_mod_cast he

theorem Physical21.exchange38_beat (t : ℝ) :
    beat38 (u t) = Complex.exp (symbol (gap38 (u 0) * t)) * beat38 (u 0) := by
  let c := gap38 (u 0)
  let g := fun s => Complex.exp (symbol (-c*s)) * beat38 (u s)
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have he : HasDerivAt (fun r => beat38 (u r)) (symbol c * beat38 (u s)) s := by
      have h₁ := hu.exchange38 hp ha s 0 1
      rw [hu.exchange38_mass hp ha s] at h₁
      exact h₁
    convert! (phase_deriv20 (-c) s).mul he using 1
    simp only [symbol,Complex.ofReal_neg]
    ring
  have he := is_const_of_deriv_eq_zero (f := g)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hn : symbol (-c*t) = -symbol (c*t) := by simp [symbol]
  have hz : symbol 0 = 0 := by simp [symbol]
  simp only [g,hn,Complex.exp_neg,mul_zero,hz,Complex.exp_zero,one_mul] at he
  rw [← he,mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end

theorem Dynamics24.closes38 (H : Dynamics24 ω a P Ψ)
    (hc : ∀ b, Continuous (fun t => P (path ω (lift b) t)))
    (hs : ∀ b t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (l : ℝ) : Closes38 ω (Ψ (0,l)) := by
  have hh : Flow21 ω a P (field24 0 l) (Ψ (0,l)) := H.flow (0,l)
  refine ⟨hh.base,?_,?_⟩
  · rintro t ⟨p,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    have he := (hh.solves b x).exchange38_mass (hc b) (hs b) t
    rw [hh.zero] at he
    exact he
  · rintro t ⟨p,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    have he := (hh.solves b x).exchange38_beat (hc b) (hs b) t
    rw [hh.zero] at he
    exact he

open TwoAngles in
theorem Dynamics24.drive38 {Ω : Frequency 2} {Ψ : Flows24 2}
    (H : Dynamics24 Ω a drive23 Ψ) (l : ℝ) : Closes38 Ω (Ψ (0,l)) := by
  have hx := small 1 cross_example24.1
  have hy := field22_data zero_lt_one (twin_wiener23 hx.1) (twin_anti23 hx.2.1) Ω
  exact H.closes38 (fun b => (hy b).1) (fun b => (hy b).2) l

end KAMDrift.MatrixNF
