import KAMGauge

/-!
The Gram kernel for a common skew drive. The equation is imposed only at
individual sites. A common moving frame removes the unbounded diagonal
before taking the mixed derivative in the Hilbert space.
-/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d m : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}

/-- The common skew operator cancels on every entry, including off-diagonals. -/
theorem Physical21.gram38 {N : Bank21 m → Bank21 m} {v : ℝ → Bank21 m}
    (hu : Physical21 ω a P b N v)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hn : Continuous N) (t : ℝ) (j k : Fin m) :
    HasDerivAt (fun s => ⟪v s j,v s k⟫_ℂ)
      (⟪v t j,N (v t) k⟫_ℂ + ⟪N (v t) j,v t k⟫_ℂ) t := by
  have hi (s : ℝ) (x y : V) : ⟪rotateR a (-s) x,rotateR a (-s) y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (freeUnitary a (-s)).inner_map_map x y
  have he := HasDerivAt.inner ℂ (hu.axis22 hp hn t j) (hu.axis22 hp hn t k)
  simp only [hi,inner_add_right,inner_add_left,mv_skew_inner (ha t)] at he
  rw [add_add_add_comm,add_neg_cancel,zero_add] at he
  exact he

theorem Physical21.gram38_spin {f : Frequency m → Frequency m} {v : ℝ → Bank21 m}
    (hu : Physical21 ω a P b (spin21 f) v)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hf : Continuous f) (t : ℝ) (j k : Fin m) :
    HasDerivAt (fun s => ⟪v s j,v s k⟫_ℂ)
      (symbol (f (mass21 (v t)) k - f (mass21 (v t)) j) * ⟪v t j,v t k⟫_ℂ) t := by
  have hn : Continuous (spin21 f) := by
    refine continuous_pi fun l => ?_
    have hc := (continuous_apply l).comp (hf.comp (mass21_continuous m))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).smul (continuous_apply l)
  convert! hu.gram38 hp ha hn t j k using 1
  simp only [spin21,inner_smul_left,inner_smul_right,symbol,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_sub]
  ring

theorem Physical21.gram38_mass {f : Frequency m → Frequency m} {v : ℝ → Bank21 m}
    (hu : Physical21 ω a P b (spin21 f) v)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hf : Continuous f) (t : ℝ) :
    mass21 (v t) = mass21 (v 0) := by
  funext j
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪v r j,v r j⟫_ℂ) 0 s := by
    simpa [symbol] using hu.gram38_spin hp ha hf s j j
  have h := is_const_of_deriv_eq_zero (f := fun r => ⟪v r j,v r j⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  unfold mass21
  exact_mod_cast h

def beat38 (x : Bank21 2) : ℂ := ⟪merge21 x 0,merge21 x 1⟫_ℂ

def gap38 (x : Bank21 2) : ℝ :=
  root21 (mass21 (merge21 x)) 1 - root21 (mass21 (merge21 x)) 0

variable {u : ℝ → Bank21 2}
  (hu : Physical21 ω a P b (coupled21 root21) u)
  (hp : Continuous (fun t => P (path ω (lift b) t)))
  (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))

include hu hp ha

theorem Physical21.mass38 (t : ℝ) :
    mass21 (merge21 (u t)) = mass21 (merge21 (u 0)) :=
  hu.merge.gram38_mass hp ha (by unfold root21 mix20; fun_prop) t

theorem Physical21.beat38_deriv (t : ℝ) :
    HasDerivAt (fun s => beat38 (u s)) (symbol (gap38 (u 0)) * beat38 (u t)) t := by
  have hd := hu.merge.gram38_spin hp ha (by unfold root21 mix20; fun_prop) t 0 1
  rw [hu.mass38 hp ha t] at hd
  exact hd

theorem Physical21.beat38_eq (t : ℝ) :
    beat38 (u t) = Complex.exp (symbol (gap38 (u 0) * t)) * beat38 (u 0) := by
  let c := gap38 (u 0)
  let g := fun s => Complex.exp (symbol (-c*s)) * beat38 (u s)
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    convert! (phase_deriv20 (-c) s).mul (hu.beat38_deriv hp ha s) using 1
    simp only [c,symbol,Complex.ofReal_neg]
    ring
  have he := is_const_of_deriv_eq_zero (f := g)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hn : symbol (-c*t) = -symbol (c*t) := by simp [symbol]
  have hz : symbol 0 = 0 := by simp [symbol]
  simp only [g,hn,Complex.exp_neg,mul_zero,hz,Complex.exp_zero,one_mul] at he
  rw [← he,mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end KAMDrift.MatrixNF
