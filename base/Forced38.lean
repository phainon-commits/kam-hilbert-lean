import Matrix38
import Torus38

/-! Allow time-dependent signed quartic forcing. The perturbation
is given in the original physical channels, with a common gauge too. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {ω b : Frequency d} {a : ℕ → ℝ} {P Q : Point d → HS}
  {u : ℝ → Bank21 2} {h l : ℝ}

def inhom38 (ω : Frequency d) (a : ℕ → ℝ) (Q : Point d → HS) (b : Frequency d)
    (N : ℝ → Pair25) (u : ℝ → Pair25) : Prop :=
  Continuous u ∧ ∀ t j i, HasDerivAt (fun s => u s j i)
    (mv (Q (path ω (lift b) t)) (u t j) i - symbol (a i) * u t j i + N t j i) t

theorem inhom38.merge {N : ℝ → Pair25} (hu : inhom38 ω a Q b N u) :
    inhom38 ω a Q b (fun s => merge21 (N s)) (fun s => merge21 (u s)) := by
  refine ⟨continuous_merge21.comp hu.1,fun t j i => ?_⟩
  fin_cases j
  · simp [merge21]
    convert! (hu.2 t 0 i).add (hu.2 t 1 i) using 1
    ring
  · simp [merge21]
    convert! (hu.2 t 0 i).sub (hu.2 t 1 i) using 1
    ring

def driven38 (h l c f : ℝ) (x : Pair25) : Pair25 :=
  field24 h l x + cubic37 c x + (f:ℂ) • contrastField38 x

def gain38 (A : Matrix38) (f : ℝ) : ℝ := f * (diag38 A 0 + diag38 A 1)

def drivenODE38 (h l f : ℝ) (A : Matrix38) (i j : Label38) : ℂ :=
  ode38 h l A i j + symbol (gain38 A f) * (A i (crossIndex38 j) - A (crossIndex38 i) j)

theorem gain38_value (x : Pair25) (f : ℝ) :
    gain38 (table38 x) f = 2 * f * total37 x := by
  have hm := merge21_mass x
  rw [Fin.sum_univ_two] at hm
  rw [gain38,diag38_table,hm,total37]
  ring

theorem merge38_driven (h l c f : ℝ) (x : Pair25) (j : Fin 2) :
    merge21 (driven38 h l c f x) j = cross24 h l (merge21 x) j +
      symbol (c*total37 x + 2*f*(beat38 x).re) • merge21 x j +
      symbol (gain38 (table38 x) f) • merge21 x (1-j) := by
  rw [← merge38_field,gain38_value,beat38_real_torus]
  fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,merge21,driven38,cubic37,contrastField38,total37,Fin.sum_univ_two,
    symbol,Pi.smul_apply,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one, sub_zero,sub_self,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_neg,Complex.ofReal_sub] <;> module

theorem driven38_value (h l c f : ℝ) (x : Pair25) (i j : Label38) :
    drivenODE38 h l f (table38 x) i j =
      ⟪cell38 (merge21 x) i,cell38 (merge21 (driven38 h l c f x)) j⟫_ℂ +
      ⟪cell38 (merge21 (driven38 h l c f x)) i,cell38 (merge21 x) j⟫_ℂ := by
  have hc (k : Label38) : cell38 (merge21 (driven38 h l c f x)) k =
      cell38 (cross24 h l (merge21 x)) k +
      symbol (c*total37 x + 2*f*(beat38 x).re) • cell38 (merge21 x) k +
      symbol (gain38 (table38 x) f) • cell38 (merge21 x) (crossIndex38 k) := by
    rw [cell38,merge38_driven,map_add,map_add,map_smul,map_smul]
    rfl
  rw [drivenODE38,table38,ode38_value,hc,hc]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    symbol,map_mul,Complex.conj_I,Complex.conj_ofReal,table38,array38]
  ring

theorem inhom38.cell38_deriv {N : ℝ → Pair25}
    (hu : inhom38 ω (a ∘ key23) Q b N u)
    (hq : ∀ t, Q (path ω (lift b) t) = twin23 (P (path ω (lift b) t)))
    (hp : Continuous (fun t => P (path ω (lift b) t))) (hn : Continuous N)
    (t : ℝ) (i : Label38) :
    HasDerivAt (fun s => rotateR a (-s) (cell38 (u s) i))
      (rotateR a (-t) (mv (P (path ω (lift b) t)) (cell38 (u t) i) +
        cell38 (N t) i)) t := by
  have hc (i : Label38) : Continuous (fun x : Pair25 => cell38 x i) :=
    (slice38 i.2).continuous.comp (continuous_apply i.1)
  have hf : Continuous (fun s => mv (P (path ω (lift b) s)) (cell38 (u s) i) +
      cell38 (N s) i) :=
    ((mv.continuous.comp hp).clm_apply ((hc i).comp hu.1)).add ((hc i).comp hn)
  refine movingFrame a hf (fun s n => ?_) t
  have he := hu.2 s i.1 (slot23 i.2 n)
  rw [hq,slice38_mv,Function.comp_apply,key_slot23] at he
  simp only [cell38,slice38_apply,lp.coeFn_add,Pi.add_apply]
  convert! he using 1
  abel

theorem inhom38.array38_deriv {N : ℝ → Pair25}
    (hu : inhom38 ω (a ∘ key23) Q b N u)
    (hq : ∀ t, Q (path ω (lift b) t) = twin23 (P (path ω (lift b) t)))
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hn : Continuous N) (t : ℝ) (i j : Label38) :
    HasDerivAt (fun s => array38 (u s) i j)
      (⟪cell38 (u t) i,cell38 (N t) j⟫_ℂ +
       ⟪cell38 (N t) i,cell38 (u t) j⟫_ℂ) t := by
  have hi (s : ℝ) (x y : V) : ⟪rotateR a (-s) x,rotateR a (-s) y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (freeUnitary a (-s)).inner_map_map x y
  have he := HasDerivAt.inner ℂ (hu.cell38_deriv hq hp hn t i) (hu.cell38_deriv hq hp hn t j)
  simp only [hi,inner_add_right,inner_add_left,mv_skew_inner (ha t)] at he
  rw [add_add_add_comm,add_neg_cancel,zero_add] at he
  exact he

theorem inhom38.forced {c f : ℝ → ℝ}
    (hu : inhom38 ω (a ∘ key23) Q b (fun s => driven38 h l (c s) (f s) (u s)) u)
    (hc : Continuous c) (hf : Continuous f)
    (hq : ∀ t, Q (path ω (lift b) t) = twin23 (P (path ω (lift b) t)))
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (t : ℝ) :
    HasDerivAt (fun s => table38 (u s)) (drivenODE38 h l (f t) (table38 (u t))) t := by
  have hh : Continuous contrastField38 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [contrastField38,mass21,symbol] <;> fun_prop
  have hn : Continuous (fun s => driven38 h l (c s) (f s) (u s)) :=
    (((field24_law h l).smooth.continuous.comp hu.1).add
      (cubic37_analytic.continuous.comp (hc.prodMk hu.1))).add
        ((Complex.continuous_ofReal.comp hf).smul (hh.comp hu.1))
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rw [driven38_value]
  exact hu.merge.array38_deriv hq hp ha (continuous_merge21.comp hn) t i j

end KAMDrift.MatrixNF
