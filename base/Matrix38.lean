import Augment38

/-! A closed equation on four vectors' Gram matrix. Each derivative
is a polynomial in the entries and their real parts, including for
nonzero and noncommuting detuning and exchange. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {ω b : Frequency d} {a : ℕ → ℝ} {P Q : Point d → HS}
  {u : ℝ → Bank21 2} {h l : ℝ}

def exchange38 (i : Label38) : Label38 := (i.1,1-i.2)
def crossIndex38 (i : Label38) : Label38 := (1-i.1,i.2)

theorem cell38_cross (h l : ℝ) (x : Pair25) (i : Label38) :
    cell38 (cross24 h l x) i =
      symbol (root21 (mass21 x) i.1) • cell38 x i +
      symbol (![h,-h] i.2) • cell38 x (crossIndex38 i) +
      symbol l • cell38 x (exchange38 i) := by
  have hd (k : Fin 2) (v : V) :
      slice38 k (det24 h v) = (![h,-h] k : ℂ) • slice38 k v := by
    apply lp.ext
    funext n
    exact det24_slot h v k n
  have hf (k : Fin 2) (v : V) : slice38 k (flip24 v) = slice38 (1-k) v := by
    apply lp.ext
    funext n
    exact flip24_slot v k n
  rcases i with ⟨j,k⟩
  fin_cases j <;>
    simp [cell38,cross24,cross23,spin21,crossIndex38,exchange38,hf,hd,symbol] <;> rw [mul_smul,Complex.coe_smul]


def ode38 (h l : ℝ) (A : Matrix38) (i j : Label38) : ℂ :=
  symbol (root21 (diag38 A) j.1 - root21 (diag38 A) i.1) * A i j +
  symbol (![h,-h] j.2) * A i (crossIndex38 j) -
  symbol (![h,-h] i.2) * A (crossIndex38 i) j +
  symbol l * (A i (exchange38 j) - A (exchange38 i) j)

theorem ode38_value (h l : ℝ) (x : Pair25) (i j : Label38) :
    ode38 h l (array38 x) i j =
      ⟪cell38 x i,cell38 (cross24 h l x) j⟫_ℂ +
      ⟪cell38 (cross24 h l x) i,cell38 x j⟫_ℂ := by
  rw [ode38,diag38_array,cell38_cross,cell38_cross]
  simp only [array38,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    symbol,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

theorem Physical21.cell38_deriv {N : Pair25 → Pair25}
    (hu : Physical21 ω (a ∘ key23) Q b N u)
    (hq : ∀ t, Q (path ω (lift b) t) = twin23 (P (path ω (lift b) t)))
    (hp : Continuous (fun t => P (path ω (lift b) t))) (hn : Continuous N)
    (t : ℝ) (i : Label38) :
    HasDerivAt (fun s => rotateR a (-s) (cell38 (u s) i))
      (rotateR a (-t) (mv (P (path ω (lift b) t)) (cell38 (u t) i) +
        cell38 (N (u t)) i)) t := by
  have hc (i : Label38) : Continuous (fun x : Pair25 => cell38 x i) :=
    (slice38 i.2).continuous.comp (continuous_apply i.1)
  have hf : Continuous (fun s => mv (P (path ω (lift b) s)) (cell38 (u s) i) +
      cell38 (N (u s)) i) :=
    ((mv.continuous.comp hp).clm_apply ((hc i).comp hu.1)).add ((hc i).comp (hn.comp hu.1))
  refine movingFrame a hf (fun s n => ?_) t
  have he := hu.2 s i.1 (slot23 i.2 n)
  rw [hq,slice38_mv,Function.comp_apply,key_slot23] at he
  simp only [cell38,slice38_apply,lp.coeFn_add,Pi.add_apply]
  convert! he using 1
  abel

theorem Physical21.array38_deriv {N : Pair25 → Pair25}
    (hu : Physical21 ω (a ∘ key23) Q b N u)
    (hq : ∀ t, Q (path ω (lift b) t) = twin23 (P (path ω (lift b) t)))
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hn : Continuous N) (t : ℝ) (i j : Label38) :
    HasDerivAt (fun s => array38 (u s) i j)
      (⟪cell38 (u t) i,cell38 (N (u t)) j⟫_ℂ +
       ⟪cell38 (N (u t)) i,cell38 (u t) j⟫_ℂ) t := by
  have hi (s : ℝ) (x y : V) : ⟪rotateR a (-s) x,rotateR a (-s) y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (freeUnitary a (-s)).inner_map_map x y
  have he := HasDerivAt.inner ℂ (hu.cell38_deriv hq hp hn t i) (hu.cell38_deriv hq hp hn t j)
  simp only [hi,inner_add_right,inner_add_left,mv_skew_inner (ha t)] at he
  rw [add_add_add_comm,add_neg_cancel,zero_add] at he
  exact he

theorem Physical21.table38_deriv (hu : Physical21 ω (a ∘ key23) Q b (field24 h l) u)
    (hq : ∀ t, Q (path ω (lift b) t) = twin23 (P (path ω (lift b) t)))
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (t : ℝ) :
    HasDerivAt (fun s => table38 (u s)) (ode38 h l (table38 (u t))) t := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rw [table38,ode38_value]
  exact hu.merge38.array38_deriv hq hp ha (continuous_cross38 h l) t i j

end KAMDrift.MatrixNF
