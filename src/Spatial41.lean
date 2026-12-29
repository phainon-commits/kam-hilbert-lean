import FlowUnique41
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Common spatial motion of the selected shell. The diagonal spectrum may be
unbounded. The resulting orbit is continuous in Hilbert norm and satisfies the
site equations at every real time. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

/-- The same complex linear operator on both components of a Hilbert pair. -/
def commonPair41 (L : Space25 →ₗ[ℂ] Space25) (x : Pair25) : Pair25 :=
  fun j => L (x j)

@[simp] theorem commonPair41_apply (L : Space25 →ₗ[ℂ] Space25)
    (x : Pair25) (j : Fin 2) : commonPair41 L x j = L (x j) := rfl

theorem commonPair41_add (L : Space25 →ₗ[ℂ] Space25) (x y : Pair25) :
    commonPair41 L (x+y) = commonPair41 L x + commonPair41 L y := by
  funext j
  exact L.map_add (x j) (y j)

theorem commonPair41_csmul (L : Space25 →ₗ[ℂ] Space25) (r : ℂ) (x : Pair25) :
    commonPair41 L (r • x) = r • commonPair41 L x := by
  funext j
  exact L.map_smul r (x j)

theorem commonPair41_rsmul (L : Space25 →ₗ[ℂ] Space25) (r : ℝ) (x : Pair25) :
    commonPair41 L (r • x) = r • commonPair41 L x := by
  funext j
  exact L.map_smul_of_tower r (x j)

theorem commonPair41_swap (L : Space25 →ₗ[ℂ] Space25) (x : Pair25) :
    commonPair41 L (swap41 x) = swap41 (commonPair41 L x) := by
  rw [swap41_eval, swap41_eval]
  funext j
  fin_cases j <;> rfl

theorem commonPair41_diag (L : Space25 →ₗ[ℂ] Space25) (x : Pair25) :
    commonPair41 L (diag41 x) = diag41 (commonPair41 L x) := by
  rw [diag41_eval, diag41_eval]
  funext j
  fin_cases j <;> simp

theorem commonPair41_cross (L : Space25 →ₗ[ℂ] Space25) (x : Pair25) :
    commonPair41 L (cross41 x) = cross41 (commonPair41 L x) := by
  rw [cross41_eval, cross41_eval]
  funext j
  fin_cases j <;> simp

theorem commonPair41_rowField (L : Space25 →ₗ[ℂ] Space25)
    (δ p q t : ℝ) (x : Pair25) :
    commonPair41 L (rowField41 δ p q t x) = rowField41 δ p q t (commonPair41 L x) := by
  simp only [rowField41, commonPair41_csmul, commonPair41_rsmul, commonPair41_add,
    commonPair41_swap, commonPair41_diag, commonPair41_cross]

theorem commonPair41_inner (L : Space25 →ₗᵢ[ℂ] Space25)
    (x : Pair25) (j l : Fin 2) :
    ⟪commonPair41 L.toLinearMap x j, commonPair41 L.toLinearMap x l⟫_ℂ =
      ⟪x j, x l⟫_ℂ := L.inner_map_map _ _

theorem commonPair41_merge (L : Space25 →ₗ[ℂ] Space25) (x : Pair25) :
    merge21 (commonPair41 L x) = commonPair41 L (merge21 x) := by
  funext j
  fin_cases j <;> simp [merge21]

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}

theorem commonPair41_shell (L : Space25 →ₗᵢ[ℂ] Space25)
    (b : Frequency d) (x : Pair25) :
    Shell40 m (b, commonPair41 L.toLinearMap x) ↔ Shell40 m (b,x) := by
  have htotal : total37 (commonPair41 L.toLinearMap x) = total37 x := by
    unfold total37
    apply Finset.sum_congr rfl
    intro j hj
    change ‖L (x j)‖ ^ 2 = ‖x j‖ ^ 2
    rw [L.norm_map]
  have haxis : axis39 (commonPair41 L.toLinearMap x) = axis39 x := by
    unfold axis39
    rw [commonPair41_inner]
  have hbeat : beat38 (commonPair41 L.toLinearMap x) = beat38 x := by
    unfold beat38
    rw [commonPair41_merge, commonPair41_inner]
  simp only [Shell40, htotal, haxis, hbeat]

theorem commonPair41_target (L : Space25 →ₗ[ℂ] Space25)
    (m ε : ℝ) (f : Frequency d → ℝ) (b : Frequency d) (x : Pair25) :
    commonPair41 L (target41 m ε f b x) = target41 m ε f b (commonPair41 L x) :=
  commonPair41_rowField L _ _ _ _ x

theorem target41_along_continuous {X : Type*} [TopologicalSpace X]
    (m ε : ℝ) (hf : Continuous f) {b : X → Frequency d} {x : X → Pair25}
    (hb : Continuous b) (hx : Continuous x) :
    Continuous (fun s => target41 m ε f (b s) (x s)) := by
  have hfb : Continuous (fun s => f (b s)) := hf.comp hb
  have hcoeff : Continuous (fun s => (speed39 m 0, (0 : ℝ), 4 * m * ε * f (b s), (0 : ℝ))) :=
    continuous_const.prodMk (continuous_const.prodMk
      ((continuous_const.mul hfb).prodMk continuous_const))
  have harg := hcoeff.prodMk hx
  have hfield := rowField41_continuous.comp harg
  simpa only [Function.comp_def, target41] using! hfield

theorem target41_joint_continuous (m ε : ℝ) (hf : Continuous f) :
    Continuous (fun z : Point40 d => target41 m ε f z.1 z.2) :=
  target41_along_continuous m ε hf
    (continuous_fst : Continuous (fun z : Point40 d => z.1))
    (continuous_snd : Continuous (fun z : Point40 d => z.2))

theorem target41_row_continuous {X : Type*} [TopologicalSpace X]
    (m ε : ℝ) (hf : Continuous f) {b : X → Frequency d} {x : X → Pair25}
    (hb : Continuous b) (hx : Continuous x) (j : Fin 2) :
    Continuous (fun s => target41 m ε f (b s) (x s) j) := by
  have hfield := target41_along_continuous m ε hf hb hx
  have heval : Continuous (fun y : Pair25 => y j) := continuous_apply j
  have hrow := heval.comp hfield
  simpa only [Function.comp_def] using! hrow

def rotateRIsometry41 (a : ℕ → ℝ) (t : ℝ) : Space25 →ₗᵢ[ℂ] Space25 where
  toLinearMap := {
    toFun := rotateR a t
    map_add' := rotate_plus a t
    map_smul' := by
      intro r x
      apply lp.ext
      funext k
      simp only [RingHom.id_apply, rotateR_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring }
  norm_map' := norm_rotateR a t

def spatialRotate41 (a : ℕ → ℝ) (w t : ℝ) (x : Pair25) : Pair25 :=
  commonPair41 (rotateRIsometry41 (fun k => a k - w) t).toLinearMap x

theorem spatialRotate41_apply (a : ℕ → ℝ) (w t : ℝ) (x : Pair25) (j : Fin 2) :
    spatialRotate41 a w t x j = rotateR (fun k => a k - w) t (x j) := rfl

theorem spatialRotate41_coord (a : ℕ → ℝ) (w t : ℝ) (x : Pair25)
    (j : Fin 2) (k : ℕ) :
    spatialRotate41 a w t x j k = Complex.exp (symbol (w-a k) * t) * x j k := by
  rw [spatialRotate41_apply, rotateR_apply]
  rw [show -(symbol (a k-w)) = symbol (w-a k) by
    simp only [symbol, Complex.ofReal_sub]
    ring]

theorem spatialRotate41_zero (a : ℕ → ℝ) (w : ℝ) (x : Pair25) :
    spatialRotate41 a w 0 x = x := by
  funext j
  exact rotateR_zero _ _

theorem spatialRotate41_add (a : ℕ → ℝ) (w s t : ℝ) (x : Pair25) :
    spatialRotate41 a w (s+t) x = spatialRotate41 a w s (spatialRotate41 a w t x) := by
  funext j
  exact rotateR_add _ s t (x j)

theorem spatialRotate41_inverse (a : ℕ → ℝ) (w t : ℝ) (x : Pair25) :
    spatialRotate41 a w (-t) (spatialRotate41 a w t x) = x := by
  rw [← spatialRotate41_add, neg_add_cancel, spatialRotate41_zero]

theorem spatialRotate41_inverse' (a : ℕ → ℝ) (w t : ℝ) (x : Pair25) :
    spatialRotate41 a w t (spatialRotate41 a w (-t) x) = x := by
  rw [← spatialRotate41_add, add_neg_cancel, spatialRotate41_zero]

theorem spatialRotate41_continuous (a : ℕ → ℝ) (w : ℝ) :
    Continuous (fun z : ℝ × Pair25 => spatialRotate41 a w z.1 z.2) := by
  apply continuous_pi
  intro j
  exact (rotateR_continuous (fun k => a k-w)).comp
    (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

theorem spatialRotate41_inner (a : ℕ → ℝ) (w t : ℝ) (x : Pair25) (j l : Fin 2) :
    ⟪spatialRotate41 a w t x j, spatialRotate41 a w t x l⟫_ℂ = ⟪x j, x l⟫_ℂ :=
  commonPair41_inner _ x j l

theorem spatialRotate41_shell (a : ℕ → ℝ) (w t : ℝ) (b : Frequency d) (x : Pair25) :
    Shell40 m (b, spatialRotate41 a w t x) ↔ Shell40 m (b,x) :=
  commonPair41_shell _ b x

theorem Shell40.gram41 {b : Frequency d} {x : Pair25} (hx : Shell40 m (b,x))
    (j l : Fin 2) : ⟪x j, x l⟫_ℂ = if j = l then ((m/2 : ℝ) : ℂ) else 0 := by
  have hmass : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = m := by
    simpa only [total37, Fin.sum_univ_two, mass21] using hx.1
  have hdiff : ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 = 0 := by
    simpa only [beat38_real_torus, mass21] using hx.2.2.1
  have h0 : ‖x 0‖ ^ 2 = m/2 := by linarith only [hmass, hdiff]
  have h1 : ‖x 1‖ ^ 2 = m/2 := by linarith only [hmass, hdiff]
  have diagonal (i : Fin 2) (hi : ‖x i‖ ^ 2 = m/2) :
      ⟪x i, x i⟫_ℂ = ((m/2 : ℝ) : ℂ) := calc
    _ = (Complex.ofReal ‖x i‖) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x i)
    _ = Complex.ofReal (‖x i‖ ^ 2) := (Complex.ofReal_pow ‖x i‖ 2).symm
    _ = _ := congrArg Complex.ofReal hi
  have hc : ⟪x 0, x 1⟫_ℂ = 0 := by
    have hr : 2 * (⟪x 0, x 1⟫_ℂ).re = 0 := hx.2.1
    have hi : -2 * (⟪x 0, x 1⟫_ℂ).im = 0 := (beat39_im x).symm.trans hx.2.2.2
    refine Complex.ext ?_ ?_
    · rw [Complex.zero_re]
      linarith only [hr]
    · rw [Complex.zero_im]
      linarith only [hi]
  have hc' : ⟪x 1, x 0⟫_ℂ = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ) (x 1) (x 0), hc, map_zero]
  fin_cases j <;> fin_cases l
  · exact diagonal 0 h0
  · exact hc
  · exact hc'
  · exact diagonal 1 h1

theorem spatialRotate41_target (a : ℕ → ℝ) (w t m ε : ℝ)
    (f : Frequency d → ℝ) (b : Frequency d) (x : Pair25) :
    spatialRotate41 a w t (target41 m ε f b x) = target41 m ε f b (spatialRotate41 a w t x) :=
  commonPair41_target _ _ _ _ _ _

/-- The site velocity, with the common diagonal and the scalar phase restored. -/
def spatialVelocity41 (a : ℕ → ℝ) (w m ε : ℝ) (f : Frequency d → ℝ)
    (b : Frequency d) (x : Pair25) (j : Fin 2) (k : ℕ) : ℂ :=
  free27 a (x j) k + symbol w * x j k + target41 m ε f b x j k

theorem spatialVelocity41_eq (a : ℕ → ℝ) (w m ε : ℝ) (f : Frequency d → ℝ)
    (b : Frequency d) (x : Pair25) (j : Fin 2) (k : ℕ) :
    spatialVelocity41 a w m ε f b x j k =
      target41 m ε f b x j k - symbol (a k-w) * x j k := by
  simp only [spatialVelocity41, free27, symbol, Complex.ofReal_sub]
  ring

/-- Restore the common spatial evolution along an arbitrary reduced trajectory. -/
def restoreSpatial41 (a : ℕ → ℝ) (w : ℝ) (y : ℝ → Point40 d) (t : ℝ) : Point40 d :=
  ((y t).1, spatialRotate41 a w t (y t).2)

theorem restoreSpatial41_zero (a : ℕ → ℝ) (w : ℝ) (y : ℝ → Point40 d) :
    restoreSpatial41 a w y 0 = y 0 := by
  exact Prod.ext rfl (spatialRotate41_zero a w (y 0).2)

theorem restoreSpatial41_continuous (a : ℕ → ℝ) (w : ℝ) {y : ℝ → Point40 d}
    (hy : Continuous y) : Continuous (restoreSpatial41 a w y) :=
  (continuous_fst.comp hy).prodMk
    ((spatialRotate41_continuous a w).comp (continuous_id.prodMk (continuous_snd.comp hy)))

theorem restoreSpatial41_shell (a : ℕ → ℝ) (w : ℝ) (y : ℝ → Point40 d) (t : ℝ) :
    Shell40 m (restoreSpatial41 a w y t) ↔ Shell40 m (y t) :=
  spatialRotate41_shell a w t (y t).1 (y t).2

theorem restoreSpatial41_deriv (a : ℕ → ℝ) (w : ℝ) {y : ℝ → Point40 d}
    (hy : ∀ s, HasDerivAt y (Ω,target41 m ε f (y s).1 (y s).2) s)
    (t : ℝ) (j : Fin 2) (k : ℕ) :
    HasDerivAt (fun s => (restoreSpatial41 a w y s).2 j k)
      (spatialVelocity41 a w m ε f (restoreSpatial41 a w y t).1
        (restoreSpatial41 a w y t).2 j k) t := by
  let p : ℕ → ℝ := fun k => a k-w
  let x : ℝ → Pair25 := fun s => (restoreSpatial41 a w y s).2
  let r : ℝ → Pair25 := fun s => target41 m ε f (y s).1 (x s)
  have hy₂ : HasDerivAt (fun s => (y s).2) (target41 m ε f (y t).1 (y t).2) t :=
    (ContinuousLinearMap.snd ℝ (Frequency d) Pair25).hasFDerivAt.comp_hasDerivAt t (hy t)
  have hpath : (fun s => rotateR p (-s) (x s j)) = fun s => (y s).2 j := by
    funext s
    exact congrFun (spatialRotate41_inverse a w s (y s).2) j
  have hvel : rotateR p (-t) (r t j) = target41 m ε f (y t).1 (y t).2 j := by
    have hr : r t j = rotateR p t (target41 m ε f (y t).1 (y t).2 j) :=
      (congrFun (spatialRotate41_target a w t m ε f (y t).1 (y t).2) j).symm
    rw [hr, ← rotateR_add, neg_add_cancel, rotateR_zero]
  have hframe : HasDerivAt (fun s => rotateR p (-s) (x s j)) (rotateR p (-t) (r t j)) t := by
    rw [hpath, hvel]
    exact (hasDerivAt_pi.mp hy₂) j
  rw [spatialVelocity41_eq]
  exact unframe p (u := fun s => x s j) (v := fun s => r s j) hframe k

/-- Removing the diagonal phase recovers a strong Hilbert derivative from only
coordinatewise derivatives of a continuous spatial orbit. -/
theorem spatialToReduced41_deriv (a : ℕ → ℝ) (w : ℝ)
    {b : ℝ → Frequency d} (hb : Continuous b) (hf : Continuous f)
    {x : ℝ → Pair25} (hx : Continuous x)
    (hsite : ∀ t j k, HasDerivAt (fun s => x s j k)
      (spatialVelocity41 a w m ε f (b t) (x t) j k) t)
    (t : ℝ) : HasDerivAt (fun s => spatialRotate41 a w (-s) (x s))
      (target41 m ε f (b t) (spatialRotate41 a w (-t) (x t))) t := by
  rw [← spatialRotate41_target]
  apply hasDerivAt_pi.mpr
  intro j
  let r : ℝ → Space25 := fun s => target41 m ε f (b s) (x s) j
  have hr : Continuous r := target41_row_continuous m ε hf hb hx j
  have he (s : ℝ) (k : ℕ) : HasDerivAt (fun q => x q j k)
      (r s k - symbol (a k-w) * x s j k) s := by
    simpa only [spatialVelocity41_eq, r] using hsite s j k
  exact movingFrame (fun k => a k-w) (u := fun s => x s j) (v := r) hr he t

/-- Uniqueness in the class of continuous trajectories with site derivatives,
on a fixed angular path. The reduced Lipschitz theorem supplies the uniqueness. -/
theorem spatial_solution_unique41 (a : ℕ → ℝ) (w : ℝ)
    {b : ℝ → Frequency d} (hb : Continuous b) (hf : Continuous f) {B : ℝ}
    (hB : ∀ b, |f b| ≤ B) {x y : ℝ → Pair25} (hx : Continuous x) (hy : Continuous y)
    (hxs : ∀ t j k, HasDerivAt (fun s => x s j k)
      (spatialVelocity41 a w m ε f (b t) (x t) j k) t)
    (hys : ∀ t j k, HasDerivAt (fun s => y s j k)
      (spatialVelocity41 a w m ε f (b t) (y t) j k) t)
    {t₀ : ℝ} (h₀ : x t₀ = y t₀) : x = y := by
  have hi := congrArg (spatialRotate41 a w (-t₀)) h₀
  have he := target_solution_unique41 hB b
    (spatialToReduced41_deriv a w hb hf hx hxs)
    (spatialToReduced41_deriv a w hb hf hy hys) hi
  funext t
  have he' := congrArg (spatialRotate41 a w t) (congrFun he t)
  simpa only [spatialRotate41_inverse'] using he'

variable {c : Chain40 Ω δ γ γ₀ h e}

/-- Actual restored orbit from the reduced normalizing chart with arbitrary real spectrum. -/
def Chain40.spatialOrbit41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (a : ℕ → ℝ) (w m : ℝ) (z : Point40 d) : ℝ → Point40 d :=
  restoreSpatial41 a w (fun t => c.perturbed41 hh m t z)

theorem Chain40.spatialOrbit41_zero (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (a : ℕ → ℝ) (w m : ℝ) (z : Point40 d) :
    c.spatialOrbit41 hh a w m z 0 = z := by
  rw [spatialOrbit41, restoreSpatial41_zero, c.perturbed41_zero]

theorem ReducedFlow41.spatialOrbit41_continuous {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ) (w : ℝ)
    {z : Point40 d} (hz : Shell40 m z) :
    Continuous (c.spatialOrbit41 hh a w m z) :=
  restoreSpatial41_continuous a w <|
    continuous_iff_continuousAt.mpr fun t => (r.velocity hz t).continuousAt

theorem ReducedFlow41.spatialOrbit41_shell {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ) (w : ℝ)
    {z : Point40 d} (hz : Shell40 m z) (t : ℝ) :
    Shell40 m (c.spatialOrbit41 hh a w m z t) :=
  (restoreSpatial41_shell a w (fun s => c.perturbed41 hh m s z) t).2 (r.shell hz t)

theorem ReducedFlow41.spatialOrbit41_gram {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ) (w : ℝ)
    {z : Point40 d} (hz : Shell40 m z) (t : ℝ) (j l : Fin 2) :
    ⟪(c.spatialOrbit41 hh a w m z t).2 j, (c.spatialOrbit41 hh a w m z t).2 l⟫_ℂ =
      ⟪z.2 j, z.2 l⟫_ℂ :=
  ((r.spatialOrbit41_shell a w hz t).gram41 j l).trans (hz.gram41 j l).symm

theorem ReducedFlow41.spatialOrbit41_coord {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ) (w : ℝ)
    {z : Point40 d} (hz : Shell40 m z) (t : ℝ) (j : Fin 2) (k : ℕ) :
    HasDerivAt (fun s => (c.spatialOrbit41 hh a w m z s).2 j k)
      (spatialVelocity41 a w m ε f (c.spatialOrbit41 hh a w m z t).1
        (c.spatialOrbit41 hh a w m z t).2 j k) t :=
  restoreSpatial41_deriv a w (r.velocity hz) t j k

theorem Chain40.spatialOrbit41_angle (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (a : ℕ → ℝ) (w m : ℝ) (z : Point40 d) (t : ℝ) :
    (c.spatialOrbit41 hh a w m z t).1 = angle41 Ω z.1 t := rfl

theorem Chain40.spatialOrbit41_angle_deriv (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (a : ℕ → ℝ) (w m : ℝ) (z : Point40 d) (t : ℝ) :
    HasDerivAt (fun s => (c.spatialOrbit41 hh a w m z s).1) Ω t :=
  angle41_deriv Ω z.1 t

/-- With the scalar choice \(w=2W'(m)\), the same equation includes the
mass-only Hamiltonian contribution evaluated at the actual state. -/
theorem ReducedFlow41.spatialOrbit41_massPhase {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ)
    {W : ℝ → ℝ} {W' : ℝ} (hW : HasDerivAt W W' m)
    {z : Point40 d} (hz : Shell40 m z) (t : ℝ) (j : Fin 2) (k : ℕ) :
    let x := c.spatialOrbit41 hh a (2*W') m z
    HasDerivAt (fun s => (x s).2 j k)
      (free27 a ((x t).2 j) k +
        symbol (2*deriv W (total37 (x t).2)) * (x t).2 j k +
        target41 m ε f (x t).1 (x t).2 j k) t := by
  dsimp only
  have hm := (r.spatialOrbit41_shell a (2*W') hz t).1
  simpa only [spatialVelocity41, hm, hW.deriv] using
    r.spatialOrbit41_coord a (2*W') hz t j k

section CommonTrain

variable {T : Train26 d} {a : ℕ → ℝ}

theorem Train26.act_shell41 (T : Train26 d) (b : Frequency d) (x : Pair25) :
    Shell40 m (b,T.act (base25 b) x) ↔ Shell40 m (b,x) := by
  let L : Space25 →ₗᵢ[ℂ] Space25 := ⟨(T.top (base25 b)).toLinearMap, T.top_norm (base25 b)⟩
  exact commonPair41_shell L b x

theorem Train26.act_target41 (T : Train26 d) (p : Ang25 d) (m ε : ℝ)
    (f : Frequency d → ℝ) (b : Frequency d) (x : Pair25) (j : Fin 2) :
    T.top p (target41 m ε f b x j) = target41 m ε f b (T.act p x) j := by
  have hpair (y : Pair25) : commonPair41 (T.top p).toLinearMap y = T.act p y := by
    funext l
    simp only [commonPair41_apply, T.act_apply]
  have hc := congrFun (commonPair41_target (T.top p).toLinearMap m ε f b x) j
  simpa only [hpair, T.act_apply] using! hc

theorem Train26.undo_target41 (T : Train26 d) (p : Ang25 d) (m ε : ℝ)
    (f : Frequency d → ℝ) (b : Frequency d) (x : Pair25) (j : Fin 2) :
    T.bottom p (target41 m ε f b x j) = target41 m ε f b (T.undo p x) j := by
  have hpair (y : Pair25) : commonPair41 (T.bottom p).toLinearMap y = T.undo p y := by
    funext l
    simp only [commonPair41_apply, T.undo_apply]
  have hc := congrFun (commonPair41_target (T.bottom p).toLinearMap m ε f b x) j
  simpa only [hpair, T.undo_apply] using! hc

/-- The new common bounded term is the controlled drift of the train conjugated
from input to output coordinates. -/
def trainSpatialVelocity41 (H : Control28 T a Ω) (w m ε : ℝ)
    (f : Frequency d → ℝ) (b : Frequency d) (x : Pair25) (j : Fin 2) (k : ℕ) : ℂ :=
  spatialVelocity41 a w m ε f b x j k +
    T.top (base25 b) (H.total (base25 b) (T.bottom (base25 b) (x j))) k

private theorem Control28.spatial_forward_velocity41 (H : Control28 T a Ω) (w m ε : ℝ)
    (f : Frequency d → ℝ) (b : Frequency d) (x : Pair25) (j : Fin 2) (k : ℕ) :
    let p := base25 b
    free27 a (T.top p (x j)) k +
        T.top p (symbol w • x j + target41 m ε f b x j + H.total p (x j)) k =
      trainSpatialVelocity41 H w m ε f b (T.act p x) j k := by
  dsimp only
  simp only [trainSpatialVelocity41, spatialVelocity41, T.act_apply, T.bottom_top,
    map_add, map_smul, T.act_target41, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_assoc]

theorem Control28.spatial_forward41 (H : Control28 T a Ω) (w : ℝ) (b : Frequency d)
    (hf : Continuous f) {x : ℝ → Pair25} (hx : Continuous x)
    (hsite : ∀ t j k, HasDerivAt (fun s => x s j k)
      (spatialVelocity41 a w m ε f (angle41 Ω b t) (x t) j k) t)
    (t : ℝ) (j : Fin 2) (k : ℕ) :
    HasDerivAt (fun s => T.act (base25 (angle41 Ω b s)) (x s) j k)
      (trainSpatialVelocity41 H w m ε f (angle41 Ω b t)
        (T.act (base25 (angle41 Ω b t)) (x t)) j k) t := by
  let q : ℝ → Frequency d := angle41 Ω b
  let v : ℝ → Space25 := fun s => symbol w • x s j + target41 m ε f (q s) (x s) j
  have hq : Continuous q :=
    continuous_iff_continuousAt.mpr fun s => (angle41_deriv Ω b s).continuousAt
  have hxj : Continuous (fun s => x s j) := (continuous_apply j).comp hx
  have hphase : Continuous (fun s : ℝ => symbol w • x s j) :=
    (continuous_const (y := symbol w)).smul hxj
  have hrow := target41_row_continuous m ε hf hq hx j
  have hv : Continuous v := hphase.add hrow
  have he (s : ℝ) (i : ℕ) : HasDerivAt (fun u => x u j i)
      (free27 a (x s j) i + v s i) s := by
    simpa only [v, q, spatialVelocity41, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_assoc] using hsite s j i
  have hd := H.forward_coord b (fun s => x s j) v hxj hv he t k
  have hr := H.spatial_forward_velocity41 w m ε f (q t) (x t) j k
  dsimp only [q, angle41] at hr
  dsimp only [q, angle41, v] at hd
  rw [hr] at hd
  simpa only [angle41, T.act_apply] using! hd

theorem base25_continuous41 : Continuous (base25 : Frequency d → Ang25 d) := by
  apply continuous_pi
  intro k
  have hk : Continuous (fun b : Frequency d => b k) := continuous_apply k
  have he := Circle.exp.continuous.comp hk
  simpa only [Function.comp_def, base25] using! he

theorem trainAlong41_continuous {X : Type*} [TopologicalSpace X]
    {F : State25 d → Pair25} (hF : Continuous F) {x : X → Point40 d} (hx : Continuous x) :
    Continuous (fun t => ((x t).1, F (base25 (x t).1, (x t).2))) := by
  have hfst : Continuous (fun t => (x t).1) := continuous_fst.comp hx
  have hsnd : Continuous (fun t => (x t).2) := continuous_snd.comp hx
  have hp : Continuous (fun t => base25 (x t).1) := base25_continuous41.comp hfst
  have harg : Continuous (fun t => ((base25 (x t).1, (x t).2) : State25 d)) :=
    hp.prodMk hsnd
  have hF' := hF.comp harg
  have hr := hfst.prodMk hF'
  simpa only [Function.comp_def] using! hr

/-- Apply the train along the actual external angle of the restored orbit. -/
def Chain40.trainSpatialOrbit41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (T : Train26 d) (a : ℕ → ℝ) (w m : ℝ) (z : Point40 d) (t : ℝ) : Point40 d :=
  let x := c.spatialOrbit41 hh a w m z t
  (x.1,T.act (base25 x.1) x.2)

theorem ReducedFlow41.trainSpatialOrbit41_shell {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (T : Train26 d) (a : ℕ → ℝ) (w : ℝ)
    {z : Point40 d} (hz : Shell40 m z) (t : ℝ) :
    Shell40 m (c.trainSpatialOrbit41 hh T a w m z t) :=
  (T.act_shell41 _ _).2 (r.spatialOrbit41_shell a w hz t)

theorem ReducedFlow41.trainSpatialOrbit41_gram {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (T : Train26 d) (a : ℕ → ℝ) (w : ℝ)
    {z : Point40 d} (hz : Shell40 m z) (t : ℝ) (j l : Fin 2) :
    ⟪(c.trainSpatialOrbit41 hh T a w m z t).2 j, (c.trainSpatialOrbit41 hh T a w m z t).2 l⟫_ℂ =
      ⟪z.2 j, z.2 l⟫_ℂ :=
  ((r.trainSpatialOrbit41_shell T a w hz t).gram41 j l).trans (hz.gram41 j l).symm

theorem ReducedFlow41.trainSpatialOrbit41_continuous {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (T : Train26 d) (a : ℕ → ℝ) (w : ℝ)
    {z : Point40 d} (hz : Shell40 m z) :
    Continuous (c.trainSpatialOrbit41 hh T a w m z) := by
  have hx := r.spatialOrbit41_continuous a w hz
  have hc := trainAlong41_continuous T.act_cont hx
  simpa only [Chain40.trainSpatialOrbit41] using! hc

theorem ReducedFlow41.trainSpatialOrbit41_coord {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (H : Control28 T a Ω) (w : ℝ) (hf : Continuous f)
    {z : Point40 d} (hz : Shell40 m z) (t : ℝ) (j : Fin 2) (k : ℕ) :
    HasDerivAt (fun s => (c.trainSpatialOrbit41 hh T a w m z s).2 j k)
      (trainSpatialVelocity41 H w m ε f (c.trainSpatialOrbit41 hh T a w m z t).1
        (c.trainSpatialOrbit41 hh T a w m z t).2 j k) t := by
  let x : ℝ → Pair25 := fun s => (c.spatialOrbit41 hh a w m z s).2
  have hx : Continuous x := continuous_snd.comp (r.spatialOrbit41_continuous a w hz)
  exact H.spatial_forward41 w z.1 hf hx (r.spatialOrbit41_coord a w hz) t j k

end CommonTrain

end KAMDrift.MatrixNF

