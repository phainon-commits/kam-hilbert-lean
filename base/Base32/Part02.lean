import Base32.Part01

/- KAMGeneral.SeriesPeriodic -/
section

/-!
Periodicity of synthesis is a termwise identity on all complex angles.
Only the separate regularity assertions require summability and a width loss.
-/
namespace KAMGeneral.Band

open KAMGeneral.Divisor

variable {d : ℕ} {ρ σ : ℝ}

/-- A full period of the lifted angles maps to zero in the unit torus. -/
theorem wrap_period (m : Mode d) :
    wrap (fun j => 2 * Real.pi * (m j : ℝ)) = 0 := by
  have hp : 2 * Real.pi ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  funext j
  refine (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m j, ?_⟩
  rw [zsmul_eq_mul, mul_one, eq_div_iff hp, mul_comm]

/-- Each wave is periodic even off the real slice. -/
theorem periodic_plane (k : Mode d) : Periodic (plane k) := by
  intro z m
  have ht : wrap (fun j => 2 * Real.pi * (m j : ℝ)) = wrap (0 : Frequency d) := by
    rw [wrap_period]
    symm
    funext j
    simp [wrap]
  have h0 : lift (0 : Frequency d) = 0 := by
    funext j
    simp [lift]
  rw [plane, map_add, Complex.exp_add]
  change plane k z * plane k (lift (fun j => 2 * Real.pi * (m j : ℝ))) = plane k z
  have hone : plane k 0 = 1 := by rw [plane, map_zero, Complex.exp_zero]
  rw [← unit_wave, ht, unit_wave, h0, hone, mul_one]

/-- The same identity works for vector- or operator-valued coefficient data. -/
theorem synth_period_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : Mode d → E) (z : Point d) (m : Mode d) :
    synth a (z + lift (fun j => 2 * Real.pi * (m j : ℝ))) = synth a z := by
  exact tsum_congr fun k => by rw [periodic_plane k z m]

theorem periodic_synth (a : Mode d → ℂ) : Periodic (synth a) :=
  synth_period_shift a

theorem periodic_gradient (a : Mode d → ℂ) (v : Point d) :
    Periodic (fun z => synth (grad a) z v) := by
  intro z m
  dsimp only
  rw [synth_period_shift (grad a) z m]

theorem regular_synth {a : Mode d → ℂ} (ha : Wiener ρ a) (hσ : 0 < σ) :
    Regular (ρ - σ) (synth a) :=
  ⟨periodic_synth a, fun _ hz => (ha.derivative hσ hz).differentiableAt.differentiableWithinAt⟩

/-- The directional derivative series is again holomorphic and periodic. -/
theorem regular_gradient {a : Mode d → ℂ} (ha : Wiener ρ a) (hσ : 0 < σ) (v : Point d) :
    Regular (ρ - σ - σ) (fun z => synth (grad a) z v) := by
  have hg := (ha.grad_estimate hσ).1
  refine ⟨periodic_gradient a v, ?_⟩
  have hd : DifferentiableOn ℂ (synth (grad a)) (strip d (ρ - σ - σ)) :=
    fun _ hz => (hg.derivative hσ hz).differentiableAt.differentiableWithinAt
  exact hd.clm_apply (differentiableOn_const v)

end KAMGeneral.Band

end

/- KAMInfinite.Hilbert -/
section

noncomputable section
namespace KAMInfinite
open KAMGeneral.Band KAMGeneral.Divisor
open Filter Topology

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

abbrev H (ι : Type) := lp (fun _ : ι => ℂ) 2
abbrev Data (d : ℕ) (ι : Type) := Mode d → H ι

def atSite (i : ι) : H ι →L[ℂ] ℂ := lp.evalCLM ℂ _ _ i

theorem small_coord (x : H ι) (i : ι) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x i

theorem mem_bound {f : ι → ℂ} {x : H ι} {C : ℝ} (hp : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C * ‖x i‖) : Memℓp f 2 := by
  apply (lp.memℓp (C • x)).mono'
  intro i
  change ‖f i‖ ≤ ‖C • x i‖
  rw [norm_smul,Real.norm_of_nonneg hp]
  exact h i

theorem norm_bound {x y : H ι} {C : ℝ} (hp : 0 ≤ C)
    (h : ∀ i, ‖y i‖ ≤ C * ‖x i‖) : ‖y‖ ≤ C * ‖x‖ := by
  have ht : ‖y‖ ≤ ‖C • x‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖y i‖ ≤ ‖C • x i‖
    rw [norm_smul,Real.norm_of_nonneg hp]
    exact h i
  rwa [norm_smul,Real.norm_of_nonneg hp] at ht

def den (ω : Frequency d) (k : Mode d) (p : ℤ) := mode k ω + p
def Compatible (p : ι → ℤ) (F : Data d ι) : Prop := ∀ i, p i = 0 → F 0 i = 0

def lower (γ τ : ℝ) (k : Mode d) := if k = 0 then 1 else diophLower γ τ k

theorem FullGap.base (h : FullGap γ τ ω) : Diophantine γ τ ω := by
  intro k hk
  simpa using h k hk 0

theorem FullGap.sep (h : FullGap γ τ ω) (hg : 0 < γ) (k : Mode d) (p : ℤ) :
    0 < lower γ τ k ∧ (k ≠ 0 ∨ p ≠ 0 → lower γ τ k ≤ |den ω k p|) := by
  by_cases hk : k = 0
  · subst k
    simp only [lower,if_true,den,mode,Pi.zero_apply,Int.cast_zero,zero_mul,
      Finset.sum_const_zero,zero_add,ne_eq,not_true_eq_false,false_or]
    exact ⟨zero_lt_one,fun hp => by exact_mod_cast Int.one_le_abs hp⟩
  rw [lower,if_neg hk]
  have hn := pos_of_mul_pos_right (hg.trans_le (h k hk p)) (abs_nonneg _)
  exact ⟨div_pos hg hn,fun _ => (div_le_iff₀ hn).mpr (h k hk p)⟩

end KAMInfinite

end
end

/- KAMInfinite.Kernel -/
section

noncomputable section
namespace KAMInfinite
open KAMGeneral.Band KAMGeneral.Divisor
open Filter Topology

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

abbrev V := H ℕ
abbrev HS := H (ℕ × ℕ)
def Sym (A : HS) : Prop := ∀ i j, A (i,j) = A (j,i)

private theorem pos2 : 0 < (2 : ENNReal).toReal := by norm_num

def row (A : HS) (i : ℕ) : V :=
  ⟨fun j => A (i,j),memℓp_gen (((lp.memℓp A).summable pos2).prod_factor i)⟩

def rowSize (A : HS) : V :=
  ⟨fun i => (‖row A i‖ : ℂ), by
    apply memℓp_gen
    apply ((lp.memℓp A).summable pos2).prod.congr
    intro i
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),lp.norm_rpow_eq_tsum pos2]
    rfl⟩

theorem rowSize_eq (A : HS) : ‖rowSize A‖ = ‖A‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) pos2.ne').mp
  rw [lp.norm_rpow_eq_tsum pos2,lp.norm_rpow_eq_tsum pos2,
    ((lp.memℓp A).summable pos2).tsum_prod]
  apply tsum_congr
  intro i
  change ‖(‖row A i‖ : ℂ)‖ ^ _ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),lp.norm_rpow_eq_tsum pos2]
  rfl

def dot (x y : V) : ℂ := ∑' j, x j * y j

theorem dot_sum (x y : V) : Summable (fun j => x j * y j) :=
  ((lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) x y).1).of_norm_bounded
    (fun i => (norm_mul _ _).le)

theorem dot_bound (x y : V) : ‖dot x y‖ ≤ ‖x‖ * ‖y‖ := by
  have h := lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) x y
  exact (norm_tsum_le_tsum_norm (dot_sum x y).norm) |>.trans
    (by simp only [norm_mul]; exact h.2)

theorem row_bound (A : HS) (x : V) (i : ℕ) :
    ‖dot (row A i) x‖ ≤ ‖x‖ * ‖rowSize A i‖ := by
  change _ ≤ _ * ‖(‖row A i‖ : ℂ)‖
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  exact dot_bound _ _

def act (A : HS) (x : V) : V :=
  ⟨fun i => dot (row A i) x, mem_bound (norm_nonneg x) (row_bound A x)⟩

theorem act_bound (A : HS) (x : V) : ‖act A x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [mul_comm,← rowSize_eq A]
  exact norm_bound (x := rowSize A) (norm_nonneg x) (row_bound A x)

theorem act_apply (A : HS) (x : V) (i : ℕ) : act A x i = ∑' j, A (i,j) * x j := rfl

theorem row_sum (A : HS) (x : V) (i : ℕ) : Summable (fun j => A (i,j) * x j) :=
  dot_sum (row A i) x

def mv : HS →L[ℂ] V →L[ℂ] V :=
  (LinearMap.mk₂ ℂ act
    (by
      intro A B x
      apply lp.ext
      funext i
      simp only [act_apply,lp.coeFn_add,Pi.add_apply,add_mul]
      exact (row_sum A x i).tsum_add (row_sum B x i))
    (by
      intro c A x
      apply lp.ext
      funext i
      simp only [act_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left])
    (by
      intro A x y
      apply lp.ext
      funext i
      simp only [act_apply,lp.coeFn_add,Pi.add_apply,mul_add]
      exact (row_sum A x i).tsum_add (row_sum A y i))
    (by
      intro c A x
      apply lp.ext
      funext i
      simp only [act_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← tsum_mul_left]
      exact tsum_congr (fun j => mul_left_comm _ _ _))).mkContinuous₂ 1
        (fun A x => by rw [one_mul]; exact act_bound A x)

theorem mv_apply (A : HS) (x : V) (i : ℕ) : mv A x i = ∑' j, A (i,j) * x j := rfl
theorem mv_bound (A : HS) (x : V) : ‖mv A x‖ ≤ ‖A‖ * ‖x‖ := act_bound A x

def shear (A : HS) (b : V) (w : V × V) : V × V := (w.1, w.2 + mv A w.1 + b)

end KAMInfinite

end
end

/- KAMInfinite.Symplectic -/
section

/-! Canonical shears on complex ℓ² × ℓ². The pairing is bilinear.
We prove symmetry by expanding one ℓ² vector in point masses and
applying a continuous functional, with no formal exchange of sums. -/

noncomputable section
namespace KAMInfinite

def dotL : V →L[ℂ] V →L[ℂ] ℂ :=
  (LinearMap.mk₂ ℂ dot
    (by
      intro x y z
      simp only [dot,lp.coeFn_add,Pi.add_apply,add_mul]
      exact (dot_sum x z).tsum_add (dot_sum y z))
    (by
      intro c x z
      simp only [dot,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left])
    (by
      intro x y z
      simp only [dot,lp.coeFn_add,Pi.add_apply,mul_add]
      exact (dot_sum x y).tsum_add (dot_sum x z))
    (by
      intro c x y
      simp only [dot,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← tsum_mul_left]
      exact tsum_congr (fun j => mul_left_comm _ _ _))).mkContinuous₂ 1
        (fun x y => by rw [one_mul]; exact dot_bound x y)

theorem dot_comm (x y : V) : dot x y = dot y x :=
  tsum_congr fun _ => mul_comm _ _

theorem dot_add_left (x y z : V) : dot (x+y) z = dot x z + dot y z :=
  map_add (dotL.flip z) x y

theorem dot_add_right (x y z : V) : dot x (y+z) = dot x y + dot x z :=
  map_add (dotL x) y z

theorem dot_single (x : V) (i : ℕ) (a : ℂ) : dot x (lp.single 2 i a) = x i * a := by
  unfold dot
  rw [tsum_eq_single i,lp.single_apply_self]
  intro j hj
  rw [lp.single_apply_ne _ _ _ hj,mul_zero]

theorem mv_single (A : HS) (i : ℕ) (a : ℂ) (j : ℕ) :
    mv A (lp.single 2 i a) j = A (j,i) * a :=
  dot_single (row A j) i a

theorem dot_mv {A : HS} (ha : Sym A) (x y : V) :
    dot (mv A x) y = dot x (mv A y) := by
  let F := (dotL.flip y).comp (mv A)
  have hx := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x).map F F.continuous
  refine HasSum.tsum_eq (f := fun i => x i * mv A y i) ?_ |>.symm
  apply hx.congr_fun
  intro i
  change x i * mv A y i = dot (mv A (lp.single 2 i (x i))) y
  rw [mv_apply,← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [mv_single,ha j i]
  ring

def form (u v : V × V) : ℂ := dot u.1 v.2 - dot u.2 v.1

theorem form_alternating (u : V × V) : form u u = 0 := by
  rw [form,dot_comm u.1,sub_self]

theorem form_nondegenerate {u : V × V} (hu : ∀ v, form u v = 0) : u = 0 := by
  apply Prod.ext
  · apply lp.ext
    funext i
    have h := hu (0,lp.single 2 i (1 : ℂ))
    simpa [form,dot_single,show dot u.2 0 = 0 from map_zero (dotL u.2)] using h
  · apply lp.ext
    funext i
    have h := hu (lp.single 2 i (1 : ℂ),0)
    simpa [form,dot_single,show dot u.1 0 = 0 from map_zero (dotL u.1)] using h

def linearShear (A : HS) : V × V →L[ℂ] V × V :=
  let f := ContinuousLinearMap.fst ℂ V V
  let g := ContinuousLinearMap.snd ℂ V V
  f.prod (g + (mv A).comp f)

theorem shear_deriv (A : HS) (b : V) (w : V × V) :
    HasFDerivAt (shear A b) (linearShear A) w := by
  have he : shear A b = fun z => linearShear A z + (0,b) := by
    funext z
    change (z.1,z.2 + mv A z.1 + b) = (z.1 + 0,z.2 + mv A z.1 + b)
    rw [add_zero]
  rw [he]
  exact (linearShear A).hasFDerivAt.add_const _

theorem shear_symplectic {A : HS} (ha : Sym A) (b : V) (w u v : V × V) :
    form (fderiv ℂ (shear A b) w u) (fderiv ℂ (shear A b) w v) = form u v := by
  rw [(shear_deriv A b w).fderiv]
  change dot u.1 (v.2 + mv A v.1) - dot (u.2 + mv A u.1) v.1 = dot u.1 v.2 - dot u.2 v.1
  rw [dot_add_right,dot_add_left,dot_mv ha]
  ring

def potential (A : HS) (b x : V) : ℂ := (1/2 : ℂ) * dot x (mv A x) + dot b x

theorem potential_deriv {A : HS} (ha : Sym A) (b x : V) :
    HasFDerivAt (potential A b) (dotL (mv A x + b)) x := by
  have he := ((dotL.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℂ) x)
    (mv A).hasFDerivAt).const_mul (1/2 : ℂ)).add (dotL b).hasFDerivAt
  convert! he using 1
  apply ContinuousLinearMap.ext
  intro u
  change dot (mv A x + b) u = 1/2 * (dot x (mv A u) + dot u (mv A x)) + dot b u
  rw [dot_add_left,← dot_mv ha,dot_comm u]
  ring

/-- The primitive p dq on the complex phase space. -/
def liouville (w u : V × V) : ℂ := dot w.2 u.1

theorem shear_exact {A : HS} (ha : Sym A) (b : V) (w u : V × V) :
    liouville (shear A b w) (fderiv ℂ (shear A b) w u) - liouville w u =
      fderiv ℂ (potential A b) w.1 u.1 := by
  rw [(shear_deriv A b w).fderiv,(potential_deriv ha b w.1).fderiv]
  change dot (w.2 + mv A w.1 + b) u.1 - dot w.2 u.1 = dot (mv A w.1 + b) u.1
  simp only [dot_add_left]
  ring

theorem shear_inverse (A : HS) (b : V) :
    Function.LeftInverse (shear (-A) (-b)) (shear A b) ∧
    Function.RightInverse (shear (-A) (-b)) (shear A b) := by
  constructor <;> intro w <;> simp only [shear,map_neg,neg_apply] <;>
    apply Prod.ext <;> simp only <;> abel

/-- With i_X ω = dH, the positive shear is generated by minus the potential. -/
def generator (A : HS) (b : V) (w : V × V) : ℂ := -potential A b w.1

def velocity (A : HS) (b : V) (w : V × V) : V × V := (0,mv A w.1 + b)

theorem shear_hamiltonian {A : HS} (ha : Sym A) (b : V) (w u : V × V) :
    form (velocity A b w) u = fderiv ℂ (generator A b) w u := by
  have hd := ((potential_deriv ha b w.1).comp w
    (ContinuousLinearMap.fst ℂ V V).hasFDerivAt).neg
  have h' : HasFDerivAt (generator A b)
      (-((dotL (mv A w.1 + b)).comp (ContinuousLinearMap.fst ℂ V V))) w := hd
  rw [h'.fderiv]
  change dot 0 u.2 - dot (mv A w.1 + b) u.1 = -dot (mv A w.1 + b) u.1
  rw [show dot 0 u.2 = 0 from map_zero (dotL.flip u.2), zero_sub]

/-- The autonomous flow exists for all real times. -/
def shearFlow (A : HS) (b : V) (w : V × V) (t : ℝ) : V × V :=
  w + t • velocity A b w

theorem shear_flow (A : HS) (b : V) (w : V × V) :
    shearFlow A b w 0 = w ∧ shearFlow A b w 1 = shear A b w ∧
    ∀ t, HasDerivAt (shearFlow A b w) (velocity A b (shearFlow A b w t)) t := by
  refine ⟨by simp [shearFlow],?_,?_⟩
  · apply Prod.ext <;> simp [shearFlow,velocity,shear,add_assoc]
  intro t
  have he : velocity A b (shearFlow A b w t) = velocity A b w := by
    simp [velocity,shearFlow]
  rw [he]
  have h := ((hasDerivAt_id' t).smul_const (velocity A b w)).const_add w
  rw [one_smul] at h
  exact h

end KAMInfinite

end
end

/- KAMDrift.Product -/
section

/-! The Hilbert–Schmidt algebra as a non-unital algebra of operators on ℓ².
One can also multiply on the left by an arbitrary bounded operator.
The product identity uses dense finite columns, so that no interchange of
conditionally convergent infinite matrix sums is needed. -/

noncomputable section
namespace KAMDrift
open KAMInfinite

private theorem p₂_Product : 0 < (2 : ENNReal).toReal := by norm_num

def transHS (A : HS) : HS :=
  ⟨fun p => A (p.2,p.1), memℓp_gen
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr ((lp.memℓp A).summable p₂_Product))⟩

theorem transHS_apply (A : HS) (i j : ℕ) : transHS A (i,j) = A (j,i) := rfl

theorem transHS_involutive (A : HS) : transHS (transHS A) = A := rfl

theorem transHS_norm (A : HS) : ‖transHS A‖ = ‖A‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) p₂_Product.ne').mp
  rw [lp.norm_rpow_eq_tsum p₂_Product,lp.norm_rpow_eq_tsum p₂_Product]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun p => ‖A p‖ ^ (2 : ENNReal).toReal)

theorem mv_norm_le (A : HS) : ‖mv A‖ ≤ ‖A‖ :=
  (mv A).opNorm_le_bound (norm_nonneg A) (mv_bound A)

theorem mv_injective : Function.Injective mv := by
  intro A B h
  apply lp.ext
  funext ⟨i,j⟩
  have e := congrArg (fun L : V →L[ℂ] V => L (lp.single 2 j 1) i) h
  simpa only [mv_single,mul_one] using e

private theorem rowSize_norm (A : HS) (i : ℕ) : ‖rowSize A i‖ = ‖row A i‖ := by
  change ‖(‖row A i‖ : ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

private def rowsPush (T : V →L[ℂ] V) (B : HS) : HS :=
  ⟨fun p => T (row B p.1) p.2, by
    apply memℓp_gen
    apply (summable_prod_of_nonneg (fun _ => by positivity)).2
    refine ⟨fun i => (lp.memℓp (T (row B i))).summable p₂_Product, ?_⟩
    have hm : Memℓp (fun i => (‖T (row B i)‖ : ℂ)) 2 := by
      refine mem_bound (x := rowSize B) (norm_nonneg T) (fun i => ?_)
      rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),rowSize_norm]
      exact T.le_opNorm _
    apply (hm.summable p₂_Product).congr
    intro i
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),lp.norm_rpow_eq_tsum p₂_Product]⟩

private theorem rowsPush_bound (T : V →L[ℂ] V) (B : HS) :
    ‖rowsPush T B‖ ≤ ‖T‖ * ‖B‖ := by
  rw [← rowSize_eq (rowsPush T B),← rowSize_eq B]
  apply norm_bound (x := rowSize B) (norm_nonneg T)
  intro i
  rw [rowSize_norm,rowSize_norm]
  exact T.le_opNorm (row B i)

private def leftRaw (T : V →L[ℂ] V) (B : HS) : HS :=
  transHS (rowsPush T (transHS B))

private theorem leftRaw_bound (T : V →L[ℂ] V) (B : HS) :
    ‖leftRaw T B‖ ≤ ‖T‖ * ‖B‖ := by
  rw [leftRaw,transHS_norm]
  exact (rowsPush_bound T _).trans_eq (by rw [transHS_norm])

private theorem mv_leftRaw (T : V →L[ℂ] V) (B : HS) :
    mv (leftRaw T B) = T.comp (mv B) := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro j
  apply ContinuousLinearMap.ext
  intro c
  change mv (leftRaw T B) (lp.single 2 j c) = T (mv B (lp.single 2 j c))
  have hb : mv B (lp.single 2 j c) = c • row (transHS B) j := by
    apply lp.ext
    funext i
    rw [mv_single]
    exact mul_comm _ _
  rw [hb,map_smul]
  apply lp.ext
  funext i
  rw [mv_single]
  exact mul_comm _ _

/-- A bounded operator on the left of a Hilbert–Schmidt matrix. -/
def leftHS : (V →L[ℂ] V) →L[ℂ] HS →L[ℂ] HS :=
  (LinearMap.mk₂ ℂ leftRaw
    (by
      intro P Q B
      apply mv_injective
      ext x : 1
      simp only [map_add,mv_leftRaw,ContinuousLinearMap.comp_apply,add_apply])
    (by
      intro c P B
      apply mv_injective
      ext x : 1
      simp only [map_smul,mv_leftRaw,ContinuousLinearMap.comp_apply,smul_apply])
    (by
      intro P A B
      apply mv_injective
      ext x : 1
      simp only [map_add,mv_leftRaw,ContinuousLinearMap.comp_apply,add_apply])
    (by
      intro c P B
      apply mv_injective
      ext x : 1
      simp only [map_smul,mv_leftRaw,ContinuousLinearMap.comp_apply,smul_apply])).mkContinuous₂
    1 (fun P B => by rw [one_mul]; exact leftRaw_bound P B)

theorem leftHS_bound (T : V →L[ℂ] V) (B : HS) :
    ‖leftHS T B‖ ≤ ‖T‖ * ‖B‖ := leftRaw_bound T B

theorem leftHS_apply (T : V →L[ℂ] V) (B : HS) (x : V) :
    mv (leftHS T B) x = T (mv B x) := DFunLike.congr_fun (mv_leftRaw T B) x

/-- Matrix multiplication, continuous and complex bilinear in the full HS norm. -/
def mm : HS →L[ℂ] HS →L[ℂ] HS := leftHS.comp mv

theorem mm_bound (A B : HS) : ‖mm A B‖ ≤ ‖A‖ * ‖B‖ :=
  (leftHS_bound (mv A) B).trans (mul_le_mul_of_nonneg_right (mv_norm_le A) (norm_nonneg B))

theorem mm_apply (A B : HS) (x : V) : mv (mm A B) x = mv A (mv B x) :=
  leftHS_apply (mv A) B x

theorem mm_entry (A B : HS) (i j : ℕ) :
    mm A B (i,j) = ∑' k, A (i,k) * B (k,j) := rfl

theorem mm_summable (A B : HS) (i j : ℕ) :
    Summable (fun k => A (i,k) * B (k,j)) :=
  row_sum A (row (transHS B) j) i

theorem mm_assoc (A B C : HS) : mm (mm A B) C = mm A (mm B C) := by
  apply mv_injective
  ext x : 1
  rw [mm_apply,mm_apply,mm_apply,mm_apply]

theorem mm_transpose (A B : HS) : transHS (mm A B) = mm (transHS B) (transHS A) := by
  apply lp.ext
  funext ⟨i,j⟩
  rw [transHS_apply,mm_entry,mm_entry]
  exact tsum_congr (fun k => mul_comm _ _)

end KAMDrift

end
end

/- KAMDrift.Space -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}


abbrev W (d : ℕ) := lp (fun _ : Mode d => HS) 1

def raw (ρ : ℝ) (b : W d) : Data d (ℕ × ℕ) :=
  fun k => ((stripWeight ρ k : ℂ)⁻¹) • b k

theorem W.sum (b : W d) : Summable (fun k => ‖b k‖) := by
  simpa using (lp.memℓp b).summable (by norm_num)

theorem W.norm_eq (b : W d) : ‖b‖ = ∑' k, ‖b k‖ := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (1 : ENNReal).toReal) b

theorem raw_weight (ρ : ℝ) (b : W d) (k : Mode d) :
    stripWeight ρ k * ‖raw ρ b k‖ = ‖b k‖ := by
  have h : 0 < stripWeight ρ k := Real.exp_pos _
  rw [raw,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.le,
    ← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

theorem raw_wiener (ρ : ℝ) (b : W d) : Wiener ρ (raw ρ b) := by
  simp only [Wiener,raw_weight]
  exact W.sum b

theorem raw_size (ρ : ℝ) (b : W d) : size ρ (raw ρ b) = ‖b‖ := by
  simp only [size,raw_weight,W.norm_eq b]

end KAMDrift

end
end

/- KAMDrift.Input -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}


def encode {F : Data d (ℕ × ℕ)} (h : Wiener ρ F) : W d :=
  ⟨fun k => (stripWeight ρ k : ℂ) • F k, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one,Real.rpow_one,norm_smul,Complex.norm_real,
      stripWeight,Real.norm_of_nonneg (Real.exp_pos _).le] using
      (show Summable (fun k => Real.exp (ρ * length₁ k) * ‖F k‖) from h)⟩

theorem raw_encode {F : Data d (ℕ × ℕ)} (h : Wiener ρ F) : raw ρ (encode h) = F := by
  funext k
  have he : (stripWeight ρ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact inv_smul_smul₀ he _

theorem norm_encode {F : Data d (ℕ × ℕ)} (h : Wiener ρ F) : ‖encode h‖ = size ρ F := by
  rw [← raw_size ρ,raw_encode]

end KAMDrift

end
end

/- KAMDrift.Basic -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Divisor

variable {d : ℕ} {ι : Type}

/-- Nonconstant angular modes. The same bound holds at every site. -/
def Gap (γ τ : ℝ) (ω : Frequency d) (p : ι → ℝ) : Prop :=
  ∀ k : Mode d, k ≠ 0 → ∀ i, γ ≤ |mode k ω + p i| * length₁ k ^ τ

def Separated (γ : ℝ) (p : ι → ℝ) : Prop := ∀ i, p i ≠ 0 → γ ≤ |p i|

def diff (a : ι → ℝ) (ij : ι × ι) := a ij.1 - a ij.2

def Near (a : ℕ → ℝ) : Prop := ∀ i, |a i - ((i:ℝ)+1)^2| ≤ 1/4

end KAMDrift

end
end

/- KAMDrift.Multiplier -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

abbrev Pair := ℕ × ℕ
abbrev MatrixData (d : ℕ) := Data d Pair
variable {a : ℕ → ℝ} {κ : ℝ}

def energyGap (ω : Frequency d) (a : ℕ → ℝ) (k : Mode d) (p : Pair) :=
  mode k ω + diff a p

def Uniform (κ : ℝ) (ω : Frequency d) (a : ℕ → ℝ) : Prop :=
  ∀ k p, energyGap ω a k p ≠ 0 → κ ≤ |energyGap ω a k p|

def siteMap (m : Pair → ℂ) (hm : ∀ p, ‖m p‖ ≤ 1) (x : HS) : HS :=
  ⟨fun p => m p * x p, by
    apply (lp.memℓp x).mono'
    intro p
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm _)⟩

theorem siteMap_bound (m : Pair → ℂ) (hm : ∀ p, ‖m p‖ ≤ 1) (x : HS) :
    ‖siteMap m hm x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro p
  change ‖m p * x p‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm _)

variable (m : Mode d → Pair → ℂ) (hm : ∀ k p, ‖m k p‖ ≤ 1)

def transform (x : W d) : W d :=
  ⟨fun k => siteMap (m k) (hm k) (x k),by
    apply (lp.memℓp x).mono'
    exact fun k => siteMap_bound (m k) (hm k) (x k)⟩

theorem transform_bound (x : W d) : ‖transform m hm x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  exact fun k => siteMap_bound (m k) (hm k) (x k)

theorem transform_apply (x : W d) (k : Mode d) (p : Pair) :
    transform m hm x k p = m k p * x k p := rfl

def multiplier : W d →L[ℂ] W d :=
  LinearMap.mkContinuous
    { toFun := transform m hm
      map_add' := by
        intro x y
        apply lp.ext; funext k; apply lp.ext; funext p
        simp only [transform_apply,lp.coeFn_add,Pi.add_apply,mul_add]
      map_smul' := by
        intro c x
        apply lp.ext; funext k; apply lp.ext; funext p
        simp only [transform_apply,lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }
    1 (by intro x; rw [one_mul]; exact transform_bound _ _ x)

theorem raw_multiplier (ρ : ℝ) (x : W d) (k : Mode d) (p : Pair) :
    raw ρ (multiplier m hm x) k p = m k p * raw ρ x k p := by
  change raw ρ (transform m hm x) k p = _
  simp only [raw,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,transform_apply]
  ring

def mask (ω : Frequency d) (a : ℕ → ℝ) (k : Mode d) (p : Pair) : ℂ :=
  if energyGap ω a k p = 0 then 1 else 0

theorem mask_bound (ω : Frequency d) (a : ℕ → ℝ) (k : Mode d) (p : Pair) :
    ‖mask ω a k p‖ ≤ 1 := by unfold mask; split <;> simp

def quotient (κ : ℝ) (ω : Frequency d) (a : ℕ → ℝ) (k : Mode d) (p : Pair) :=
  solve (energyGap ω a k p) κ

theorem quotient_bound (H : Uniform κ ω a) (hk : 0 < κ) (k : Mode d) (p : Pair) :
    ‖quotient κ ω a k p‖ ≤ 1 := by
  by_cases ht : energyGap ω a k p = 0
  · simp [quotient,ht,solve,symbol]
  have he := norm_solve hk (H k p ht) (κ : ℂ)
  simpa [quotient,Complex.norm_real,Real.norm_of_nonneg hk.le,hk.ne'] using he


theorem integer_uniform (v : Fin d → ℤ) (a : ℕ → ℤ) :
    Uniform 1 (fun i => v i) (fun i => a i) := by
  intro k p
  have he : energyGap (fun i => (v i : ℝ)) (fun i => (a i : ℝ)) k p =
      (↑(∑ i, k i * v i + 0) : ℝ) + ((a p.1 - a p.2 : ℤ) : ℝ) := by
    simp [energyGap,mode,diff]
  let m : ℤ := (∑ i, k i * v i + 0) + (a p.1 - a p.2)
  rw [he,← Int.cast_add]
  change (m:ℝ) ≠ 0 → (1 : ℝ) ≤ |(m:ℝ)|
  intro h
  have hm : m ≠ 0 := by exact_mod_cast h
  exact_mod_cast Int.one_le_abs hm

theorem symbol_quotient (H : Uniform κ ω a) (hk : 0 < κ) (k : Mode d) (p : Pair) :
    symbol (energyGap ω a k p) * quotient κ ω a k p =
      (κ:ℂ) * (1 - mask ω a k p) := by
  unfold mask quotient
  split
  · rename_i he; simp [he,solve,symbol]
  · rename_i he; simpa using symbol_solve hk (H k p he) (κ : ℂ)


end KAMDrift

end
end

/- KAMDrift.Convolution -/
section

/-! Weighted Wiener convolution of noncommuting Hilbert–Schmidt kernels.
The double series converges absolutely in the coefficient space itself.
Every evaluation inside the strip carries it to operator multiplication. -/

noncomputable section
namespace KAMDrift
open KAMInfinite KAMGeneral.Band KAMGeneral.Divisor

variable {d : ℕ} {ρ : ℝ} {z : Point d}

theorem stripWeight_add (hr : 0 ≤ ρ) (k l : Mode d) :
    stripWeight ρ (k+l) ≤ stripWeight ρ k * stripWeight ρ l := by
  rw [stripWeight,stripWeight,stripWeight,← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hr
  simp only [length₁, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le _ _)

private def atom_Convolution (ρ : ℝ) (a b : W d) (p : Mode d × Mode d) : W d :=
  lp.single 1 (p.1+p.2) ((stripWeight ρ (p.1+p.2) : ℂ) •
    mm (raw ρ a p.1) (raw ρ b p.2))

private theorem atom_bound (hr : 0 ≤ ρ) (a b : W d) (p : Mode d × Mode d) :
    ‖atom_Convolution ρ a b p‖ ≤ ‖a p.1‖ * ‖b p.2‖ := by
  have he : 0 ≤ stripWeight ρ (p.1+p.2) := (Real.exp_pos _).le
  rw [atom_Convolution,lp.norm_single zero_lt_one,norm_smul,Complex.norm_real,Real.norm_of_nonneg he]
  refine (mul_le_mul_of_nonneg_left (mm_bound _ _) he).trans ?_
  refine (mul_le_mul_of_nonneg_right (stripWeight_add hr _ _) (mul_nonneg
    (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  rw [mul_mul_mul_comm,raw_weight,raw_weight]

private theorem majorant (a b : W d) :
    Summable (fun p : Mode d × Mode d => ‖a p.1‖ * ‖b p.2‖) :=
  (W.sum a).mul_of_nonneg (W.sum b) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem atom_sum (hr : 0 ≤ ρ) (a b : W d) : Summable (atom_Convolution ρ a b) :=
  (majorant a b).of_norm_bounded (atom_bound hr a b)

private def convolution (ρ : ℝ) (a b : W d) := ∑' p, atom_Convolution ρ a b p

private theorem convolution_bound (hr : 0 ≤ ρ) (a b : W d) :
    ‖convolution ρ a b‖ ≤ ‖a‖ * ‖b‖ := by
  apply (tsum_of_norm_bounded (majorant a b).hasSum (atom_bound hr a b)).trans_eq
  rw [(majorant a b).tsum_prod,W.norm_eq a,W.norm_eq b]
  simp only [tsum_mul_left,tsum_mul_right]

/-- Convolution in the space with exponentially rescaled coefficients. -/
def conv (hr : 0 ≤ ρ) : W d →L[ℂ] W d →L[ℂ] W d :=
  (LinearMap.mk₂ ℂ (convolution ρ)
    (by
      intro a a' b
      unfold convolution
      rw [← (atom_sum hr a b).tsum_add (atom_sum hr a' b)]
      apply tsum_congr
      intro p
      simp only [atom_Convolution,raw,lp.coeFn_add,Pi.add_apply,smul_add,map_add,add_apply,lp.single_add])
    (by
      intro c a b
      unfold convolution
      rw [← (atom_sum hr a b).tsum_const_smul]
      apply tsum_congr
      intro p
      simp only [atom_Convolution,raw,lp.coeFn_smul,Pi.smul_apply,smul_comm _ c,map_smul,smul_apply,
        lp.single_smul])
    (by
      intro a b b'
      unfold convolution
      rw [← (atom_sum hr a b).tsum_add (atom_sum hr a b')]
      apply tsum_congr
      intro p
      simp only [atom_Convolution,raw,lp.coeFn_add,Pi.add_apply,smul_add,map_add,lp.single_add])
    (by
      intro c a b
      unfold convolution
      rw [← (atom_sum hr a b).tsum_const_smul]
      apply tsum_congr
      intro p
      simp only [atom_Convolution,raw,lp.coeFn_smul,Pi.smul_apply,smul_comm _ c,map_smul,
        lp.single_smul])).mkContinuous₂
      1 (fun a b => by rw [one_mul]; exact convolution_bound hr a b)

theorem conv_bound (hr : 0 ≤ ρ) (a b : W d) : ‖conv hr a b‖ ≤ ‖a‖ * ‖b‖ :=
  convolution_bound hr a b

/-- Evaluation on the strip is a bounded linear map on weighted sequences. -/
def evalW (hz : z ∈ strip d ρ) : W d →L[ℂ] HS :=
  LinearMap.mkContinuous
    { toFun := fun a => synth (raw ρ a) z
      map_add' := by
        intro a b
        simp only [synth]
        rw [← ((raw_wiener ρ a).summable hz).tsum_add ((raw_wiener ρ b).summable hz)]
        apply tsum_congr
        intro k
        simp only [raw,lp.coeFn_add,Pi.add_apply,smul_add]
      map_smul' := by
        intro c a
        simp only [synth,RingHom.id_apply]
        rw [← ((raw_wiener ρ a).summable hz).tsum_const_smul]
        apply tsum_congr
        intro k
        simp only [raw,lp.coeFn_smul,Pi.smul_apply,smul_comm _ c] }
    1 (fun a => by
      rw [one_mul,← raw_size ρ a]
      exact (raw_wiener ρ a).norm_synth hz)

theorem evalW_apply (hz : z ∈ strip d ρ) (a : W d) :
    evalW hz a = synth (raw ρ a) z := rfl

theorem evalW_single (hz : z ∈ strip d ρ) (k : Mode d) (A : HS) :
    evalW hz (lp.single 1 k ((stripWeight ρ k : ℂ) • A)) = plane k z • A := by
  rw [evalW_apply,synth,tsum_eq_single k]
  · have hn : (stripWeight ρ k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [raw,lp.single_apply_self,inv_smul_smul₀ hn]
  · intro j hj
    rw [raw,lp.single_apply_ne _ _ _ hj,smul_zero,smul_zero]

theorem plane_add (k l : Mode d) (z : Point d) :
    plane (k+l) z = plane k z * plane l z := by
  simp only [plane,phase_apply,Pi.add_apply,Int.cast_add,add_mul,
    Finset.sum_add_distrib,mul_add,Complex.exp_add]

private theorem eval_atom (hz : z ∈ strip d ρ) (a b : W d) (k l : Mode d) :
    evalW hz (atom_Convolution ρ a b (k,l)) =
      mm (plane k z • raw ρ a k) (plane l z • raw ρ b l) := by
  simp only [atom_Convolution,evalW_single,plane_add,mul_smul,map_smul,smul_apply]
  exact smul_comm _ _ _

theorem conv_synth (hr : 0 ≤ ρ) (a b : W d) (hz : z ∈ strip d ρ) :
    synth (raw ρ (conv hr a b)) z =
      mm (synth (raw ρ a) z) (synth (raw ρ b) z) := by
  change evalW hz (∑' p, atom_Convolution ρ a b p) = _
  rw [(evalW hz).map_tsum (atom_sum hr a b),
    ((atom_sum hr a b).mapL (evalW hz)).tsum_prod]
  have h := ((raw_wiener ρ a).summable hz).hasSum.mapL (mm.flip (synth (raw ρ b) z))
  refine Eq.trans ?_ h.tsum_eq
  apply tsum_congr
  intro k
  simp only [eval_atom]
  exact (((raw_wiener ρ b).summable hz).hasSum.mapL
    (mm (plane k z • raw ρ a k))).tsum_eq

/-- Any support stable under addition of frequencies along a matrix path is
preserved. The proof is entrywise after evaluating the absolutely summable
double series in the weighted sequence space. -/
theorem conv_support (hr : 0 ≤ ρ) (P : Mode d → ℕ × ℕ → Prop)
    (path : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    {a b : W d} (ha : ∀ k p, a k p ≠ 0 → P k p) (hb : ∀ k p, b k p ≠ 0 → P k p)
    (m : Mode d) (p : ℕ × ℕ) (hne : conv hr a b m p ≠ 0) : P m p := by
  by_contra h
  apply hne
  let E : W d →L[ℂ] ℂ := (atSite p).comp (lp.evalCLM ℂ _ _ m)
  have H := (atom_sum hr a b).hasSum.mapL E
  refine H.unique ?_
  refine hasSum_zero.congr_fun ?_
  rintro ⟨k,l⟩
  change atom_Convolution ρ a b (k,l) m p = 0
  by_cases hm : m = k+l
  · subst m
    rw [atom_Convolution,lp.single_apply_self]
    have hz : mm (raw ρ a k) (raw ρ b l) p = 0 := by
      rw [show p = (p.1,p.2) from rfl,mm_entry]
      refine Eq.trans ?_ (tsum_zero : (∑' _ : ℕ, (0 : ℂ)) = 0)
      apply tsum_congr
      intro j
      by_cases ha' : a k (p.1,j) = 0
      · simp [raw,ha']
      · have hb' : b l (j,p.2) = 0 :=
          Classical.byContradiction fun hj => h (path k l _ j _ (ha k _ ha') (hb l _ hj))
        simp [raw,hb']
    simp only [lp.coeFn_smul,Pi.smul_apply,hz,smul_zero]
  · rw [atom_Convolution,lp.single_apply_ne _ _ _ hm]
    rfl

end KAMDrift

end
end

/- KAMDrift.Newton -/
section

noncomputable section
namespace KAMDrift
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Quantitative Neumann lemma, including both inverse identities. -/
theorem small_inverse (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1/2) :
    ∃ Q : E →L[ℂ] E, ‖Q‖ ≤ 2 ∧ ∀ x, Q (x - A x) = x ∧ Q x - A (Q x) = x := by
  let e := Units.oneSub A (show ‖A‖ < 1 by linarith)
  let Q : E →L[ℂ] E := ↑e⁻¹
  have h (x : E) : Q (x - A x) = x ∧ Q x - A (Q x) = x := by
    constructor
    · change (↑e⁻¹ * (↑e : E →L[ℂ] E)) x = x
      rw [Units.inv_mul]; rfl
    · change ((↑e : E →L[ℂ] E) * ↑e⁻¹) x = x
      rw [Units.mul_inv]; rfl
  refine ⟨Q,Q.opNorm_le_bound (by norm_num) ?_,h⟩
  intro x
  have ha := (A.le_opNorm (Q x)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have he := norm_sub_norm_le (Q x) (A (Q x))
  rw [(h x).2] at he
  linarith

structure Scheme (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  mul : E →L[ℂ] E →L[ℂ] E
  T : E →L[ℂ] E
  P : E →L[ℂ] E
  hm : ∀ x y, ‖mul x y‖ ≤ ‖x‖ * ‖y‖
  ht : ∀ x, ‖T x‖ ≤ ‖x‖
  hp : ∀ x, ‖P x‖ ≤ ‖x‖

namespace Scheme
variable (S : Scheme E) (f : E)

def error (b : E) := f + S.mul f (S.T b) - S.mul (S.T b) (S.P b) - b

def linear (b : E) : E →L[ℂ] E :=
  ((S.mul f).comp S.T - (S.mul.flip (S.P b)).comp S.T) - (S.mul (S.T b)).comp S.P

omit [CompleteSpace E] in
theorem error_add (b x : E) :
    S.error f (b+x) = S.error f b - (x - S.linear f b x) - S.mul (S.T x) (S.P x) := by
  simp only [error,linear,map_add,add_apply,ContinuousLinearMap.comp_apply,
    sub_apply,ContinuousLinearMap.flip_apply]
  abel

omit [CompleteSpace E] in
theorem linear_bound (b : E) :
    ‖S.linear f b‖ ≤ ‖f‖ + 2*‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  simp only [linear,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (S.hm _ _) (S.hm _ _)) (S.hm _ _)).trans
  have h1 := mul_le_mul_of_nonneg_left (S.ht x) (norm_nonneg f)
  have h2 := mul_le_mul (S.ht x) (S.hp b) (norm_nonneg _) (norm_nonneg _)
  have h3 := mul_le_mul (S.ht b) (S.hp x) (norm_nonneg _) (norm_nonneg _)
  linarith

def Safe (b : E) := ‖b‖ + 4 * ‖S.error f b‖ ≤ 4 * ‖f‖


theorem update (hf : ‖f‖ ≤ 1/32) {b : E} (hb : S.Safe f b) :
    ∃ x, x - S.linear f b x = S.error f b ∧ ‖x‖ ≤ 2 * ‖S.error f b‖ ∧
    ‖S.error f (b+x)‖ ≤ 4 * ‖S.error f b‖^2 ∧
    ‖S.error f (b+x)‖ ≤ 1/2 * ‖S.error f b‖ ∧ S.Safe f (b+x) := by
  unfold Safe at hb
  have hn := norm_nonneg (S.error f b)
  have hL : ‖S.linear f b‖ ≤ 1/2 := (S.linear_bound f b).trans (by linarith)
  obtain ⟨Q,hQ,hI⟩ := small_inverse _ hL
  let x := Q (S.error f b)
  have he : x - S.linear f b x = S.error f b := (hI _).2
  have hx : ‖x‖ ≤ 2 * ‖S.error f b‖ :=
    (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ hn)
  have hquad : ‖S.error f (b+x)‖ ≤ 4 * ‖S.error f b‖^2 := by
    rw [error_add,he,sub_self,zero_sub,norm_neg]
    apply (S.hm _ _).trans
    apply (mul_le_mul ((S.ht x).trans hx) ((S.hp x).trans hx) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  have hhalf : ‖S.error f (b+x)‖ ≤ 1/2 * ‖S.error f b‖ := by
    have he' : ‖S.error f b‖ ≤ 1/8 := by linarith [norm_nonneg b]
    nlinarith
  exact ⟨x,he,hx,hquad,hhalf,by unfold Safe; linarith [norm_add_le b x]⟩

def iterate (hf : ‖f‖ ≤ 1/32) : ℕ → {b : E // S.Safe f b}
  | 0 => ⟨0,by simp [Safe,error]⟩
  | n+1 =>
    let b := iterate hf n
    let hx := S.update f hf b.property
    ⟨b.val + hx.choose,hx.choose_spec.2.2.2.2⟩

def run (hf : ‖f‖ ≤ 1/32) (n : ℕ) := (S.iterate f hf n).val

theorem step (hf : ‖f‖ ≤ 1/32) (n : ℕ) :
    let b := S.run f hf n
    let b' := S.run f hf (n+1)
    let x := b'-b
    x - S.linear f b x = S.error f b ∧ ‖x‖ ≤ 2 * ‖S.error f b‖ ∧
    ‖S.error f b'‖ ≤ 4 * ‖S.error f b‖^2 ∧
    ‖S.error f b'‖ ≤ 1/2 * ‖S.error f b‖ ∧ S.Safe f b' := by
  dsimp only [run]
  rw [iterate]
  dsimp only
  rw [add_sub_cancel_left]
  exact (S.update f hf (S.iterate f hf n).property).choose_spec


theorem residual (hf : ‖f‖ ≤ 1/32) (n : ℕ) :
    4 * ‖S.error f (S.run f hf n)‖ ≤ (4*‖f‖)^(2^n) := by
  induction n with
  | zero => simp [run,iterate,error]
  | succ n ih =>
    rw [pow_succ,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ih 2)
    linarith [(S.step f hf n).2.2.1]

theorem geometric (hf : ‖f‖ ≤ 1/32) (n : ℕ) :
    ‖S.error f (S.run f hf n)‖ ≤ ‖f‖ * (1/2 : ℝ)^n := by
  induction n with
  | zero => simp [run,iterate,error]
  | succ n ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ (1/2 : ℝ)]
    exact (S.step f hf n).2.2.2.1.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem convergence (hf : ‖f‖ ≤ 1/32) :
    ∃ b, Tendsto (S.run f hf) atTop (𝓝 b) ∧ ‖b‖ ≤ 4 * ‖f‖ ∧ S.error f b = 0 := by
  have hc : CauchySeq (S.run f hf) := by
    apply cauchySeq_of_le_geometric (1/2) (2*‖f‖) (by norm_num)
    intro n
    rw [dist_eq_norm,norm_sub_rev,mul_assoc]
    exact (S.step f hf n).2.1.trans (mul_le_mul_of_nonneg_left (S.geometric f hf n) (by norm_num))
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  have hs (n : ℕ) : ‖S.run f hf n‖ ≤ 4 * ‖f‖ := by
    have h : S.Safe f (S.run f hf n) := (S.iterate f hf n).property
    unfold Safe at h
    linarith [norm_nonneg (S.error f (S.run f hf n))]
  refine ⟨b,hb,le_of_tendsto hb.norm (Eventually.of_forall hs),?_⟩
  have he : Continuous (S.error f) := by
    unfold error
    exact ((continuous_const.add ((S.mul f).continuous.comp S.T.continuous)).sub
      ((S.mul.continuous.comp S.T.continuous).clm_apply S.P.continuous)).sub continuous_id
  apply tendsto_nhds_unique ((he.tendsto b).comp hb)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul ‖f‖
  rw [mul_zero] at hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun _ => norm_nonneg _) (S.geometric f hf)

end Scheme

end KAMDrift

end
end

/- KAMDrift.Normalize -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}


def method (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ) : Scheme (W d) where
  mul := conv hr
  T := multiplier (quotient κ ω a) (quotient_bound h hk)
  P := multiplier (mask ω a) (mask_bound ω a)
  hm := conv_bound hr
  ht := transform_bound _ (quotient_bound h hk)
  hp := transform_bound _ (mask_bound ω a)

def Resonant (ω : Frequency d) (a : ℕ → ℝ) (Z : MatrixData d) : Prop :=
  ∀ k p, energyGap ω a k p ≠ 0 → Z k p = 0

theorem projected (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ) (b : W d) :
    Resonant ω a (raw ρ ((method hr h hk).P b)) := by
  intro k p hn
  simp only [method,raw_multiplier,mask,if_neg hn,zero_mul]

theorem recover_energy (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ) (b : W d)
    (k : Mode d) (p : Pair) :
    symbol (energyGap ω a k p) * raw ρ ((method hr h hk).T b) k p =
      (κ : ℂ) * (raw ρ b k p - raw ρ ((method hr h hk).P b) k p) := by
  simp only [method,raw_multiplier,← mul_assoc,symbol_quotient h hk]
  ring

theorem resolved (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ) {f b : W d}
    (he : (method hr h hk).error f b = 0) (hz : z ∈ strip d ρ) :
    let X := evalW hz ((method hr h hk).T b)
    let Z := evalW hz ((method hr h hk).P b)
    evalW hz b = evalW hz f + mm (evalW hz f) X - mm X Z := by
  have hu : ∀ x y : W d, evalW hz ((method hr h hk).mul x y) =
      mm (evalW hz x) (evalW hz y) := fun x y => conv_synth hr x y hz
  have hu' := congrArg (evalW hz) (sub_eq_zero.mp he).symm
  simp only [map_sub,map_add,hu] at hu'
  exact hu'

theorem split_equation {X G Z : MatrixData d} (hX : Wiener ρ X)
    (hG : Wiener ρ G) (hZ : Wiener ρ Z)
    (he : ∀ k p, symbol (energyGap ω a k p) * X k p = (κ : ℂ) * (G k p - Z k p))
    (hd : 0 < δ) (hz : z ∈ strip d (ρ-δ)) (p : Pair) :
    (fderiv ℂ (synth X) z (lift ω)) p + symbol (diff a p) * synth X z p =
    (κ:ℂ) * (synth G z p - synth Z z p) := by
  have hm := mem_larger hz (sub_le_self _ hd.le)
  let E := atSite p
  let A := E.comp (ContinuousLinearMap.apply ℂ HS (lift ω))
  have h1 := ((hX.grad_estimate hd).1.summable hz).hasSum.mapL A
  have h2 := (hX.summable hm).hasSum.mapL E
  have h3 := (hG.summable hm).hasSum.mapL E
  have h4 := (hZ.summable hm).hasSum.mapL E
  rw [(hX.derivative hd hz).fderiv]
  apply (h1.add (h2.mul_left (symbol (diff a p)))).unique
  refine ((h3.sub h4).mul_left (κ:ℂ)).congr_fun ?_
  intro k
  change ((plane k z • grad X k) (lift ω)) p + symbol (diff a p) * (plane k z • X k) p =
    (κ:ℂ) * ((plane k z • G k) p - (plane k z • Z k) p)
  simp only [grad,ContinuousLinearMap.smulRight_apply,smul_apply,phase_lift,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have ha := he k p
  simp only [energyGap,symbol,Complex.ofReal_add] at ha ⊢
  linear_combination plane k z * ha

end KAMDrift

end
end

/- KAMDrift.Inverse -/
section

/-! Inverting every nonresonant mode at once. At zero angular frequency the
entire kernel of the normal symbol is retained as a normal-form block. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}

/-- The zero angular mode projected onto all resonant sites. -/
def block (p : ι → ℝ) (F : Data d ι) : H ι :=
  ⟨fun i => if p i = 0 then F 0 i else 0, by
    apply (lp.memℓp (F 0)).mono'
    intro i
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _⟩

theorem block_apply (p : ι → ℝ) (F : Data d ι) (i : ι) :
    block p F i = if p i = 0 then F 0 i else 0 := rfl

theorem block_le (p : ι → ℝ) (F : Data d ι) : ‖block p F‖ ≤ ‖F 0‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [block_apply]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem norm_block_le (p : ι → ℝ) (hf : Wiener ρ F) : ‖block p F‖ ≤ size ρ F := by
  apply (block_le p F).trans
  unfold Wiener at hf
  have hb := hf.le_tsum 0 (fun k _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  simpa only [size,show stripWeight ρ (0 : Mode d) = 1 by simp [stripWeight,length₁],
    one_mul] using hb

def scale (γ τ : ℝ) (k : Mode d) := if k = 0 then γ else diophLower γ τ k

theorem scale_nn (hg : 0 < γ) (τ : ℝ) (k : Mode d) : 0 ≤ scale γ τ k := by
  unfold scale
  split
  · exact hg.le
  · exact div_nonneg hg.le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)

theorem Gap.lower_real (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (k : Mode d) (i : ι) :
    0 < scale γ τ k ∧
      (k ≠ 0 ∨ p i ≠ 0 → scale γ τ k ≤ |mode k ω + p i|) := by
  by_cases hk : k = 0
  · subst k
    simp only [scale,if_true,mode,Pi.zero_apply,Int.cast_zero,zero_mul,
      Finset.sum_const_zero,zero_add,ne_eq,not_true_eq_false,false_or]
    exact ⟨hg,hp i⟩
  rw [scale,if_neg hk]
  have hn := pos_of_mul_pos_right (hg.trans_le (h k hk i)) (abs_nonneg _)
  exact ⟨div_pos hg hn,fun _ => (div_le_iff₀ hn).mpr (h k hk i)⟩

theorem Gap.real_estimate (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (k : Mode d) (i : ι) (x : ℂ) :
    ‖solve (mode k ω + p i) x‖ ≤ (scale γ τ k)⁻¹ * ‖x‖ := by
  obtain ⟨ha,hs⟩ := h.lower_real hp hg k i
  by_cases he : k ≠ 0 ∨ p i ≠ 0
  · rw [inv_mul_eq_div]
    exact norm_solve ha (hs he) x
  push Not at he
  rw [he.1,he.2]
  simp only [solve,mode,Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,zero_add,
    symbol,Complex.ofReal_zero,mul_zero,div_zero,norm_zero]
  exact mul_nonneg (inv_nonneg.mpr (scale_nn hg τ _)) (norm_nonneg _)

def realInverse (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ) (F : Data d ι) :
    Data d ι := fun k => ⟨fun i => solve (mode k ω + p i) (F k i),
      mem_bound (x := F k) (inv_nonneg.mpr (scale_nn hg τ k))
        (fun i => h.real_estimate hp hg k i (F k i))⟩

theorem realInverse_apply (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (F : Data d ι) (k : Mode d) (i : ι) :
    realInverse h hp hg F k i = solve (mode k ω + p i) (F k i) := rfl

theorem realInverse_kernel (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (F : Data d ι) (i : ι) (hi : p i = 0) : realInverse h hp hg F 0 i = 0 := by
  simp [realInverse_apply,hi,solve,symbol,mode]

theorem recover_real (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (F : Data d ι) (k : Mode d) (i : ι) :
    symbol (mode k ω + p i) * realInverse h hp hg F k i =
      F k i - if k = 0 then block p F i else 0 := by
  obtain ⟨ha,hs⟩ := h.lower_real hp hg k i
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl,block_apply]
    split
    · rename_i hi
      rw [realInverse_kernel h hp hg F i hi,mul_zero,sub_self]
    · rename_i hi
      rw [sub_zero]
      exact symbol_solve ha (hs (.inr hi)) _
  · rw [if_neg hk,sub_zero]
    exact symbol_solve ha (hs (.inl hk)) _

theorem realInverse_unique (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    {U : Data d ι} (hz : ∀ i, p i = 0 → U 0 i = 0)
    (he : ∀ k i, symbol (mode k ω + p i) * U k i =
      F k i - if k = 0 then block p F i else 0) :
    U = realInverse h hp hg F := by
  funext k
  apply lp.ext
  funext i
  obtain ⟨ha,hs⟩ := h.lower_real hp hg k i
  by_cases hn : k ≠ 0 ∨ p i ≠ 0
  · exact mul_left_cancel₀ (symbol_ne_zero ha (hs hn))
      ((he k i).trans (recover_real h hp hg F k i).symm)
  push Not at hn
  rw [hn.1,hz i hn.2,realInverse_kernel h hp hg F i hn.2]

def price (γ τ σ : ℝ) := γ⁻¹ + loss τ σ / γ

theorem price_pos (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ) : 0 < price γ τ σ :=
  add_pos (inv_pos.mpr hg) (div_pos (loss_pos ht hs) hg)

theorem scale_bound (ρ : ℝ) (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ) (k : Mode d) :
    stripWeight (ρ - σ) k * (scale γ τ k)⁻¹ ≤ price γ τ σ * stripWeight ρ k := by
  by_cases hk : k = 0
  · simpa [hk,scale,stripWeight,length₁,price] using (div_pos (loss_pos ht hs) hg).le
  rw [scale,if_neg hk,← div_eq_mul_inv]
  exact (strip_first ρ hg ht hs k).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (inv_pos.mpr hg).le) (Real.exp_pos _).le)

theorem wiener_real (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hf : Wiener ρ F) :
    Wiener (ρ-σ) (realInverse h hp hg F) ∧
    size (ρ-σ) (realInverse h hp hg F) ≤ price γ τ σ * size ρ F := by
  have hb (k : Mode d) :
      stripWeight (ρ-σ) k * ‖realInverse h hp hg F k‖ ≤
      price γ τ σ * (stripWeight ρ k * ‖F k‖) := by
    have hi : ‖realInverse h hp hg F k‖ ≤ (scale γ τ k)⁻¹ * ‖F k‖ :=
      norm_bound (inv_nonneg.mpr (scale_nn hg τ k))
        (fun i => h.real_estimate hp hg k i (F k i))
    exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans (by
      rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (scale_bound ρ hg ht hs k) (norm_nonneg _))
  unfold Wiener at hf
  have hx := hf.mul_left (price γ τ σ)
  have hy := hx.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb
  exact ⟨hy,(hy.tsum_le_tsum hb hx).trans_eq tsum_mul_left⟩

end KAMDrift

end
end

/- KAMDrift.RealEquation -/
section

/-! Analytic Hilbert-valued homological equation for a real normal spectrum.
The retained block is a constant vector; the solved part is in the domain of
the possibly unbounded diagonal generator at every phase of the smaller strip. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}

def RealDomain (p : ι → ℝ) (x : H ι) : Prop :=
  Memℓp (fun i => symbol (p i) * x i) 2

def realResponse (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ) (F : Data d ι) :=
  synth (realInverse h hp hg F)

theorem real_balance {U : Data d ι} (hf : Wiener ρ F) (hu : Wiener σ U)
    (hc : ∀ k i, symbol (mode k ω + p i) * U k i = F k i - if k = 0 then block p F i else 0)
    (hd : 0 < δ) (hz : z ∈ strip d (σ - δ)) (hz' : z ∈ strip d ρ) (i : ι) :
    (fderiv ℂ (synth U) z (lift ω)) i + symbol (p i) * (synth U z) i =
      (synth F z) i - block p F i := by
  let E := atSite i
  let A := E.comp (ContinuousLinearMap.apply ℂ (H ι) (lift ω))
  have h1 := ((hu.grad_estimate hd).1.summable hz).hasSum.mapL A
  have h2 := (hu.summable (mem_larger hz (sub_le_self _ hd.le))).hasSum.mapL E
  have h3 := (hf.summable hz').hasSum.mapL E
  have h4 : HasSum (fun k : Mode d => if k = 0 then block p F i else 0) (block p F i) :=
    hasSum_ite_eq (0 : Mode d) _
  rw [(hu.derivative hd hz).fderiv]
  apply (h1.add (h2.mul_left (symbol (p i)))).unique
  refine (h3.sub h4).congr_fun ?_
  intro k
  change ((plane k z • grad U k) (lift ω)) i + symbol (p i) * (plane k z • U k) i =
    (plane k z • F k) i - if k = 0 then block p F i else 0
  have hc' : (plane k z • F k) i - (if k = 0 then block p F i else 0) =
      plane k z * (symbol (mode k ω + p i) * U k i) := by
    rw [hc k i]
    by_cases hk : k = 0
    · subst k; simp [plane,phase_apply]
    · simp [hk]
  rw [hc']
  simp only [grad,ContinuousLinearMap.smulRight_apply,smul_apply,phase_lift,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,symbol,Complex.ofReal_add]
  ring

structure RealSolution (ω : Frequency d) (p : ι → ℝ) (F : Data d ι)
    (u : Point d → H ι) (r B L : ℝ) : Prop where
  hol : DifferentiableOn ℂ u (strip d r)
  periodic : ∀ z (m : Mode d), u (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = u z
  bound : ∀ z ∈ strip d r, ‖u z‖ ≤ B
  slope : ∀ z ∈ strip d r, ‖fderiv ℂ u z‖ ≤ L
  domain : ∀ z ∈ strip d r, RealDomain p (u z)
  equation : ∀ z ∈ strip d r, ∀ i,
    (fderiv ℂ u z (lift ω)) i + symbol (p i) * u z i = synth F z i - block p F i

theorem solve_real (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hd : 0 < δ) (hf : Wiener ρ F) :
    RealSolution ω p F (realResponse h hp hg F) (ρ-σ-δ) (price γ τ σ * size ρ F)
      (loss 1 δ * (price γ τ σ * size ρ F)) := by
  obtain ⟨hu,hb⟩ := wiener_real h hp hg ht hs hf
  have he (z : Point d) (hz : z ∈ strip d (ρ-σ-δ)) :=
    real_balance hf hu (recover_real h hp hg F) hd hz
      (mem_larger hz (by linarith : ρ-σ-δ ≤ ρ))
  exact ⟨fun _ hz => (hu.derivative hd hz).differentiableAt.differentiableWithinAt,
    synth_period_shift _,
    fun _ hz => (hu.norm_synth (mem_larger hz (sub_le_self _ hd.le))).trans hb,
    fun _ hz => (hu.derivative_bound hd hz).trans
      (mul_le_mul_of_nonneg_left hb (loss_pos zero_lt_one hd).le),by
        intro z hz
        let y := synth F z - block p F - fderiv ℂ (realResponse h hp hg F) z (lift ω)
        have hy : (fun i => symbol (p i) * realResponse h hp hg F z i) = ⇑y := by
          funext i
          exact eq_sub_of_add_eq' (he z hz i)
        unfold RealDomain
        rw [hy]; exact lp.memℓp y, he⟩

/-- Bound on the unbounded multiplier applied to the solution. -/
theorem RealSolution.multiplier_bound {r B L : ℝ} {u : Point d → H ι}
    (H : RealSolution ω p F u r B L) (hf : Wiener ρ F) (hr : r ≤ ρ)
    (hz : z ∈ strip d r) :
    ‖(⟨fun i => symbol (p i) * u z i,H.domain z hz⟩ : KAMInfinite.H ι)‖ ≤
      2 * size ρ F + L * ‖lift ω‖ := by
  let y := (⟨fun i => symbol (p i) * u z i,H.domain z hz⟩ : KAMInfinite.H ι)
  have he : y = synth F z - block p F - fderiv ℂ u z (lift ω) := by
    apply lp.ext
    funext i
    exact eq_sub_of_add_eq' (H.equation z hz i)
  change ‖y‖ ≤ _
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hf.norm_synth (mem_larger hz hr)) (norm_block_le p hf)))
    (((fderiv ℂ u z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (H.slope z hz) (norm_nonneg _))))

end KAMDrift

end
end

/- KAMDrift.Conjugacy -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}


/-- The diagonal generator is kept outside the bounded matrix algebra. -/
def Covariant (ω : Frequency d) (a : ℕ → ℝ) (X G : Point d → HS) (r : ℝ) : Prop :=
  DifferentiableOn ℂ X (strip d r) ∧ ∀ z ∈ strip d r, ∀ p : Pair,
    (fderiv ℂ X z (lift ω)) p + symbol (diff a p) * X z p = G z p

def rhs (P X Z : Point d → HS) (z : Point d) : HS :=
  P z + mm (P z) (X z) - Z z - mm (X z) (Z z)

def Gauge (A : HS) (x : V) : V := x + mv A x

def InvertibleAt (A : HS) (Q : V →L[ℂ] V) : Prop :=
  ‖Q‖ ≤ 2 ∧ ∀ x, Q (Gauge A x) = x ∧ Gauge A (Q x) = x

theorem invert_gauge {A : HS} (ha : ‖A‖ ≤ 1/2) : ∃ Q, InvertibleAt A Q := by
  obtain ⟨Q,hq,he⟩ := small_inverse (-mv A) (by rw [norm_neg];exact (mv_norm_le A).trans ha)
  refine ⟨Q,hq,fun x => ?_⟩
  simpa only [neg_apply,sub_neg_eq_add,Gauge] using he x

structure Change (ω : Frequency d) (a : ℕ → ℝ) (P X Z : Point d → HS) (r B : ℝ) : Prop where
  equation : Covariant ω a X (rhs P X Z) r
  periodic : ∀ z (m : Mode d), X (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = X z
  close : ∀ z ∈ strip d r, ‖X z‖ ≤ B
  inverse : ∀ z ∈ strip d r, ∃ Q, InvertibleAt (X z) Q

theorem Gauge_bound {A : HS} (x : V) : ‖Gauge A x - x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [Gauge,add_sub_cancel_left]; exact mv_bound A x

theorem gauge_solve {A : HS} {Q : V →L[ℂ] V} (hi : InvertibleAt A Q) (R : HS) :
    leftHS Q R + mm A (leftHS Q R) = R := by
  apply mv_injective
  ext x : 1
  rw [map_add,add_apply,mm_apply,leftHS_apply]
  exact (hi.2 (mv R x)).2

def residual (P C X D : HS) := P - C + mm P X - mm X D

theorem corrected {A : HS} {Q : V →L[ℂ] V} (hi : InvertibleAt A Q) (P C D : HS) :
    let Y := leftHS Q (residual P C A D)
    P + mm P A - (D + Y) - mm A (D + Y) = C - D := by
  dsimp only
  have h := gauge_solve hi (residual P C A D)
  rw [map_add]
  rw [show mm A (leftHS Q (residual P C A D)) = residual P C A D - leftHS Q (residual P C A D)
      from eq_sub_of_add_eq' h]
  generalize leftHS Q (residual P C A D) = R
  unfold residual
  abel

theorem correction_bound {A : HS} {Q : V →L[ℂ] V} (hi : InvertibleAt A Q)
    {P C D : HS} {M B e : ℝ} (hp : ‖P‖ ≤ M) (hd : ‖D‖ ≤ M) (ha : ‖A‖ ≤ B)
    (ht : ‖P-C‖ ≤ e) :
    ‖leftHS Q (residual P C A D)‖ ≤ 2 * e + 4*M*B := by
  have h1 := (mm_bound P A).trans (mul_le_mul hp ha (norm_nonneg _) ((norm_nonneg _).trans hp))
  have h2 := (mm_bound A D).trans (mul_le_mul ha hd (norm_nonneg _) ((norm_nonneg _).trans ha))
  apply (leftHS_bound _ _).trans
  apply (mul_le_mul_of_nonneg_right hi.1 (norm_nonneg _)).trans
  unfold residual
  linarith [norm_sub_le (P - C + mm P A) (mm A D),norm_add_le (P-C) (mm P A)]


end KAMDrift

end
end

/- KAMDrift.RealPrice -/
section

/-! Perturbing both the angular and the normal frequencies. The zero inverse
is used on exact resonances. The Lipschitz bounds include the case in which
the resonant partition differs at the two endpoints. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}

variable {D : ℝ}

private theorem at_kernel {a y : ℝ} (ha : 0 < a) (hy : a ≤ |y|) (x : ℂ) :
    ‖solve 0 x - solve y x‖ ≤ ‖x‖ * |0 - y| / a ^ 2 := by
  have hz : solve 0 x = 0 := by simp [solve,symbol]
  rw [hz,zero_sub,norm_neg,zero_sub,abs_neg]
  apply (norm_solve ha hy x).trans
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right
    (by rw [le_div_iff₀ ha]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)) ha.le

theorem reduced_divisor_sub {a s t : ℝ} (ha : 0 < a)
    (hs : s = 0 ∨ a ≤ |s|) (ht : t = 0 ∨ a ≤ |t|) (x : ℂ) :
    ‖solve s x - solve t x‖ ≤ ‖x‖ * |s - t| / a ^ 2 := by
  rcases hs with rfl|hs <;> rcases ht with rfl|ht
  · simp
  · exact at_kernel ha ht x
  · rw [norm_sub_rev,abs_sub_comm]; exact at_kernel ha hs x
  · simpa only [sub_self,norm_zero,zero_div,zero_add] using norm_solve_sub ha hs ht x x

theorem Gap.real_alternative (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ)
    (k : Mode d) (i : ι) :
    mode k ω + p i = 0 ∨ scale γ τ k ≤ |mode k ω + p i| := by
  by_cases he : k ≠ 0 ∨ p i ≠ 0
  · exact .inr ((h.lower_real hp hg k i).2 he)
  · push Not at he
    left; simp [he.1,he.2,mode]

theorem realInverse_diff (h : Gap γ τ ω p) (j : Gap γ τ ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D) (F : Data d ι) (k : Mode d) :
    ‖realInverse h hp hg F k - realInverse j hq hg F k‖ ≤
      (length₁ k * ‖ω-ν‖ + D) / (scale γ τ k)^2 * ‖F k‖ := by
  have hk : 0 ≤ length₁ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply norm_bound (by positivity)
  intro i
  have hb : |(mode k ω + p i) - (mode k ν + q i)| ≤ length₁ k * ‖ω-ν‖ + D := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (mode_sub_le k ω ν) (hd i))
  rw [lp.coeFn_sub,Pi.sub_apply,realInverse_apply,realInverse_apply]
  apply (reduced_divisor_sub (h.lower_real hp hg k i).1 (h.real_alternative hp hg k i)
    (j.real_alternative hq hg k i) (F k i)).trans
  rw [div_mul_eq_mul_div,mul_comm _ ‖F k i‖]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (sq_nonneg _)

theorem scale_sq (γ : ℝ) (ht : 0 < τ) (k : Mode d) :
    (scale γ τ k)^2 = scale (γ^2) (2*τ) k := by
  unfold scale
  split
  · rfl
  have hk : 0 ≤ length₁ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [diophLower,diophLower,div_pow,two_mul,Real.rpow_add_of_nonneg hk ht.le ht.le,sq (length₁ k ^ τ)]

def diffPrice (γ τ σ A D : ℝ) : ℝ :=
  loss (2*τ+1) σ / γ^2 * A + price (γ^2) (2*τ) σ * D

theorem scale_diff_bound (ρ : ℝ) (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ)
    (hD : 0 ≤ D) (k : Mode d) {A : ℝ} (hA : 0 ≤ A) :
    stripWeight (ρ-σ) k * ((length₁ k * A + D) / (scale γ τ k)^2) ≤
      diffPrice γ τ σ A D * stripWeight ρ k := by
  have h₁ : stripWeight (ρ-σ) k * length₁ k / (scale γ τ k)^2 ≤
      loss (2*τ+1) σ / γ^2 * stripWeight ρ k := by
    by_cases hk : k = 0
    · simp only [hk,length₁,Pi.zero_apply,Int.cast_zero,abs_zero,Finset.sum_const_zero,
        mul_zero,zero_div]
      exact mul_nonneg (div_nonneg (loss_pos (by positivity) hs).le (sq_nonneg _))
        (Real.exp_pos _).le
    · rw [scale,if_neg hk]
      exact strip_second ρ γ ht hs k
  have h₂ := scale_bound ρ (pow_pos hg 2) (by positivity : 0 < 2*τ) hs k
  rw [← scale_sq γ ht] at h₂
  unfold diffPrice
  convert! add_le_add (mul_le_mul_of_nonneg_right h₁ hA) (mul_le_mul_of_nonneg_right h₂ hD)
    using 1 <;> ring

theorem wiener_difference (h : Gap γ τ ω p) (j : Gap γ τ ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) :
    Wiener (ρ-σ) (realInverse h hp hg F - realInverse j hq hg F) ∧
    size (ρ-σ) (realInverse h hp hg F - realInverse j hq hg F) ≤
      diffPrice γ τ σ ‖ω-ν‖ D * size ρ F := by
  have hb (k : Mode d) :
      stripWeight (ρ-σ) k * ‖(realInverse h hp hg F - realInverse j hq hg F) k‖ ≤
      diffPrice γ τ σ ‖ω-ν‖ D * (stripWeight ρ k * ‖F k‖) := by
    have ha := realInverse_diff h j hp hq hg hD hd F k
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans (by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (scale_diff_bound ρ hg ht hs hD k (norm_nonneg _)) (norm_nonneg _))
  unfold Wiener at hf
  have hx := hf.mul_left (diffPrice γ τ σ ‖ω-ν‖ D)
  have hy := hx.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb
  exact ⟨hy,(hy.tsum_le_tsum hb hx).trans_eq tsum_mul_left⟩

theorem response_difference (h : Gap γ τ ω p) (j : Gap γ τ ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) (hz : z ∈ strip d (ρ-σ)) :
    ‖realResponse h hp hg F z - realResponse j hq hg F z‖ ≤
      diffPrice γ τ σ ‖ω-ν‖ D * size ρ F := by
  unfold realResponse
  rw [← (wiener_real h hp hg ht hs hf).1.synth_sub (wiener_real j hq hg ht hs hf).1 hz]
  obtain ⟨hw,hb⟩ := wiener_difference h j hp hq hg ht hs hD hd hf
  exact (hw.norm_synth hz).trans hb

end KAMDrift

end
end

/- KAMDrift.RealFamily -/
section

/-! Simultaneous variation of the input, angular frequency, and normal shifts.
When a degenerate normal block changes, its retained coefficient is estimated
using the separation at the endpoint at which it is nonresonant. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}

variable {D : ℝ}

theorem block_sub (p : ι → ℝ) (F G : Data d ι) :
    block p (F-G) = block p F - block p G := by
  apply lp.ext
  funext i
  simp only [block_apply,lp.coeFn_sub,Pi.sub_apply]
  split <;> simp

theorem block_variation (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D) (F : Data d ι) :
    ‖block p F - block q F‖ ≤ D / γ * ‖F 0‖ := by
  apply norm_bound (div_nonneg hD hg.le)
  intro i
  have hm (hh : γ ≤ D) :
      ‖F 0 i‖ ≤ D / γ * ‖F 0 i‖ :=
    le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hg).mpr hh)
  have ho : 0 ≤ D / γ * ‖F 0 i‖ := mul_nonneg (div_nonneg hD hg.le) (norm_nonneg _)
  have hi := hd i
  rw [lp.coeFn_sub,Pi.sub_apply,block_apply,block_apply]
  by_cases he : p i = 0 <;> by_cases hf : q i = 0
  · simpa [he,hf] using ho
  · rw [he,zero_sub,abs_neg] at hi
    simpa [he,hf] using hm ((hq i hf).trans hi)
  · rw [hf,sub_zero] at hi
    simpa [he,hf] using hm ((hp i he).trans hi)
  · simpa [he,hf] using ho

theorem norm_constant (hf : Wiener ρ F) : ‖F 0‖ ≤ size ρ F := by
  unfold Wiener at hf
  have hb := hf.le_tsum 0 (fun k _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  simpa only [size,show stripWeight ρ (0 : Mode d) = 1 by simp [stripWeight,length₁],
    one_mul] using hb

theorem block_difference (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D) (hf : Wiener ρ F) (hj : Wiener ρ G) :
    ‖block p F - block q G‖ ≤ size ρ (F-G) + D / γ * size ρ G := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (block p G) _).trans
  rw [← block_sub]
  exact add_le_add (norm_block_le p (hf.sub hj)) ((block_variation hp hq hg hD hd G).trans
    (mul_le_mul_of_nonneg_left (norm_constant hj) (div_nonneg hD hg.le)))

theorem realInverse_sub (h : Gap γ τ ω p) (hp : Separated γ p) (hg : 0 < γ) (F G : Data d ι) :
    realInverse h hp hg (F-G) = realInverse h hp hg F - realInverse h hp hg G := by
  funext k
  apply lp.ext
  funext i
  simp only [Pi.sub_apply,lp.coeFn_sub,realInverse_apply,solve,sub_div]

theorem size_triangle {U : Data d ι} (hf : Wiener ρ F) (hg : Wiener ρ G) (hu : Wiener ρ U) :
    size ρ (F-U) ≤ size ρ (F-G) + size ρ (G-U) := by
  have h1 := hf.sub hg
  have h2 := hg.sub hu
  have h3 := hf.sub hu
  unfold Wiener at h1 h2 h3
  unfold size
  rw [← h1.tsum_add h2]
  apply h3.tsum_le_tsum _ (h1.add h2)
  intro k
  simp only [Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le

theorem inverse_mixed (h : Gap γ τ ω p) (j : Gap γ τ ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) (hj : Wiener ρ G) :
    size (ρ-σ) (realInverse h hp hg F - realInverse j hq hg G) ≤
      price γ τ σ * size ρ (F-G) + diffPrice γ τ σ ‖ω-ν‖ D * size ρ G := by
  refine (size_triangle (wiener_real h hp hg ht hs hf).1
      (wiener_real h hp hg ht hs hj).1 (wiener_real j hq hg ht hs hj).1).trans ?_
  rw [← realInverse_sub]
  exact add_le_add (wiener_real h hp hg ht hs (hf.sub hj)).2
    (wiener_difference h j hp hq hg ht hs hD hd hj).2

theorem solution_mixed (h : Gap γ τ ω p) (j : Gap γ τ ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) (hj : Wiener ρ G) (hz : z ∈ strip d (ρ-σ)) :
    ‖realResponse h hp hg F z - realResponse j hq hg G z‖ ≤
      price γ τ σ * size ρ (F-G) + diffPrice γ τ σ ‖ω-ν‖ D * size ρ G := by
  have h1 := (wiener_real h hp hg ht hs hf).1
  have h2 := (wiener_real j hq hg ht hs hj).1
  unfold realResponse
  rw [← h1.synth_sub h2 hz]
  exact ((h1.sub h2).norm_synth hz).trans (inverse_mixed h j hp hq hg ht hs hD hd hf hj)

end KAMDrift

end
end
