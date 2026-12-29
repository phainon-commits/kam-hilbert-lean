import Base32.Part16

/- KAMTwist.Quotient -/
section

/-! Descent of the entire nonlinear flow to the product of circles and the
infinite Hilbert space. Uniqueness identifies different lifts of an initial
external phase. The product quotient gives joint continuity in time and state. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

structure TorusFlow20 {d m : ℕ} (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (E : Frequency d → Fin m → V) (f : Frequency m → Frequency m)
    (Φ : ℝ → (Angles19 d × V) ≃ₜ (Angles19 d × V)) : Prop where
  joint : Continuous (fun p : ℝ × Angles19 d × V => Φ p.1 p.2)
  zero : ∀ p, Φ 0 p = p
  add : ∀ s t p, Φ t (Φ s p) = Φ (s+t) p
  inverse : ∀ t, (Φ t).symm = Φ (-t)
  base : ∀ t p, (Φ t p).1 = rotate19 ω p.1 t
  solves : ∀ b x, Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f
    (fun t => (Φ t (baseCircle19 b,x)).2)

variable {d m : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
variable {B : HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {E : Frequency d → Fin m → V} {f : Frequency m → Frequency m}
variable {S : Frequency d → ℝ → V ≃ V} {ξ R : Frequency m}
variable {Φ : ℝ → (Angles19 d × V) ≃ₜ (Angles19 d × V)}
variable {Z : Angles19 d → Angles19 m → V}

theorem rotate_base20 (ω b : Frequency d) (t : ℝ) :
    rotate19 ω (baseCircle19 b) t = baseCircle19 (b+t • ω) := by
  funext j
  change Circle.exp (ω j*t) * Circle.exp (b j) = Circle.exp (b j+t*ω j)
  rw [mul_comm (ω j),mul_comm,Circle.exp_add]

/-- The lifted nonlinear cocycle depends only on the external phase modulo
integer multiples of the full period, for arbitrary initial Hilbert data. -/
theorem Cocycle20.periodic (h : Cocycle20 ω a P E f S)
    (hp : ∀ (b : Frequency d) (k : Mode d),
      P (lift (b + fun j => 2*Real.pi*(k j : ℝ))) = P (lift b))
    (he : ∀ (b : Frequency d) (k : Mode d), E (b + fun j => 2*Real.pi*(k j : ℝ)) = E b)
    (hu : ∀ b x, ∃! u, Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f u ∧ u 0 = x)
    (b : Frequency d) (k : Mode d) (t : ℝ) (x : V) :
    S (b + fun j => 2*Real.pi*(k j : ℝ)) t x = S b t x := by
  let δ : Frequency d := fun j => 2*Real.pi*(k j : ℝ)
  have hs : Driven20 ω a P (lift b) (fun s => E (b+s • ω)) f
      (fun s => S (b+δ) s x) := by
    have eq (s : ℝ) : b+δ+s • ω = b+s • ω+δ := add_right_comm ..
    have hp' (y : Frequency d) : P (lift (y+δ)) = P (lift y) := hp y k
    have he' (y : Frequency d) : E (y+δ) = E y := he y k
    simpa only [Driven20,path_eq20,eq,hp',he'] using h.solves (b+δ) x
  exact congrFun ((hu b x).unique ⟨hs,h.zero _ _⟩ ⟨h.solves b x,h.zero _ _⟩) t

/-- Descent uses an arbitrary argument only to define the function.
The identity on every lift proves both well-definedness and continuity. -/
theorem Cocycle20.quotient (h : Cocycle20 ω a P E f S)
    (hc : Continuous (fun p : Frequency d × ℝ × V => S p.1 p.2.1 p.2.2))
    (hp : ∀ (b : Frequency d) (k : Mode d),
      P (lift (b + fun j => 2*Real.pi*(k j : ℝ))) = P (lift b))
    (he : ∀ (b : Frequency d) (k : Mode d), E (b + fun j => 2*Real.pi*(k j : ℝ)) = E b)
    (hu : ∀ b x, ∃! u, Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f u ∧ u 0 = x) :
    ∃ Φ, TorusFlow20 ω a P E f Φ ∧ ∀ t b x,
      Φ t (baseCircle19 b,x) = (baseCircle19 (b+t • ω),S b t x) := by
  let arg := Function.surjInv (baseCircle19_surj d)
  let F := fun (t : ℝ) (p : Angles19 d × V) => (rotate19 ω p.1 t,S (arg p.1) t p.2)
  have liftF (t : ℝ) (b : Frequency d) (x : V) :
      F t (baseCircle19 b,x) = (baseCircle19 (b+t • ω),S b t x) := by
    have ha : baseCircle19 (arg (baseCircle19 b)) = baseCircle19 b :=
      Function.surjInv_eq (baseCircle19_surj d) _
    obtain ⟨k,hk⟩ := baseCircle19_fibre ha
    change (rotate19 ω (baseCircle19 b) t,S (arg (baseCircle19 b)) t x) = _
    rw [rotate_base20,hk,h.periodic hp he hu]
  have joint : Continuous (fun p : ℝ × Angles19 d × V => F p.1 p.2) := by
    have hq : IsOpenQuotientMap
        (Prod.map (id : ℝ → ℝ) (Prod.map (@baseCircle19 d) (id : V → V))) :=
      IsOpenQuotientMap.id.prodMap ((baseCircle19_quotient d).prodMap IsOpenQuotientMap.id)
    apply hq.continuous_comp_iff.mp
    change Continuous (fun p : ℝ × Frequency d × V => F p.1 (baseCircle19 p.2.1,p.2.2))
    simp_rw [liftF]
    exact ((baseCircle19_quotient d).continuous.comp
      (continuous_snd.fst.add (continuous_fst.smul continuous_const))).prodMk
        (hc.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)))
  have zero (p : Angles19 d × V) : F 0 p = p := by
    rcases p with ⟨q,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d q
    rw [liftF,zero_smul,add_zero,h.zero]
  have add (s t : ℝ) (p : Angles19 d × V) : F t (F s p) = F (s+t) p := by
    rcases p with ⟨q,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d q
    rw [liftF,liftF,liftF,h.add,add_smul,add_assoc]
  let Φ : ℝ → (Angles19 d × V) ≃ₜ (Angles19 d × V) := fun t =>
    { toFun := F t
      invFun := F (-t)
      left_inv := fun p => by rw [add,add_neg_cancel,zero]
      right_inv := fun p => by rw [add,neg_add_cancel,zero]
      continuous_toFun := joint.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := joint.comp (continuous_const.prodMk continuous_id) }
  refine ⟨Φ,⟨joint,zero,add,fun _ => Homeomorph.ext fun _ => rfl,fun _ _ => rfl,?_⟩,liftF⟩
  intro b x
  change Driven20 _ _ _ _ _ _ (fun t => (F t (baseCircle19 b,x)).2)
  simp only [liftF]
  exact h.solves b x

/-- A single all-data flow for the chosen frame and frequency law. -/
theorem Modes20.torus (M : Modes20 ω a P E ξ r) (hf : Continuous f)
    (J : BlockFlow ω a P B T r c)
    (hp : ∀ (b : Frequency d) (k : Mode d),
      P (lift (b + fun j => 2*Real.pi*(k j : ℝ))) = P (lift b)) :
    ∃ Φ, TorusFlow20 ω a P E f Φ := by
  obtain ⟨S,hS⟩ := cocycle20 (M.solve hf)
  have hc := hS.joint_of_hol hf J M.hol M.moving
  obtain ⟨Φ,hΦ,_⟩ := hS.quotient hc hp M.periodic (M.solve hf)
  exact ⟨Φ,hΦ⟩

/-- For Fourier synthesis the remaining periodicity follows term by term. -/
theorem Modes20.torus_synth {D : MatrixData d}
    (M : Modes20 ω a (synth D) E ξ r) (hf : Continuous f)
    (J : BlockFlow ω a (synth D) B T r c) :
    ∃ Φ, TorusFlow20 ω a (synth D) E f Φ := by
  apply M.torus hf J
  intro b k
  have hl (x y : Frequency d) : lift (x+y) = lift x + lift y := by
    funext i
    simp [lift]
  rw [hl,synth_period_shift]

theorem TorusFlow20.norm (h : TorusFlow20 ω a P E f Φ)
    (M : Modes20 ω a P E ξ r) (hf : Continuous f) (t : ℝ) (p : Angles19 d × V) :
    ‖(Φ t p).2‖ = ‖p.2‖ := by
  rcases p with ⟨q,x⟩
  obtain ⟨b,rfl⟩ := baseCircle19_surj d q
  simpa only [h.zero] using (M.invariants hf (h.solves b x) t).1

/-- Exact transport on each embedded shell, with all initial circle phases. -/
theorem Shell20.transport (H : Shell20 ω a P E ξ R r Z)
    (h : TorusFlow20 ω a P E f Φ) (hf : Continuous f) (t : ℝ)
    (p : Angles19 d) (q : Angles19 m) :
    Φ t (p,Z p q) = (rotate19 ω p t,
      Z (rotate19 ω p t) (rotate19 (ξ+f (actions20 R)) q t)) := by
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  refine Prod.ext (h.base t _) ?_
  rw [rotate_base20]
  exact congrFun ((H.motion f b q).2.2 hf _ (h.solves b _) (by rw [h.zero])) t

/-- The embedding is a homeomorphism onto its image, conjugating the
restricted physical evolution to a rigid rotation on both circle factors. -/
theorem Shell20.conjugacy (H : Shell20 ω a P E ξ R r Z)
    (h : TorusFlow20 ω a P E f Φ) (hf : Continuous f) :
    ∃ e : (Angles19 d × Angles19 m) ≃ₜ
        ↥(Set.range (fun p : Angles19 d × Angles19 m => (p.1,Z p.1 p.2))),
      (∀ p, (e p).1 = (p.1,Z p.1 p.2)) ∧
      ∀ t p, Φ t (e p).1 =
        (e (rotate19 ω p.1 t,rotate19 (ξ+f (actions20 R)) p.2 t)).1 := by
  exact ⟨H.embedding.isEmbedding.toHomeomorph,fun _ => rfl,
    fun t p => H.transport h hf t p.1 p.2⟩

/-- Invariance is equality of sets, for every positive or negative time. -/
theorem Shell20.invariant (H : Shell20 ω a P E ξ R r Z)
    (h : TorusFlow20 ω a P E f Φ) (hf : Continuous f) (t : ℝ) :
    let A := Set.range (fun p : Angles19 d × Angles19 m => (p.1,Z p.1 p.2))
    Φ t '' A = A := by
  intro A
  have hm (s : ℝ) : Set.MapsTo (Φ s) A A := by
    rintro _ ⟨⟨p,q⟩,rfl⟩
    exact ⟨(rotate19 ω p s,rotate19 (ξ+f (actions20 R)) q s),(H.transport h hf s p q).symm⟩
  refine Set.Subset.antisymm (hm t).image_subset fun x hx => ?_
  exact ⟨Φ (-t) x,hm (-t) hx,by rw [h.add,neg_add_cancel,h.zero]⟩

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Hamilton -/
section

/-! A real quartic Hamiltonian for finite modal couplings in the ambient complex Hilbert space. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {m : ℕ}

def mix20 (W : Fin m → Fin m → ℝ) (I : Frequency m) (i : Fin m) : ℝ :=
  ∑ j, W i j * I j

def energy20 (W : Fin m → Fin m → ℝ) (v : Fin m → V) (u : V) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, ∑ j, W i j * (amps20 v u i * amps20 v u j)

theorem realInner_eq_re20 (u v : V) : ⟪u,v⟫_ℝ = (⟪u,v⟫_ℂ).re := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  let : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  exact (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v).symm

theorem amplitude_deriv20 (v u : V) :
    HasFDerivAt (fun x => ‖⟪v,x⟫_ℂ‖^2)
      ((2:ℝ) • innerSL ℝ (⟪v,u⟫_ℂ • v)) u := by
  convert! (((innerSL ℂ v).restrictScalars ℝ).hasFDerivAt (x := u)).norm_sq using 1
  ext h
  change (2:ℝ) • ⟪⟪v,u⟫_ℂ • v,h⟫_ℝ = (2:ℕ) • ⟪⟪v,u⟫_ℂ,⟪v,h⟫_ℂ⟫_ℝ
  rw [smul_eq_mul, two_smul, two_mul,realInner_eq_re20,real_inner_eq_re_inner ℂ,
    RCLike.inner_apply,inner_smul_left,mul_comm]
  rfl

theorem grad_force20 (v : Fin m → V) (f : Frequency m → Frequency m) (u : V) :
    (-Complex.I) • force20 v f u =
      ∑ i, (f (amps20 v u) i) • (⟪v i,u⟫_ℂ • v i) := by
  rw [force20, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_assoc (f (amps20 v u) i), Complex.real_smul, smul_smul, symbol, ← mul_assoc, ← mul_assoc,
    neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private theorem symm_sum20 {W : Fin m → Fin m → ℝ} (hW : ∀ i j, W i j = W j i)
    (I D : Frequency m) :
    ∑ i, mix20 W I i * D i =
      (1 / 4 : ℝ) * ∑ i, ∑ j, W i j * (I i * (2 * D j) + I j * (2 * D i)) := by
  have hx : (∑ i, ∑ j, W i j * (I i * (2 * D j))) =
      ∑ i, ∑ j, W i j * (I j * (2 * D i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hW i j]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hx, ← two_mul, ← mul_assoc]
  simp only [mix20, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The real Riesz representative of the derivative is exactly `-i` times the force.
No independence or orthogonality assumption on the modal vectors is needed. -/
theorem hasFDerivAt_energy20 {W : Fin m → Fin m → ℝ} (hW : ∀ i j, W i j = W j i)
    (v : Fin m → V) (u : V) :
    HasFDerivAt (energy20 W v) (innerSL ℝ ((-Complex.I) • force20 v (mix20 W) u)) u := by
  have ha (i : Fin m) : HasFDerivAt (fun x => amps20 v x i)
      ((2:ℝ) • innerSL ℝ (⟪v i,u⟫_ℂ • v i)) u := amplitude_deriv20 _ _
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((ha i).fun_mul (ha j)).const_mul (W i j)).const_mul (1/4:ℝ)
  convert! hd using 1
  ext h
  rw [innerSL_apply_apply, grad_force20, sum_inner]
  simp only [real_inner_smul_left, sum_apply, add_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply]
  exact symm_sum20 hW (amps20 v u) (fun i => ⟪⟪v i,u⟫_ℂ • v i,h⟫_ℝ)

theorem fderiv_energy20 {W : Fin m → Fin m → ℝ} (hW : ∀ i j, W i j = W j i)
    (v : Fin m → V) (u h : V) :
    fderiv ℝ (energy20 W v) u h = (⟪(-Complex.I) • force20 v (mix20 W) u,h⟫_ℂ).re := by
  rw [(hasFDerivAt_energy20 hW v u).fderiv, innerSL_apply_apply, realInner_eq_re20]

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Matrix -/
section

/-! Column dominance gives the action twist with an explicit constant. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor
variable {n m : ℕ}

/-- Sufficient condition for a uniform lower bound in a coordinate selected by the mode. -/
def columnGap20 (W : Fin m → Fin m → ℝ) (σ : ℝ) : Prop :=
  ∀ i, σ + ∑ j ∈ Finset.univ.erase i, |W j i| ≤ |W i i|

theorem columnGap20.lower {W : Fin m → Fin m → ℝ} {σ : ℝ}
    (hW : columnGap20 W σ) (l : Mode m) (i : Fin m)
    (hmax : ∀ j, |(l j : ℝ)| ≤ |(l i : ℝ)|) :
    |(l i : ℝ)| * σ ≤ |∑ j, (l j : ℝ) * W j i| := by
  have htail : |∑ j ∈ Finset.univ.erase i, (l j : ℝ) * W j i| ≤
      |(l i : ℝ)| * ∑ j ∈ Finset.univ.erase i, |W j i| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hmax j) (abs_nonneg _)
  have hdiag := mul_le_mul_of_nonneg_left (hW i) (abs_nonneg (l i : ℝ))
  rw [mul_add, ← abs_mul] at hdiag
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have htri := abs_sub_abs_le_abs_sub ((l i : ℝ) * W i i)
    (-(∑ j ∈ Finset.univ.erase i, (l j : ℝ) * W j i))
  rw [abs_neg, sub_neg_eq_add, add_comm] at htri
  linarith

theorem mode_mix20_insert (W : Fin (n+1) → Fin (n+1) → ℝ) (l : Mode (n+1))
    (i : Fin (n+1)) (y : Frequency n) (s u : ℝ) :
    mode l (mix20 W (i.insertNth s y)) - mode l (mix20 W (i.insertNth u y)) =
      (∑ j, (l j : ℝ) * W j i) * (s - u) := by
  rw [mode, mode, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, mix20, mix20, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, ← mul_sub, mul_assoc]
  · intro k _ hk
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, sub_self]
  · simp

theorem columnGap20.twist {W : Fin (n+1) → Fin (n+1) → ℝ} {σ : ℝ}
    (hW : columnGap20 W σ) : Twist20 (mix20 W) σ where
  continuous := by unfold mix20; fun_prop
  slope := by
    intro l hl
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => |(l i : ℝ)|) Finset.univ_nonempty
    refine ⟨i, fun y s u => ?_⟩
    rw [mode_mix20_insert, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hs : 0 ≤ σ
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hl
      have hj' : (1:ℝ) ≤ |(l j : ℝ)| := by
        exact_mod_cast Int.one_le_abs (show l j ≠ 0 from hj)
      have hi : 1 ≤ |(l i : ℝ)| := hj'.trans (hmax j (Finset.mem_univ j))
      exact (le_mul_of_one_le_left hs hi).trans (hW.lower l i fun k => hmax k (Finset.mem_univ k))
    · exact (le_of_not_ge hs).trans (abs_nonneg _)

/-- Two coupled actions with nonzero cross terms. -/
def pair20 (i j : Fin 2) : ℝ := if i = j then 2 else 1

theorem pair20_symm (i j : Fin 2) : pair20 i j = pair20 j i := by
  simp [pair20, eq_comm]

theorem pair20_gap : columnGap20 pair20 1 := by
  intro i
  have he := Finset.sum_erase_add Finset.univ (fun j => |pair20 j i|) (Finset.mem_univ i)
  fin_cases i <;> norm_num [Fin.sum_univ_two, pair20] at *

theorem pair20_twist : Twist20 (mix20 pair20) 1 := columnGap20.twist pair20_gap

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Inverse -/
section

/-! Every nonsingular real coupling admits an explicit positive twist.
The constant is the reciprocal of the maximum absolute column sum of its inverse. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor
variable {n : ℕ}
variable {W R : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}

def maxColumn20 (R : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => ∑ k, |R k j|)

theorem column_le_maxColumn20 (R : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (j : Fin (n+1)) :
    ∑ k, |R k j| ≤ maxColumn20 R :=
  Finset.le_sup' (fun j => ∑ k, |R k j|) (Finset.mem_univ j)

theorem maxColumn20_pos (hWR : W * R = 1) : 0 < maxColumn20 R := by
  have he : (∑ j, W 0 j * R j 0) = 1 := by
    rw [← Matrix.mul_apply, hWR, Matrix.one_apply_eq]
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he ▸ one_ne_zero :
    (∑ j, W 0 j * R j 0) ≠ 0)
  refine lt_of_lt_of_le ?_ (column_le_maxColumn20 R 0)
  refine Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, hi, abs_pos.mpr ?_⟩
  exact right_ne_zero_of_mul hn

/-- An explicit right inverse suffices, independently of the Hamiltonian symmetry. -/
theorem twist20_of_rightInverse (hWR : W * R = 1) :
    Twist20 (mix20 W) (maxColumn20 R)⁻¹ where
  continuous := by unfold mix20; fun_prop
  slope := by
    intro l hl
    let x : Frequency (n+1) := fun j => (l j : ℝ)
    let z := Matrix.vecMul x W
    have hz : Matrix.vecMul z R = x := by
      rw [show z = Matrix.vecMul x W from rfl, Matrix.vecMul_vecMul, hWR, Matrix.vecMul_one]
    obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ
      (fun k => |z k|) Finset.univ_nonempty
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hl
    have hj' : (1:ℝ) ≤ |(l j : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show l j ≠ 0 from hj)
    have he : ∑ k, z k * R k j = (l j : ℝ) := congrFun hz j
    refine ⟨i, fun y s u => ?_⟩
    rw [mode_mix20_insert W l i y s u, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    change (maxColumn20 R)⁻¹ ≤ |z i|
    rw [inv_le_iff_one_le_mul₀ (maxColumn20_pos hWR)]
    refine hj'.trans ?_
    rw [← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (column_le_maxColumn20 R j) (abs_nonneg (z i)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (himax k hk) (abs_nonneg _)

theorem twist20_of_det_ne_zero (hW : W.det ≠ 0) :
    0 < (maxColumn20 W⁻¹)⁻¹ ∧ Twist20 (mix20 W) (maxColumn20 W⁻¹)⁻¹ := by
  have he := W.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hW)
  exact ⟨inv_pos.mpr (maxColumn20_pos he), twist20_of_rightInverse he⟩

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Nonlinear -/
section

/-! Diagonal nonlinear corrections to a coupled action law.
Monotonicity preserves the column gap. Scalar primitives give the Hamiltonian. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {m n : ℕ} {σ : ℝ}
variable {W : Fin m → Fin m → ℝ} {g Φ : Fin m → ℝ → ℝ}

def nonlinearMix20 (W : Fin m → Fin m → ℝ) (g : Fin m → ℝ → ℝ)
    (I : Frequency m) (i : Fin m) : ℝ := mix20 W I i + g i (I i)

def nonlinearEnergy20 (W : Fin m → Fin m → ℝ) (Φ : Fin m → ℝ → ℝ)
    (v : Fin m → V) (u : V) : ℝ := energy20 W v u + ∑ i, Φ i (amps20 v u i)

theorem hasFDerivAt_nonlinearEnergy20 (hW : ∀ i j, W i j = W j i)
    (hΦ : ∀ i x, HasDerivAt (Φ i) (g i x / 2) x) (v : Fin m → V) (u : V) :
    HasFDerivAt (nonlinearEnergy20 W Φ v)
      (innerSL ℝ ((-Complex.I) • force20 v (nonlinearMix20 W g) u)) u := by
  have hd := (hasFDerivAt_energy20 hW v u).fun_add (HasFDerivAt.fun_sum
    (u := Finset.univ) fun i _ => (hΦ i _).comp_hasFDerivAt u (amplitude_deriv20 (v i) u))
  convert! hd using 1
  ext h
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    grad_force20, sum_inner, real_inner_smul_left, nonlinearMix20, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold amps20
  ring

private def secant20 (W : Fin m → Fin m → ℝ) (g : Fin m → ℝ → ℝ) (s u : ℝ)
    (j k : Fin m) : ℝ :=
  if j = k then W j k + (g j s - g j u) / (s-u) else W j k

private theorem secant20_gap (hW : ∀ i, σ + ∑ j ∈ Finset.univ.erase i, |W j i| ≤ W i i)
    (hg : ∀ i, Monotone (g i)) (s u : ℝ) : columnGap20 (secant20 W g s u) σ := by
  intro i
  have hsum : ∑ j ∈ Finset.univ.erase i, |secant20 W g s u j i| =
      ∑ j ∈ Finset.univ.erase i, |W j i| := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [secant20, if_neg (Finset.mem_erase.mp hj).1]
  have hpos : 0 ≤ (g i s - g i u) / (s-u) := by
    rcases le_total s u with h | h
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hg i h)) (sub_nonpos.mpr h)
    · exact div_nonneg (sub_nonneg.mpr (hg i h)) (sub_nonneg.mpr h)
  rw [hsum, secant20, if_pos rfl]
  exact (hW i).trans ((le_add_of_nonneg_right hpos).trans (le_abs_self _))

private theorem mode_nonlinearMix20_insert (W : Fin (n+1) → Fin (n+1) → ℝ)
    (g : Fin (n+1) → ℝ → ℝ) (l : Mode (n+1))
    (i : Fin (n+1)) (y : Frequency n) (s u : ℝ) :
    mode l (nonlinearMix20 W g (i.insertNth s y)) -
      mode l (nonlinearMix20 W g (i.insertNth u y)) =
      (∑ j, (l j : ℝ) * secant20 W g s u j i) * (s-u) := by
  by_cases h : s = u
  · simp [h]
  rw [mode, mode, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, nonlinearMix20, nonlinearMix20, add_sub_add_comm, mix20, mix20,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, ← mul_sub, mul_assoc, secant20]
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl, add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr h),
        Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · rw [if_neg hj]
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, sub_self, add_zero]
  · intro k _ hk
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, sub_self]
  · simp

theorem nonlinearMix20_twist {W : Fin (n+1) → Fin (n+1) → ℝ} {g : Fin (n+1) → ℝ → ℝ}
    (hW : ∀ i, σ + ∑ j ∈ Finset.univ.erase i, |W j i| ≤ W i i)
    (hc : ∀ i, Continuous (g i)) (hg : ∀ i, Monotone (g i)) :
    Twist20 (nonlinearMix20 W g) σ where
  continuous := by unfold nonlinearMix20 mix20; fun_prop
  slope := by
    intro l hl
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => |(l i : ℝ)|) Finset.univ_nonempty
    refine ⟨i, fun y s u => ?_⟩
    rw [mode_nonlinearMix20_insert, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hs : 0 ≤ σ
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hl
      have hj' : (1:ℝ) ≤ |(l j : ℝ)| := by
        exact_mod_cast Int.one_le_abs (show l j ≠ 0 from hj)
      have hi : 1 ≤ |(l i : ℝ)| := hj'.trans (hmax j (Finset.mem_univ j))
      exact (le_mul_of_one_le_left hs hi).trans
        ((secant20_gap hW hg s u).lower l i fun k => hmax k (Finset.mem_univ k))
    · exact (le_of_not_ge hs).trans (abs_nonneg _)

/-- A coupled two-action law with cubic self-interaction. -/
def cubicPair20 : Frequency 2 → Frequency 2 :=
  nonlinearMix20 pair20 (fun _ x => x^3)

theorem cubicPair20_twist : Twist20 cubicPair20 1 := by
  refine nonlinearMix20_twist ?_ (fun _ => by fun_prop) (fun _ => ?_)
  · intro i
    have h := pair20_gap i
    rwa [show |pair20 i i| = pair20 i i by simp [pair20]] at h
  · exact (Odd.strictMono_pow (show Odd 3 from ⟨1, rfl⟩)).monotone

/-- The Hamiltonian has a mixed quartic part and a diagonal octic part. -/
theorem cubicPair20_hamilton (v : Fin 2 → V) (u : V) :
    HasFDerivAt (fun x => energy20 pair20 v x + ∑ i, amps20 v x i ^ 4 / 8)
      (innerSL ℝ ((-Complex.I) • force20 v cubicPair20 u)) u := by
  refine hasFDerivAt_nonlinearEnergy20 (g := fun _ x => x^3) (Φ := fun _ x => x^4/8)
    pair20_symm ?_ v u
  intro i x
  convert! ((hasDerivAt_id' x).pow 4).div_const 8 using 1
  norm_num
  ring

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Obstruction -/
section

/-! A scalar phase shift translates all internal frequencies by the same
amount. An integer relation with zero total internal coefficient persists
at every shift. Otherwise each relation rules out at most one shift. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
variable {m d : ℕ} {ξ : Frequency m} {ω : Frequency d} {γ : ℝ}

/-- The only freedom available to a common scalar spin. -/
def scalarShift20 (ξ : Frequency m) (s : ℝ) : Frequency m := fun i => ξ i + s

/-- Joint rational independence, without a quantitative small-divisor bound. -/
def JointFree20 (ξ : Frequency m) (ω : Frequency d) : Prop :=
  ∀ q : Mode (m+d), q ≠ 0 → mode q (Fin.append ξ ω) ≠ 0

/-- A nontrivial integer relation unchanged by common phase shifts. -/
def ShiftObstruction20 (ξ : Frequency m) (ω : Frequency d) : Prop :=
  ∃ (l : Mode m) (k : Mode d), (l ≠ 0 ∨ k ≠ 0) ∧ (∑ i, l i) = 0 ∧ mode l ξ + mode k ω = 0

theorem mode_scalarShift20 (l : Mode m) (k : Mode d) (ξ : Frequency m) (ω : Frequency d)
    (s : ℝ) :
    mode (Fin.append l k) (Fin.append (scalarShift20 ξ s) ω) =
      (mode l ξ + mode k ω) + ((∑ i, l i : ℤ) : ℝ)*s := by
  rw [mode_append20]
  simp only [Fin.append_left,Fin.append_right,mode,scalarShift20,mul_add,
    Finset.sum_add_distrib,Int.cast_sum,Finset.sum_mul]
  ring

theorem ShiftObstruction20.resonant (h : ShiftObstruction20 ξ ω) (s : ℝ) :
    ¬ JointFree20 (scalarShift20 ξ s) ω := by
  obtain ⟨l,k,hn,hz,he⟩ := h
  have hq : Fin.append l k ≠ 0 := by
    intro hq
    rcases hn with hl | hk
    · exact hl (funext fun i => by simpa using congrFun hq (Fin.castAdd d i))
    · exact hk (funext fun i => by simpa using congrFun hq (Fin.natAdd m i))
  intro hf
  apply hf _ hq
  rw [mode_scalarShift20,hz,he,Int.cast_zero,zero_mul,add_zero]

theorem ShiftObstruction20.not_free (h : ShiftObstruction20 ξ ω) (hg : 0 < γ) (s τ : ℝ) :
    ¬ Free18 (Fin.append (scalarShift20 ξ s) ω) γ τ := by
  intro hf
  apply h.resonant s
  intro q hq he
  have hb := hf q hq
  rw [he,abs_zero,zero_mul] at hb
  linarith only [hb,hg]

/-- The first three negative cubes have the persistent relation (19,-26,7). -/
theorem cubic_shift_obstruction20 (ω : Frequency d) :
    ShiftObstruction20 ![-1,-8,-27] ω := by
  refine ⟨![19,-26,7],0,Or.inl ?_,?_,?_⟩
  · intro hz
    have h := congrFun hz 0
    norm_num at h
  · norm_num [Fin.sum_univ_succ]
  · norm_num [mode,Fin.sum_univ_succ]

theorem cubic_shift_not_free20 (ω : Frequency d) (hg : 0 < γ) (s τ : ℝ) :
    ¬ Free18 (Fin.append ![-1+s,-8+s,-27+s] ω) γ τ := by
  have he : ![-1+s,-8+s,-27+s] = scalarShift20 ![-1,-8,-27] s := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (cubic_shift_obstruction20 ω).not_free hg s τ

/-- Every exceptional shift is a quotient determined by one integer mode. -/
theorem countable_bad_shift20 (h : ¬ ShiftObstruction20 ξ ω) :
    {s : ℝ | ¬ JointFree20 (scalarShift20 ξ s) ω}.Countable := by
  let excluded (p : Mode m × Mode d) :=
    -(mode p.1 ξ + mode p.2 ω) / ((∑ i, p.1 i : ℤ) : ℝ)
  apply (Set.countable_range excluded).mono
  intro s hs
  change ¬ JointFree20 _ _ at hs
  unfold JointFree20 at hs
  push Not at hs
  obtain ⟨q,hq,he⟩ := hs
  let l : Mode m := fun i => q (Fin.castAdd d i)
  let k : Mode d := fun j => q (Fin.natAdd m j)
  have es : Fin.append l k = q := Fin.append_castAdd_natAdd
  have hn : l ≠ 0 ∨ k ≠ 0 := by
    by_contra! hz
    apply hq
    funext j
    exact Fin.addCases (fun i => congrFun hz.1 i) (fun i => congrFun hz.2 i) j
  rw [← es,mode_scalarShift20] at he
  have hz : (∑ i, l i) ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,zero_mul,add_zero] at he
    exact h ⟨l,k,hn,hz,he⟩
  refine ⟨(l,k),?_⟩
  change -(mode l ξ + mode k ω) / ((∑ i, l i : ℤ) : ℝ) = s
  rw [div_eq_iff (by exact_mod_cast hz : ((∑ i, l i : ℤ) : ℝ) ≠ 0),mul_comm s]
  linarith only [he]

/-- Dichotomy for joint rational independence under a common phase shift. -/
theorem countable_bad_shift_iff20 (ξ : Frequency m) (ω : Frequency d) :
    {s : ℝ | ¬ JointFree20 (scalarShift20 ξ s) ω}.Countable ↔ ¬ ShiftObstruction20 ξ ω := by
  refine ⟨fun hc ho => ?_,countable_bad_shift20⟩
  exact Set.not_countable_univ (α:=ℝ) (hc.mono fun s _ => ho.resonant s)

theorem ae_joint_shift20 (h : ¬ ShiftObstruction20 ξ ω) :
    ∀ᵐ s : ℝ ∂volume, JointFree20 (scalarShift20 ξ s) ω :=
  ae_iff.mpr ((countable_bad_shift20 h).measure_zero _)

theorem dense_joint_shift20 (h : ¬ ShiftObstruction20 ξ ω) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Ioo a b, JointFree20 (scalarShift20 ξ s) ω := by
  by_contra! hh
  have hs : Set.Ioo a b ⊆ {s : ℝ | ¬ JointFree20 (scalarShift20 ξ s) ω} := hh
  have hn := measure_mono (μ:=volume) hs
  rw [Real.volume_Ioo,(countable_bad_shift20 h).measure_zero volume] at hn
  exact (not_lt_of_ge hn) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Scalar -/
section

/-! A quantitative criterion for a common scalar spin. The spin cannot move
the integer modes of total internal coefficient zero. For all other modes
the absolute value of the slope in the scalar parameter is at least one. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
variable {m d : ℕ} {ξ : Frequency m} {ω : Frequency d} {γ δ t : ℝ}

/-- Diophantine control restricted to the sublattice left fixed by a scalar shift. -/
def QuantShift20 (ξ : Frequency m) (ω : Frequency d) (γ t : ℝ) : Prop :=
  ∀ q : Mode (m+d), q ≠ 0 → (∑ i : Fin m, q (Fin.castAdd d i)) = 0 →
    3*γ ≤ |mode q (Fin.append ξ ω)| * length₁ q ^ t

def shiftCost20 (m d : ℕ) (t δ : ℝ) :=
  6*δ * ∑' q : Mode (m+d), length₁ q ^ (-t)

theorem shiftCost20_nonneg (m d : ℕ) (t : ℝ) (hd : 0 ≤ δ) :
    0 ≤ shiftCost20 m d t δ := by
  exact mul_nonneg (by positivity : 0 ≤ 6*δ) (tsum_nonneg fun k =>
    Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg fun _ _ => abs_nonneg _) _)

/-- The slope of each scalar divisor is the total internal coefficient. -/
theorem mode_shift20 (q : Mode (m+d)) (ξ : Frequency m) (ω : Frequency d) (s : ℝ) :
    mode q (Fin.append (scalarShift20 ξ s) ω) =
      mode q (Fin.append ξ ω) + ((∑ i : Fin m, q (Fin.castAdd d i) : ℤ) : ℝ)*s := by
  rw [mode_append20,mode_append20]
  simp only [mode,scalarShift20,mul_add,Finset.sum_add_distrib,
    Int.cast_sum,Finset.sum_mul]
  ring

/-- A single admissible shifted vector already forces the restricted bound. -/
theorem quant_shift_of_free20 {s : ℝ} (h : Free18 (Fin.append (scalarShift20 ξ s) ω) γ t) :
    QuantShift20 ξ ω γ t := by
  intro q hq hz
  have hb := h q hq
  rw [mode_shift20,hz,Int.cast_zero,zero_mul,add_zero] at hb
  exact hb

theorem shift_slab20 (h : QuantShift20 ξ ω γ t) (hle : δ ≤ γ)
    (q : Mode (m+d)) (hq : q ≠ 0) :
    volume {s : ℝ | |mode q (Fin.append (scalarShift20 ξ s) ω)| * length₁ q ^ t < 3*δ} ≤
      ENNReal.ofReal (6*δ * length₁ q ^ (-t)) := by
  let L := ∑ i : Fin m, q (Fin.castAdd d i)
  by_cases hz : L = 0
  · have hall (s : ℝ) : 3*δ ≤ |mode q (Fin.append (scalarShift20 ξ s) ω)| * length₁ q ^ t := by
      unfold L at hz
      rw [mode_shift20,hz,Int.cast_zero,zero_mul,add_zero]
      exact (by linarith only [hle] : 3*δ ≤ 3*γ).trans (h q hq hz)
    refine (measure_mono (t:=∅) (fun s hs => (not_lt_of_ge (hall s) hs).elim)).trans ?_
    rw [measure_empty]
    exact bot_le
  have h1 : 1 ≤ |(L:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hL := zero_lt_one.trans_le (length_one hq)
  have hp := Real.rpow_pos_of_pos hL t
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  intro s h₁ u h₂
  let f := fun r => mode q (Fin.append (scalarShift20 ξ r) ω)
  have bs : |f s| * length₁ q ^ t < 3*δ := h₁
  have bu : |f u| * length₁ q ^ t < 3*δ := h₂
  have hd : |s-u| ≤ |f s| + |f u| := by
    calc
      _ = 1 * |s-u| := (one_mul _).symm
      _ ≤ |(L:ℝ)| * |s-u| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |f s - f u| := by
        rw [← abs_mul]
        congr 1
        simp only [f,L,mode_shift20]
        ring
      _ ≤ _ := abs_sub _ _
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_right hd hp.le).trans ?_
  rw [add_mul]
  linarith only [bs,bu]

private theorem summable_shift20 {p : ℕ} (ht : (p:ℝ) < t) :
    Summable (fun q : Mode p => length₁ q ^ (-t)) := by
  cases p with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ p =>
    have hl := Resonance.lattice_summable (Nat.succ_pos p) (τ:=t-1) (by linarith)
    simpa only [sub_add_cancel] using hl

/-- The estimate holds on the whole real line, independently of the interval chosen. -/
theorem shift_loss20 (ht : (m:ℝ)+d < t) (h : QuantShift20 ξ ω γ t)
    (hδ : 0 < δ) (hle : δ ≤ γ) :
    volume {s : ℝ | ¬ Free18 (Fin.append (scalarShift20 ξ s) ω) δ t} ≤
      ENNReal.ofReal (shiftCost20 m d t δ) := by
  have hsum := summable_shift20 (show ((m+d:ℕ):ℝ) < t by push_cast; exact ht)
  let E (q : Mode (m+d)) :=
    {s : ℝ | q ≠ 0 ∧ |mode q (Fin.append (scalarShift20 ξ s) ω)| * length₁ q ^ t < 3*δ}
  have hsub : {s : ℝ | ¬ Free18 (Fin.append (scalarShift20 ξ s) ω) δ t} ⊆ ⋃ q, E q := by
    intro s hn
    change ¬ Free18 _ _ _ at hn
    unfold Free18 at hn
    push Not at hn
    obtain ⟨q,hh,hb⟩ := hn
    exact Set.mem_iUnion.mpr ⟨q,hh,hb⟩
  have hc : 0 ≤ 6*δ := by positivity
  rw [shiftCost20,ENNReal.ofReal_mul hc,ENNReal.ofReal_tsum_of_nonneg
    (fun k => Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg
      fun _ _ => abs_nonneg _) _) hsum,← ENNReal.tsum_mul_left]
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro q
  by_cases hn : q = 0
  · simp [E,hn]
  rw [← ENNReal.ofReal_mul hc]
  exact (measure_mono (fun _ hi => hi.2)).trans (shift_slab20 h hle q hn)

theorem shift_closed20 (ξ : Frequency m) (ω : Frequency d) (δ t : ℝ) :
    IsClosed {s : ℝ | Free18 (Fin.append (scalarShift20 ξ s) ω) δ t} := by
  simp only [Free18,Set.ofPred_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  have hc : Continuous (fun s => mode q (Fin.append (scalarShift20 ξ s) ω)) := by
    simp only [mode_shift20]
    exact continuous_const.add (continuous_const.mul continuous_id)
  exact isClosed_le continuous_const (hc.abs.mul continuous_const)

theorem large_shift20 (ht : (m:ℝ)+d < t) (h : QuantShift20 ξ ω γ t)
    (hδ : 0 < δ) (hle : δ ≤ γ) (a b : ℝ) :
    ∃ S : Set ℝ, S ⊆ Set.Icc a b ∧ IsCompact S ∧
      (∀ s ∈ S, Free18 (Fin.append (scalarShift20 ξ s) ω) δ t) ∧
      volume (Set.Icc a b \ S) ≤ ENNReal.ofReal (shiftCost20 m d t δ) ∧
      (shiftCost20 m d t δ < b-a → 0 < volume S) := by
  let S := {s ∈ Set.Icc a b | Free18 (Fin.append (scalarShift20 ξ s) ω) δ t}
  have hb : volume (Set.Icc a b \ S) ≤ ENNReal.ofReal (shiftCost20 m d t δ) := by
    refine (measure_mono ?_).trans (shift_loss20 ht h hδ hle)
    exact fun _ hy hgood => hy.2 ⟨hy.1,hgood⟩
  refine ⟨S,fun _ hy => hy.1,isCompact_Icc.inter_right (shift_closed20 ξ ω δ t),
    fun _ hy => hy.2,hb,?_⟩
  intro hcost
  have hlt : volume (Set.Icc a b \ S) < volume (Set.Icc a b) := by
    rw [Real.volume_Icc]
    exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      ((shiftCost20_nonneg m d t hδ.le).trans_lt hcost)).mpr hcost)
  have hsum : volume (Set.Icc a b) ≤ volume S + volume (Set.Icc a b \ S) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro I hi
    by_cases hy : I ∈ S
    · exact Or.inl hy
    exact Or.inr ⟨hi,hy⟩
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,zero_add] at hsum
  exact hlt.not_ge hsum

theorem delta_shift20 (m d : ℕ) (t : ℝ) (hg : 0 < γ) {ε : ℝ} (heps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ shiftCost20 m d t δ < ε := by
  let C := shiftCost20 m d t 1
  have hc : 0 ≤ C := shiftCost20_nonneg m d t zero_le_one
  have hp : 0 < C+1 := by positivity
  let δ := min γ (ε/(C+1))
  have hd : 0 < δ := lt_min hg (div_pos heps hp)
  have hb : δ * (C+1) ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  have he : shiftCost20 m d t δ = δ*C := by unfold C shiftCost20; ring
  exact ⟨δ,hd,min_le_left _ _,by rw [he]; linarith only [hb,hd]⟩

/-- At a fixed summable exponent, one quantitative shift exists in every
nondegenerate closed interval exactly when the fixed sublattice is Diophantine. -/
theorem quant_shift_interval_iff20 (ξ : Frequency m) (ω : Frequency d)
    (ht : (m:ℝ)+d < t) {a b : ℝ} (hab : a < b) :
    (∃ γ : ℝ, 0 < γ ∧ QuantShift20 ξ ω γ t) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∃ s ∈ Set.Icc a b, Free18 (Fin.append (scalarShift20 ξ s) ω) δ t := by
  constructor
  · rintro ⟨γ,hg,h⟩
    obtain ⟨δ,hδ,hle,hc⟩ := delta_shift20 m d t hg (sub_pos.mpr hab)
    obtain ⟨S,hS,_,hf,_,hv⟩ := large_shift20 ht h hδ hle a b
    obtain ⟨s,hs⟩ := nonempty_of_measure_ne_zero (hv hc).ne'
    exact ⟨δ,hδ,s,hS hs,hf s hs⟩
  · rintro ⟨δ,hδ,s,_,hf⟩
    exact ⟨δ,hδ,quant_shift_of_free20 hf⟩

theorem quant_shift_iff20 (ξ : Frequency m) (ω : Frequency d) (ht : (m:ℝ)+d < t) :
    (∃ γ : ℝ, 0 < γ ∧ QuantShift20 ξ ω γ t) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∃ s ∈ Set.Icc (1:ℝ) 2, Free18 (Fin.append (scalarShift20 ξ s) ω) δ t :=
  quant_shift_interval_iff20 ξ ω ht (by norm_num)

theorem ae_shift20 (ht : (m:ℝ)+d < t) (h : QuantShift20 ξ ω γ t) (hg : 0 < γ) :
    ∀ᵐ s : ℝ ∂volume, ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ Free18 (Fin.append (scalarShift20 ξ s) ω) δ t := by
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add ?_)
  intro ε hε _
  obtain ⟨δ,hδ,hle,hc⟩ := delta_shift20 m d t hg (show 0 < (ε:ℝ) by exact_mod_cast hε)
  rw [zero_add,← ENNReal.ofReal_coe_nnreal]
  refine (measure_mono ?_).trans ((shift_loss20 ht h hδ hle).trans
    (ENNReal.ofReal_le_ofReal hc.le))
  exact fun _ hn hf => hn ⟨δ,hδ,hle,hf⟩

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Radial -/
section

/-! Exact criterion on the original scalar equation. The law is fixed
as f(e)=e, and the total mass parameter is realized with equal radii. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

open MeasureTheory
def equalRadii20 (n : ℕ) (s : ℝ) : Frequency (n+1) :=
  fun _ => Real.sqrt (s / ((n:ℝ)+1))

theorem equalRadii20_mass (n : ℕ) {s : ℝ} (hs : 0 < s) :
    energy19 (equalRadii20 n s) = s := by
  simp only [energy19,equalRadii20,Real.sq_sqrt (by positivity : 0 ≤ s/((n:ℝ)+1)),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

def RadialSlice20 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (ξ : Frequency (m+1)) (r δ t : ℝ) :=
  ∃ J : Set ℝ, J ⊆ Set.Icc (1:ℝ) 2 ∧ IsCompact J ∧ 0 < volume J ∧
    volume (Set.Icc (1:ℝ) 2 \ J) ≤ ENNReal.ofReal (shiftCost20 (m+1) d t δ) ∧
    ∀ s ∈ J, Free18 (Fin.append (scalarShift20 ξ s) ω) δ t ∧
      ∃ Z, Analytic19 Z r ∧ Torus19 ω a P id (equalRadii20 m s) (scalarShift20 ξ s) Z

theorem Supports19.scalar20 {i : Fin (m+1) → ℕ}
    (h : Supports19 ω a P B r i) {t : ℝ} (ht : ((m+1:ℕ):ℝ)+d < t) :
    ∃ l : Fin (m+1) → ℕ, let ξ := fun j => -edgeList18 (-B) (l j) - a (i j)
    (∃ γ : ℝ, 0 < γ ∧ QuantShift20 ξ ω γ t) ↔
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ shiftCost20 (m+1) d t δ < ε ∧
      RadialSlice20 ω a P ξ r δ t) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l,?_⟩
  intro ξ
  constructor
  · rintro ⟨γ,hg,hq⟩ ε hε
    obtain ⟨δ,hd,hle,hc⟩ := delta_shift20 (m+1) d t hg (lt_min hε zero_lt_one)
    obtain ⟨hε',h1⟩ := lt_min_iff.mp hc
    obtain ⟨J,hJ,hcJ,hf,hb,hp⟩ := large_shift20 ht hq hd hle 1 2
    refine ⟨δ,hd,hε',J,hJ,hcJ,hp (by linarith),hb,fun s hs => ⟨hf s hs,?_⟩⟩
    have hpos := zero_lt_one.trans_le (hJ hs).1
    obtain ⟨Z,hZ,hT⟩ := hl (equalRadii20 m s) (fun _ => Real.sqrt_pos.mpr (by positivity))
    refine ⟨Z,hZ,?_⟩
    have hz := hT id continuous_id
    rw [equalRadii20_mass m hpos] at hz
    exact hz
  intro H
  obtain ⟨δ,hd,_,J,_,_,hp,_,hf⟩ := H 1 zero_lt_one
  obtain ⟨s,hs⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact ⟨δ,hd,quant_shift_of_free20 (hf s hs).1⟩

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Result -/
section

/-! From the original KAM data to a common external set and compact
joint sets for every finite number of internal angles. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

open MeasureTheory
open scoped ENNReal
variable {n : ℕ} {s γ t δ σ : ℝ}
variable {f : Frequency (n+1) → Frequency (n+1)}
variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ τ M b L : ℝ}

variable {ε : ℝ}

theorem Atlas20.all_dimensions (h : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (hd : (d:ℝ)+1 < s) (hs : 0 < σ) (hf : Twist20 f σ)
    (he : 0 < ε) (he' : ε < 1) :
    Joint20 S A φ F D G ρ M γ (s+n) f ε := by
  exact h.joint (by push_cast; linarith) (by simp) hs hf he he'

theorem Atlas20.matrix (h : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (hd : (d:ℝ)+1 < s) {W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hW : W.det ≠ 0)
    (he : 0 < ε) (he' : ε < 1) :
    Joint20 S A φ F D G ρ M γ (s+n) (mix20 W) ε := by
  obtain ⟨hs,ht⟩ := twist20_of_det_ne_zero hW
  exact h.all_dimensions hd hs ht he he'

/-- The total parameter loss includes the outer linear exclusions. -/
theorem product_total20 {Ω : Set (Frequency d)} {J : Set (Frequency d × Frequency m)}
    {C : ℝ} (hS : Large Ω S C)
    (hl : volume ((S ×ˢ cube20 m) \ J) ≤ volume S * ENNReal.ofReal ε) :
    volume ((Ω ×ˢ cube20 m) \ J) ≤ ENNReal.ofReal C + volume S * ENNReal.ofReal ε := by
  have hsub : ((Ω ×ˢ cube20 m) \ J) ⊆ ((Ω \ S) ×ˢ cube20 m) ∪ ((S ×ˢ cube20 m) \ J) := by
    intro p hp
    by_cases hx : p.1 ∈ S
    · exact Or.inr ⟨⟨hx,hp.1.2⟩,hp.2⟩
    exact Or.inl ⟨⟨hp.1.1,hx⟩,hp.1.2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ hl))
  rw [Measure.volume_eq_prod,Measure.prod_prod,volume_cube20,mul_one]
  exact hS.loss

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

/-- A common base and reduction for every finite internal dimension. -/
theorem twisted_kam20 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ B T Q, Atlas20 S A₀ φ F₀ B T Q ρ γ τ M (5*γ^2/512) (γ/128) (uniform19 ρ τ) s ∧
        ∀ n : ℕ, ∀ σ : ℝ, 0 < σ → ∀ f : Frequency (n+1) → Frequency (n+1),
          Twist20 f σ → ∀ ε : ℝ, 0 < ε → ε < 1 →
            Joint20 S A₀ φ F₀ B T ρ M γ (s+n) f ε := by
  obtain ⟨S,hS,B,T,Q,H⟩ := radial_kam19 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  have J := H.atlas hS.compact hS.positive hg
    (fun x hx y hy => h.slow x (hS.sub hx) y (hS.sub hy))
    (fun _ hx => (h.distinct (hS.sub hx)).no_collision)
    (fun x hx => ⟨(h.input x (hS.sub hx)).1,(h.input x (hS.sub hx)).2.1⟩)
  exact ⟨S,hS,B,T,Q,J,fun _ _ hσ _ hf _ => J.all_dimensions
    (by push_cast; linarith) hσ hf⟩

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Example -/
section

/-! A closed test of the joint theorem and the physical dynamics.
The same set works for all ordered pairs of distinct occupied levels. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped InnerProductSpace

def amplitude20 := maxAmplitude18 1 (maxGamma 4) (13*4)
def levels20 (i : ℕ) := ((i:ℝ)+1)^3
def sizes20 := levels20 ∘ repeats18
def drive20 := synth (forcing amplitude20)

def Model20 (ω : Frequency 2) (i : Fin 2 → ℕ) (J : Set (Frequency 2 × Frequency 2)) :=
  ∃ (E : Frequency 2 → Fin 2 → V) (ξ : Frequency 2) (δ : ℝ),
    0 < δ ∧ (∀ j, |ξ j + sizes20 (i j)| ≤ 4 * mass 1 amplitude20) ∧
    Modes20 ω sizes20 drive20 E ξ (1/2) ∧
    (∀ b u, HasFDerivAt (fun x => energy20 pair20 (E b) x + ∑ j, amps20 (E b) x j ^ 4 / 8)
      (innerSL ℝ ((-Complex.I) • force20 (E b) cubicPair20 u)) u) ∧
    ∃ Φ, TorusFlow20 ω sizes20 drive20 E cubicPair20 Φ ∧
      (∀ t p, ‖(Φ t p).2‖ = ‖p.2‖) ∧
      ∀ I, (ω,I) ∈ J → Free18 (Fin.append (ξ + cubicPair20 I) ω) δ 5 ∧
        ∃ Z, Shell20 ω sizes20 drive20 E ξ (radii20 I) (1/2) Z ∧
          ∀ t p q, Φ t (p,Z p q) =
            (rotate19 ω p t,Z (rotate19 ω p t) (rotate19 (ξ+cubicPair20 I) q t))

theorem cubic_four_torus20 :
    0 < amplitude20 ∧
    (∀ i, Set.Infinite {j | sizes20 j = levels20 i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (drive20 (lift θ))).toLinearMap)) ∧
    ∃ S : Set (Frequency 2), S ⊆ box ∧ IsCompact S ∧ 0 < volume S ∧
    (∀ ω ∈ S, ∀ b : Frequency 2, ∀ T : ℝ, T ≠ 0 →
      ¬ Function.Periodic (fun t : ℝ => drive20 (lift (b+t • ω))) T) ∧
    ∃ J : Set (Frequency 2 × Frequency 2), J ⊆ S ×ˢ cube20 2 ∧ IsCompact J ∧ 0 < volume J ∧
      volume ((S ×ˢ cube20 2) \ J) ≤ volume S * ENNReal.ofReal (1/100) ∧
      (∀ ω ∈ S, volume (cube20 2 \ Prod.mk ω ⁻¹' J) ≤ ENNReal.ofReal (1/100)) ∧
      ∀ ω ∈ S, ∀ i : Fin 2 → ℕ, Function.Injective (repeats18 ∘ i) → Model20 ω i J := by
  have hg := maxGamma_pos 4
  have he : 0 < amplitude20 := maxAmplitude18_pos zero_lt_one hg (13*4)
  obtain ⟨hi,hr,S,hS,haper,B,T,Q,h,_⟩ :=
    model19 (a:=levels20) Growth19.cubes (by norm_num : (3:ℝ) < 4) hg le_rfl
      zero_lt_one he le_rfl
  have ha : Function.Injective levels20 := by
    intro i j hij
    by_contra hne
    have hh : ((max i j : ℕ) : ℝ) + 1 ≤ |levels20 i - levels20 j| := Growth19.cubes i j hne
    rw [hij,sub_self,abs_zero] at hh
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (max i j)]
  obtain ⟨hw,ha',_⟩ := small 1 he
  have H := h.atlas hS.compact hS.positive hg
    (fun _ _ _ _ _ => by rw [sub_self,abs_zero]; positivity)
    (fun _ _ => ha) (fun _ _ => ⟨hw,ha'⟩)
  obtain ⟨δ,J,hd,hJ,hc,hp,hl,hfib,hgood⟩ := H.joint (t:=5)
    (by norm_num) (by norm_num) zero_lt_one cubicPair20_twist
    (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  refine ⟨he,hi,hr,S,hS.sub,hS.compact,hS.positive,fun x hx => (haper x hx).2,
    J,hJ,hc,hp,hl,hfib,?_⟩
  intro ω hω i hi'
  obtain ⟨v,l,hs,hg'⟩ := hgood ω hω i hi'
  obtain ⟨Φ,hΦ⟩ := hs.2.torus_synth cubicPair20_twist.continuous (h.family.flow ω hω)
  refine ⟨_,_,δ (i,l),(hd _).1,fun j => (hs.1 j).2.2.2,hs.2,
    fun b => cubicPair20_hamilton _,Φ,hΦ,hΦ.norm hs.2 cubicPair20_twist.continuous,?_⟩
  intro I hI
  obtain ⟨hF,heq,Z,hZ⟩ := hg' I hI
  refine ⟨hF,Z,hZ,fun t p q => ?_⟩
  have e := hZ.transport hΦ cubicPair20_twist.continuous t p q
  rw [heq] at e
  exact e

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFixed.Field -/
section

/-! A fixed number of full Hilbert space components. The nonlinear law
is specified before any KAM transformation or spectral selection. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

abbrev Bank21 (m : ℕ) := Fin m → V

def mass21 (x : Bank21 m) : Frequency m := fun j => ‖x j‖^2

def spin21 (f : Frequency m → Frequency m) (x : Bank21 m) : Bank21 m :=
  fun j => symbol (f (mass21 x) j) • x j

def Physical21 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (b : Frequency d) (N : Bank21 m → Bank21 m) (u : ℝ → Bank21 m) : Prop :=
  Continuous u ∧ ∀ t j i, HasDerivAt (fun s => u s j i)
    (mv (P (path ω (lift b) t)) (u t j) i - symbol (a i) * u t j i + N (u t) j i) t

structure Flow21 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (N : Bank21 m → Bank21 m)
    (Φ : ℝ → (Angles19 d × Bank21 m) ≃ₜ (Angles19 d × Bank21 m)) : Prop where
  joint : Continuous (fun p : ℝ × Angles19 d × Bank21 m => Φ p.1 p.2)
  zero : ∀ p, Φ 0 p = p
  add : ∀ s t p, Φ t (Φ s p) = Φ (s+t) p
  inverse : ∀ t, (Φ t).symm = Φ (-t)
  base : ∀ t p, (Φ t p).1 = rotate19 ω p.1 t
  solves : ∀ b x, Physical21 ω a P b N (fun t => (Φ t (baseCircle19 b,x)).2)
  unique : ∀ b x u, Physical21 ω a P b N u → u 0 = x →
    u = fun t => (Φ t (baseCircle19 b,x)).2

def coupled21 (f : Frequency 2 → Frequency 2) (x : Bank21 2) : Bank21 2 :=
  let y : Bank21 2 := ![x 0 + x 1, x 0 - x 1]
  let z := spin21 f y
  ![(2:ℂ)⁻¹ • (z 0 + z 1), (2:ℂ)⁻¹ • (z 0 - z 1)]

def law21 : Frequency 2 → Frequency 2 :=
  mix20 (fun i j => if i = j then (if i = 0 then 2 else 3) else 1)

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Evolution -/
section

/-! Whole-component angular velocities can depend on all component masses.
The dynamics are specified on the original Hilbert spaces. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {f : Frequency m → Frequency m} {u v w : ℝ → Bank21 m}
variable {x : Bank21 m} {N : Bank21 m → Bank21 m}


theorem mass21_continuous (m : ℕ) : Continuous (@mass21 m) :=
  continuous_pi fun j => (continuous_apply j).norm.pow 2

theorem Physical21.shift (hu : Physical21 ω a P b N u) (s : ℝ) :
    Physical21 ω a P (b+s • ω) N (fun t => u (s+t)) := by
  refine ⟨hu.1.comp (continuous_const.add continuous_id),fun t j i => ?_⟩
  have hd := (hu.2 (s+t) j i).scomp t ((hasDerivAt_id' t).const_add s)
  simpa only [Function.comp_def,path_add,path_eq20,add_smul,add_assoc,one_smul] using hd

/-- Only the evaluation at the constant vector of masses enters the solution formula. -/
theorem Physical21.of_linear (hw : ∀ j, IsTrajectory ω a P (lift b) (fun s => w s j))
    (hn : ∀ t, mass21 (w t) = mass21 x) (f : Frequency m → Frequency m) :
    Physical21 ω a P b (spin21 f)
      (fun t j => Complex.exp (symbol (f (mass21 x) j * t)) • w t j) := by
  let U := fun t j => Complex.exp (symbol (f (mass21 x) j * t)) • w t j
  have hm (t : ℝ) : mass21 (U t) = mass21 x := by
    rw [← hn t]
    funext j
    simp only [mass21,U,spin19_norm]
  have hj (j : Fin m) : IsSpin19 ω a P (lift b) (fun _ => f (mass21 x) j)
      (fun t => U t j) := by
    refine spin19_forward (x:=x j) (hw j) ?_ (fun _ => f (mass21 x) j)
    intro t
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (congrFun (hn t) j)
  refine ⟨continuous_pi fun j => (hj j).1,?_⟩
  change ∀ t j i, HasDerivAt (fun s => U s j i)
    (mv (P (path ω (lift b) t)) (U t j) i - symbol (a i) * U t j i + spin21 f (U t) j i) t
  intro t j i
  rw [spin21,hm]
  exact (hj j).2 t i

/-- Removing the accumulated phase works before any conservation law is known. -/
theorem Physical21.undo (hu : Physical21 ω a P b (spin21 f) u) (hf : Continuous f)
    (j : Fin m) : IsTrajectory ω a P (lift b) (fun t =>
      Complex.exp (symbol (-(∫ s in (0:ℝ)..t, f (mass21 (u s)) j))) • u t j) := by
  have hc : Continuous (fun t => f (mass21 (u t)) j) :=
    (continuous_apply j).comp (hf.comp ((mass21_continuous _).comp hu.1))
  let g := fun t => -(∫ s in (0:ℝ)..t, f (mass21 (u s)) j)
  have hd (t : ℝ) : HasDerivAt g (-(f (mass21 (u t)) j)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg
  have he (t : ℝ) : HasDerivAt (fun s => Complex.exp (symbol (g s)))
      (Complex.exp (symbol (g t)) * symbol (-(f (mass21 (u t)) j))) t :=
    ((hd t).ofReal_comp.const_mul Complex.I).cexp
  refine ⟨(continuous_iff_continuousAt.mpr fun t => (he t).continuousAt).smul
    ((continuous_apply j).comp hu.1),fun t i => ?_⟩
  have hh := (he t).mul (hu.2 t j i)
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  convert! hh using 1
  simp only [spin21,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,g,symbol,Complex.ofReal_neg]
  ring

theorem BlockFlow.linear_norm21 (h : BlockFlow ω a P B T r c)
    {z : ℝ → V} (hz : IsTrajectory ω a P (lift b) z) (t : ℝ) :
    ‖z t‖ = ‖z 0‖ := by
  obtain ⟨y,_,_,_,hn,hu⟩ := h.real_dynamics b (z 0)
  exact (congrArg norm (congrFun (hu _ hz rfl) t)).trans (hn t)

theorem Physical21.conserved (hu : Physical21 ω a P b (spin21 f) u)
    (h : BlockFlow ω a P B T r c) (hf : Continuous f) (t : ℝ) :
    mass21 (u t) = mass21 (u 0) := by
  funext j
  have he := h.linear_norm21 (hu.undo hf j) t
  simp only [spin19_norm] at he
  exact congrArg (fun s : ℝ => s^2) he

theorem Physical21.unique (hu : Physical21 ω a P b (spin21 f) u)
    (hv : Physical21 ω a P b (spin21 f) v) (h : BlockFlow ω a P B T r c)
    (hf : Continuous f) (h0 : u 0 = v 0) : u = v := by
  funext t j
  obtain ⟨y,_,_,_,_,_,huniq⟩ := h.spin19 (f:=fun _ => f (mass21 (u 0)) j)
    continuous_const b (u 0 j)
  have spin {w : ℝ → Bank21 m} (hw : Physical21 ω a P b (spin21 f) w) (e : w 0 = u 0) :
      IsSpin19 ω a P (lift b) (fun _ => f (mass21 (u 0)) j) (fun s => w s j) := by
    refine ⟨(continuous_apply j).comp hw.1,fun s i => ?_⟩
    have hd := hw.2 s j i
    rw [spin21,hw.conserved h hf s,e] at hd
    exact hd
  exact congrFun ((huniq _ (spin hu rfl) rfl).trans
    (huniq _ (spin hv h0.symm) (congrFun h0.symm j)).symm) t

end KAMDrift.MatrixNF


end
end

/- KAMFixed.Flow -/
section

/-! The spin dynamics on the full product of circles and Hilbert spaces,
for fixed nonlinearities and arbitrary initial data, on and off the tori. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {f : Frequency m → Frequency m} {u v w : ℝ → Bank21 m}
variable {x : Bank21 m} {N : Bank21 m → Bank21 m}


theorem Physical21.periodic {F : MatrixData d}
    (k : Mode d) (hu : Physical21 ω a (synth F)
      (b + fun j => 2*Real.pi*(k j : ℝ)) N u) :
    Physical21 ω a (synth F) b N u := by
  let δ : Frequency d := fun j => 2*Real.pi*(k j : ℝ)
  have eq (s : ℝ) : b+δ+s • ω = b+s • ω+δ := add_right_comm ..
  have hp (y : Frequency d) : synth F (lift (y+δ)) = synth F (lift y) := by
    have he : lift (y+δ) = lift y + lift δ := by funext j; simp [lift]
    rw [he]
    exact synth_period_shift _ _ _
  change Physical21 ω a (synth F) (b+δ) N u at hu
  simpa only [Physical21,path_eq20,eq,hp] using hu

/-- A general way to convert joint continuous dependence and uniqueness
on the lifted phase space to a topological flow on the physical space. -/
theorem quotient_flow21 {F : MatrixData d} {U : Frequency d → Bank21 m → ℝ → Bank21 m}
    (hc : Continuous (fun p : Frequency d × ℝ × Bank21 m => U p.1 p.2.2 p.2.1))
    (hsol : ∀ b x, Physical21 ω a (synth F) b N (U b x))
    (h0 : ∀ b x, U b x 0 = x)
    (huniq : ∀ b x u, Physical21 ω a (synth F) b N u → u 0 = x → u = U b x) :
    ∃ Φ, Flow21 ω a (synth F) N Φ ∧
      ∀ t b x, Φ t (baseCircle19 b,x) = (baseCircle19 (b+t • ω),U b x t) := by
  have hs (b x) (s t : ℝ) : U (b+s • ω) (U b x s) t = U b x (s+t) :=
    congrFun (huniq _ _ _ ((hsol b x).shift s) (by rw [add_zero])).symm t
  let arg := Function.surjInv (baseCircle19_surj d)
  let L := fun (t : ℝ) (p : Angles19 d × Bank21 m) => (rotate19 ω p.1 t,U (arg p.1) p.2 t)
  have liftL (t : ℝ) (b : Frequency d) (x : Bank21 m) :
      L t (baseCircle19 b,x) = (baseCircle19 (b+t • ω),U b x t) := by
    have ha : baseCircle19 (arg (baseCircle19 b)) = baseCircle19 b :=
      Function.surjInv_eq (baseCircle19_surj d) _
    obtain ⟨k,hk⟩ := baseCircle19_fibre ha
    change (rotate19 ω (baseCircle19 b) t,U (arg (baseCircle19 b)) x t) = _
    rw [rotate_base20,hk]
    exact Prod.ext rfl (congrFun (huniq _ _ _ ((hsol _ x).periodic k) (h0 _ _)) t)
  have joint : Continuous (fun p : ℝ × Angles19 d × Bank21 m => L p.1 p.2) := by
    have hq : IsOpenQuotientMap
        (Prod.map (id : ℝ → ℝ) (Prod.map (@baseCircle19 d) (id : Bank21 m → Bank21 m))) :=
      IsOpenQuotientMap.id.prodMap ((baseCircle19_quotient d).prodMap IsOpenQuotientMap.id)
    apply hq.continuous_comp_iff.mp
    change Continuous (fun p : ℝ × Frequency d × Bank21 m => L p.1 (baseCircle19 p.2.1,p.2.2))
    simp_rw [liftL]
    exact ((baseCircle19_quotient d).continuous.comp
      (continuous_snd.fst.add (continuous_fst.smul continuous_const))).prodMk
        (hc.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)))
  have zero (p : Angles19 d × Bank21 m) : L 0 p = p := by
    rcases p with ⟨q,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d q
    rw [liftL,zero_smul,add_zero,h0]
  have add (s t : ℝ) (p : Angles19 d × Bank21 m) : L t (L s p) = L (s+t) p := by
    rcases p with ⟨q,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d q
    rw [liftL,liftL,liftL,hs,add_smul,add_assoc]
  let Φ : ℝ → (Angles19 d × Bank21 m) ≃ₜ (Angles19 d × Bank21 m) := fun t =>
    { toFun := L t
      invFun := L (-t)
      left_inv := fun p => by rw [add,add_neg_cancel,zero]
      right_inv := fun p => by rw [add,neg_add_cancel,zero]
      continuous_toFun := joint.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := joint.comp (continuous_const.prodMk continuous_id) }
  refine ⟨Φ,⟨joint,zero,add,fun _ => Homeomorph.ext fun _ => rfl,fun _ _ => rfl,?_,?_⟩,liftL⟩
  · intro b x
    change Physical21 _ _ _ _ _ (fun t => (L t (baseCircle19 b,x)).2)
    simp only [liftL]
    exact hsol b x
  · intro b x u hu he
    funext t
    change u t = (L t (baseCircle19 b,x)).2
    rw [liftL,huniq b x u hu he]

/-- Existence of a single continuous flow, covering every initial state and phase. -/
theorem BlockFlow.spin_flow21 {F : MatrixData d} (h : BlockFlow ω a (synth F) B T r c)
    (hf : Continuous f) :
    ∃ Φ, Flow21 ω a (synth F) (spin21 f) Φ ∧ ∀ t p, mass21 (Φ t p).2 = mass21 p.2 := by
  obtain ⟨W,hW,hc⟩ := h.joint_linear20
  let U := fun (b : Frequency d) (x : Bank21 m) (t : ℝ) (j : Fin m) =>
    Complex.exp (symbol (f (mass21 x) j * t)) • W b (x j) t
  have hcU : Continuous (fun p : Frequency d × ℝ × Bank21 m => U p.1 p.2.2 p.2.1) := by
    refine continuous_pi fun j => ?_
    have h1 : Continuous (fun p : Frequency d × ℝ × Bank21 m => W p.1 (p.2.2 j) p.2.1) :=
      hc.comp (continuous_fst.prodMk
        (continuous_snd.fst.prodMk ((continuous_apply j).comp continuous_snd.snd)))
    have h2 : Continuous (fun x => f (mass21 x) j) :=
      (continuous_apply j).comp (hf.comp (mass21_continuous m))
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((h2.comp continuous_snd.snd).mul continuous_snd.fst)))).smul h1
  have hU (b : Frequency d) (x : Bank21 m) : Physical21 ω a (synth F) b (spin21 f) (U b x) := by
    refine Physical21.of_linear (w := fun s j => W b (x j) s) (fun j => (hW b (x j)).1) ?_ f
    intro t
    funext j
    simp only [mass21,h.linear_norm21 (hW b (x j)).1 t,(hW b (x j)).2]
  have h0 (b : Frequency d) (x : Bank21 m) : U b x 0 = x := by
    funext j
    simp [U,symbol,(hW b (x j)).2]
  obtain ⟨Φ,hΦ,_⟩ := quotient_flow21 hcU hU h0
    (fun b x u hu e => hu.unique (hU b x) h hf (e.trans (h0 b x).symm))
  refine ⟨Φ,hΦ,?_⟩
  rintro t ⟨q,x⟩
  obtain ⟨b,rfl⟩ := baseCircle19_surj d q
  simpa only [hΦ.zero] using (hΦ.solves b x).conserved h hf t

variable {Φ : ℝ → (Angles19 d × Bank21 m) ≃ₜ (Angles19 d × Bank21 m)}

/-- Representation against any choice of the linear orbits of the initial components. -/
theorem Flow21.from_linear (H : Flow21 ω a P (spin21 f) Φ)
    (h : BlockFlow ω a P B T r c)
    (hw : ∀ j, IsTrajectory ω a P (lift b) (fun s => w s j)) (he : w 0 = x)
    (t : ℝ) (j : Fin m) :
    (Φ t (baseCircle19 b,x)).2 j =
      Complex.exp (symbol (f (mass21 x) j * t)) • w t j := by
  have hn (s : ℝ) : mass21 (w s) = mass21 x := by
    funext k
    simp only [mass21,h.linear_norm21 (hw k) s,he]
  have h0 : (fun k => Complex.exp (symbol (f (mass21 x) k * 0)) • w 0 k) = x := by
    funext k
    simp [symbol,he]
  exact congrFun (congrFun (H.unique b x _ (Physical21.of_linear hw hn f) h0).symm t) j

end KAMDrift.MatrixNF


end
end

/- KAMFixed.Chart -/
section

/-! Each full Hilbert component carries one circle. The choices are
allowed to coincide in the underlying linear problem. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {Φ : ℝ → (Angles19 d × Bank21 m) ≃ₜ (Angles19 d × Bank21 m)}
variable {f : Frequency m → Frequency m} {ξ R I : Frequency m} {v : Fin m → V}

def analytic21 (Z : Angles19 d → Angles19 m → Bank21 m) (r : ℝ) : Prop :=
  ∃ H : Point d × Point m → Bank21 m, DifferentiableOn ℂ H (strip d r ×ˢ Set.univ) ∧
    ∀ b q, H (lift b,lift q) = Z (baseCircle19 b) (baseCircle19 q)

structure Torus21 (Φ : ℝ → (Angles19 d × Bank21 m) ≃ₜ (Angles19 d × Bank21 m))
    (ω : Frequency d) (ν : Frequency m) (r : ℝ)
    (Z : Angles19 d → Angles19 m → Bank21 m) : Prop where
  embedding : IsClosedEmbedding (fun p : Angles19 d × Angles19 m => (p.1,Z p.1 p.2))
  analytic : analytic21 Z r
  rotate : ∀ t p q, Φ t (p,Z p q) = (rotate19 ω p t,Z (rotate19 ω p t) (rotate19 ν q t))

variable {Z : Angles19 d → Angles19 m → Bank21 m}

theorem Torus21.conjugacy (H : Torus21 Φ ω ξ r Z) :
    ∃ e : (Angles19 d × Angles19 m) ≃ₜ
        ↥(Set.range (fun p : Angles19 d × Angles19 m => (p.1,Z p.1 p.2))),
      (∀ p, (e p).1 = (p.1,Z p.1 p.2)) ∧
      ∀ t p, Φ t (e p).1 = (e (rotate19 ω p.1 t,rotate19 ξ p.2 t)).1 := by
  exact ⟨H.embedding.isEmbedding.toHomeomorph,fun _ => rfl,
    fun t p => H.rotate t p.1 p.2⟩

theorem Torus21.invariant {N : Bank21 m → Bank21 m} (H : Torus21 Φ ω ξ r Z)
    (h : Flow21 ω a P N Φ) (t : ℝ) :
    let A := Set.range (fun p : Angles19 d × Angles19 m => (p.1,Z p.1 p.2))
    Φ t '' A = A := by
  intro A
  have hm (s : ℝ) : Set.MapsTo (Φ s) A A := by
    rintro _ ⟨⟨p,q⟩,rfl⟩
    exact ⟨(rotate19 ω p s,rotate19 ξ q s),(H.rotate s p q).symm⟩
  refine Set.Subset.antisymm (hm t).image_subset fun x hx => ?_
  exact ⟨Φ (-t) x,hm (-t) hx,by rw [h.add,neg_add_cancel,h.zero]⟩

def state21 (T : Point d → V →L[ℂ] V) (v : Fin m → V) (R : Frequency m)
    (b : Frequency d) (q : Angles19 m) : Bank21 m :=
  fun j => amplitudes19 R q j • T (lift b) (v j)

theorem BlockFlow.state_mass21 (h : BlockFlow ω a P B T r c)
    (hv : ∀ j, ‖v j‖ = 1) (R : Frequency m) (b : Frequency d) (q : Angles19 m) :
    mass21 (state21 T v R b q) = actions20 R := by
  funext j
  simp only [state21,mass21,norm_smul,h.unitary,hv,amplitudes19,norm_mul,
    Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,actions20]

theorem BlockFlow.state_chart21 (h : BlockFlow ω a P B T r c)
    (hv : ∀ j, ‖v j‖ = 1) (hr : ∀ j, 0 < R j) :
    ∃ Z : Angles19 d → Angles19 m → Bank21 m,
      (∀ b q, Z (baseCircle19 b) q = state21 T v R b q) ∧
      IsClosedEmbedding (fun p : Angles19 d × Angles19 m => (p.1,Z p.1 p.2)) ∧
      analytic21 Z r := by
  obtain ⟨U,hU,hθ⟩ := h.descend19
  let Z := fun p q j => amplitudes19 R q j • U p (v j)
  have hz (b q) : Z (baseCircle19 b) q = state21 T v R b q := by
    unfold Z state21
    rw [hθ]
  refine ⟨Z,hz,?_,?_⟩
  · have hc : Continuous (fun p : Angles19 d × Angles19 m => (p.1,Z p.1 p.2)) := by
      refine continuous_fst.prodMk (continuous_pi fun j => ?_)
      have hq : Continuous (fun q : Angles19 m => (q j : ℂ)) := by fun_prop
      exact ((continuous_const (y:=(R j:ℂ))).mul (hq.comp continuous_snd)).smul
        ((hU.comp continuous_fst).clm_apply (continuous_const (y:=v j)))
    apply hc.isClosedEmbedding
    rintro ⟨b,q⟩ ⟨b',q'⟩ he
    change (b,Z b q) = (b',Z b' q') at he
    obtain ⟨rfl,hz'⟩ := Prod.mk.inj he
    obtain ⟨θ,rfl⟩ := baseCircle19_surj d b
    rw [hz,hz] at hz'
    have eq : q = q' := by
      funext j
      have hn : T (lift θ) (v j) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [h.unitary,hv]; exact one_ne_zero)
      exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr j).ne')
        (smul_left_injective ℂ hn (congrFun hz' j)))
    rw [eq]
  refine ⟨fun p j => ((R j : ℂ) * Complex.exp (p.2 j * Complex.I)) • T p.1 (v j),
    differentiableOn_pi.mpr fun j => ?_,fun b q => ?_⟩
  · have hd : Differentiable ℂ (fun p : Point d × Point m =>
        (R j:ℂ) * Complex.exp (p.2 j * Complex.I)) := by fun_prop
    exact hd.differentiableOn.smul ((h.hol.comp differentiable_fst.differentiableOn
      (fun _ hp => hp.1)).clm_apply (differentiableOn_const _))
  · rw [hz]
    rfl

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Mix -/
section

/-! A prescribed, phase-independent change of component coordinates on
the full space. Both directions preserve the coordinate solution concept. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace

def merge21 (x : Bank21 2) : Bank21 2 :=
  ![x 0 + x 1, x 0 - x 1]

def split21 (x : Bank21 2) : Bank21 2 :=
  ![(2:ℂ)⁻¹ • (x 0+x 1), (2:ℂ)⁻¹ • (x 0-x 1)]

theorem merge21_split21 (x : Bank21 2) : merge21 (split21 x) = x := by
  funext j
  apply lp.ext
  funext i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> simp only [merge21,split21,
    Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;> ring

theorem split21_merge21 (x : Bank21 2) : split21 (merge21 x) = x := by
  funext j
  apply lp.ext
  funext i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> simp only [merge21,split21,
    Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;> ring

theorem hol_merge21 : Differentiable ℂ merge21 := by
  refine differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [merge21] <;> fun_prop

theorem hol_split21 : Differentiable ℂ split21 := by
  refine differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [split21] <;> fun_prop

theorem continuous_merge21 : Continuous merge21 := hol_merge21.continuous

theorem continuous_split21 : Continuous split21 := hol_split21.continuous

def mixHomeo21 : Bank21 2 ≃ₜ Bank21 2 where
  toFun := merge21
  invFun := split21
  left_inv := split21_merge21
  right_inv := merge21_split21
  continuous_toFun := continuous_merge21
  continuous_invFun := continuous_split21

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {f : Frequency 2 → Frequency 2} {u : ℝ → Bank21 2}
  {Φ : ℝ → (Angles19 d × Bank21 2) ≃ₜ (Angles19 d × Bank21 2)}

theorem merge21_coupled21 (f : Frequency 2 → Frequency 2) (x : Bank21 2) :
    merge21 (coupled21 f x) = spin21 f (merge21 x) :=
  merge21_split21 _

theorem coupled21_split21 (f : Frequency 2 → Frequency 2) (x : Bank21 2) :
    coupled21 f (split21 x) = split21 (spin21 f x) := by
  change split21 (spin21 f (merge21 (split21 x))) = _
  rw [merge21_split21]

theorem Physical21.merge (h : Physical21 ω a P b (coupled21 f) u) :
    Physical21 ω a P b (spin21 f) (fun t => merge21 (u t)) := by
  refine ⟨continuous_merge21.comp h.1,fun t j i => ?_⟩
  rw [← merge21_coupled21]
  fin_cases j
  · simp [merge21]
    convert! (h.2 t 0 i).add (h.2 t 1 i) using 1
    ring
  · simp [merge21]
    convert! (h.2 t 0 i).sub (h.2 t 1 i) using 1
    ring

theorem Physical21.split (h : Physical21 ω a P b (spin21 f) u) :
    Physical21 ω a P b (coupled21 f) (fun t => split21 (u t)) := by
  refine ⟨continuous_split21.comp h.1,fun t j i => ?_⟩
  rw [coupled21_split21]
  fin_cases j
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0+u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0+u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0+u t 1)) i +
        ((2:ℂ)⁻¹ • (spin21 f (u t) 0+spin21 f (u t) 1)) i) t
    simp only [map_smul,map_add,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul]
    convert! ((h.2 t 0 i).add (h.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0-u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0-u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0-u t 1)) i +
        ((2:ℂ)⁻¹ • (spin21 f (u t) 0-spin21 f (u t) 1)) i) t
    simp only [map_smul,map_sub,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul]
    convert! ((h.2 t 0 i).sub (h.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring

theorem physical21_coupled_iff :
    Physical21 ω a P b (coupled21 f) u ↔
      Physical21 ω a P b (spin21 f) (fun t => merge21 (u t)) :=
  ⟨Physical21.merge,fun h => by simpa only [split21_merge21] using h.split⟩

theorem Flow21.coupled (h : Flow21 ω a P (spin21 f) Φ) :
    ∃ Ψ, Flow21 ω a P (coupled21 f) Ψ ∧ ∀ t p x, Ψ t (p,split21 x) =
      ((Φ t (p,x)).1,split21 (Φ t (p,x)).2) := by
  let M := (Homeomorph.refl (Angles19 d)).prodCongr mixHomeo21
  let Ψ := fun t => (M.trans (Φ t)).trans M.symm
  have eq (t p) : Ψ t p = M.symm (Φ t (M p)) := rfl
  refine ⟨Ψ,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact M.symm.continuous.comp (h.joint.comp
      (continuous_fst.prodMk (M.continuous.comp continuous_snd)))
  · intro p
    rw [eq,h.zero,M.symm_apply_apply]
  · intro s t p
    rw [eq,eq,eq,M.apply_symm_apply,h.add]
  · intro t
    apply Homeomorph.ext
    intro p
    change M.symm ((Φ t).symm (M p)) = _
    rw [h.inverse,eq]
  · exact fun t p => h.base t (M p)
  · exact fun b x => (h.solves b (merge21 x)).split
  · intro b x u hu h0
    have he := h.unique b (merge21 x) _ hu.merge (by rw [h0])
    funext t
    change u t = split21 (Φ t (baseCircle19 b,merge21 x)).2
    rw [← congrFun he t,split21_merge21]
  intro t p x
  have he : M (p,split21 x) = (p,x) := Prod.ext rfl (merge21_split21 x)
  rw [eq,he]
  rfl

theorem merge21_mass (x : Bank21 2) :
    ∑ j, mass21 (merge21 x) j = 2 * ∑ j, mass21 x j := by
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  exact parallelogram_law_with_norm ℂ (x 0) (x 1)

theorem split21_mass (x : Bank21 2) :
    ∑ j, mass21 (split21 x) j = (∑ j, mass21 x j)/2 := by
  have h := merge21_mass (split21 x)
  rw [merge21_split21] at h
  linarith

/-- The physical component masses can change. Their sum remains fixed. -/
theorem Flow21.coupled_conserved (h : Flow21 ω a P (spin21 f) Φ)
    (hm : ∀ t p, mass21 (Φ t p).2 = mass21 p.2)
    {Ψ : ℝ → (Angles19 d × Bank21 2) ≃ₜ (Angles19 d × Bank21 2)}
    (hΨ : Flow21 ω a P (coupled21 f) Ψ) (t : ℝ) (p : Angles19 d × Bank21 2) :
    mass21 (merge21 (Ψ t p).2) = mass21 (merge21 p.2) ∧
    ∑ j, mass21 (Ψ t p).2 j = ∑ j, mass21 p.2 j := by
  have he : mass21 (merge21 (Ψ t p).2) = mass21 (merge21 p.2) := by
    rcases p with ⟨q,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d q
    have hu := h.unique b (merge21 x) _ (hΨ.solves b x).merge (by rw [hΨ.zero])
    rw [congrFun hu t]
    exact hm t (baseCircle19 b, merge21 x)
  refine ⟨he,?_⟩
  have hs := merge21_mass (Ψ t p).2
  rw [he,merge21_mass] at hs
  linarith

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Orbit -/
section

/-! Physical-time transport on the fixed-component tori. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {Φ : ℝ → (Angles19 d × Bank21 m) ≃ₜ (Angles19 d × Bank21 m)}
variable {f : Frequency m → Frequency m} {ξ R I : Frequency m} {v : Fin m → V}

variable {α β : Frequency m}

theorem linear_smul21 {b : Frequency d} {u : ℝ → V}
    (h : IsTrajectory ω a P (lift b) u) (z : ℂ) :
    IsTrajectory ω a P (lift b) (fun t => z • u t) := by
  refine ⟨(continuous_const (y:=z)).smul h.1,fun t i => ?_⟩
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  convert! (h.2 t i).const_mul z using 1
  ring

theorem Flow21.state21_rotate (H : Flow21 ω a P (spin21 f) Φ)
    (h : BlockFlow ω a P B T r c)
    (hs : ∀ j k, a k ≠ α j → v j k = 0) (hn : ∀ j, ‖v j‖ = 1)
    (he : ∀ j, mv B (v j) = symbol (β j) • v j)
    (R : Frequency m) (b : Frequency d) (q : Angles19 m) (t : ℝ) :
    (Φ t (baseCircle19 b,state21 T v R b q)).2 =
      state21 T v R (b+t • ω) (rotate19 (β-α + f (actions20 R)) q t) := by
  let w := fun t j => amplitudes19 R q j • rays20 ω b (wave20 T v) (β-α) t j
  have hw : ∀ j, IsTrajectory ω a P (lift b) (fun s => w s j) :=
    fun j => linear_smul21 (h.rays_motion20 hs he b j) _
  have h0 : w 0 = state21 T v R b q := by
    simp only [w,rays_zero20]
    rfl
  funext j
  rw [H.from_linear h hw h0,h.state_mass21 hn]
  simp only [w,rays20,wave20,state21,amplitudes19,rotate19,Circle.coe_mul,Circle.coe_exp,
    smul_smul,Pi.add_apply,Pi.sub_apply]
  rw [mul_left_comm (Complex.exp _) _ (Complex.exp _),← Complex.exp_add]
  simp only [symbol,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  ring_nf

theorem Flow21.tori (H : Flow21 ω a P (spin21 f) Φ)
    (h : BlockFlow ω a P B T r c)
    (hs : ∀ j k, a k ≠ α j → v j k = 0) (hn : ∀ j, ‖v j‖ = 1)
    (he : ∀ j, mv B (v j) = symbol (β j) • v j)
    (hr : ∀ j, 0 < R j) :
    ∃ Z, Torus21 Φ ω (β-α + f (actions20 R)) r Z ∧
      (∀ b q, Z (baseCircle19 b) q = state21 T v R b q) ∧
      (∀ p q, mass21 (Z p q) = actions20 R) := by
  obtain ⟨Z,hz,hemb,hhol⟩ := h.state_chart21 hn hr
  refine ⟨Z,⟨hemb,hhol,?_⟩,hz,?_⟩
  · intro t p q
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    refine Prod.ext (H.base t _) ?_
    simp only [rotate_base20,hz]
    exact H.state21_rotate h hs hn he R b q t
  intro p q
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  rw [hz,h.state_mass21 hn]

variable {Φ₂ Ψ : ℝ → (Angles19 d × Bank21 2) ≃ₜ (Angles19 d × Bank21 2)}
variable {ν : Frequency 2} {Z : Angles19 d → Angles19 2 → Bank21 2}

theorem Torus21.split (H : Torus21 Φ₂ ω ν r Z)
    (hc : ∀ t p x, Ψ t (p,split21 x) = ((Φ₂ t (p,x)).1,split21 (Φ₂ t (p,x)).2)) :
    Torus21 Ψ ω ν r (fun p q => split21 (Z p q)) := by
  refine ⟨?_,?_,?_⟩
  · exact ((Homeomorph.refl (Angles19 d)).prodCongr mixHomeo21.symm).isClosedEmbedding.comp
      H.embedding
  · obtain ⟨U,hU,hu⟩ := H.analytic
    exact ⟨split21 ∘ U,hol_split21.comp_differentiableOn hU,
      fun b q => congrArg split21 (hu b q)⟩
  intro t p q
  rw [hc,H.rotate]

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Root -/
section

/-! A preassigned coefficient with separated rates on the equal-mass line. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

def matrix21 (i j : Fin 2) : ℝ :=
  if i = j then (if i = 0 then 2 else 2 + Real.sqrt 2) else 1

def root21 : Frequency 2 → Frequency 2 := mix20 matrix21

def same21 (s : ℝ) : Frequency 2 := fun _ => s

theorem root21_zero (s : ℝ) : root21 (same21 s) 0 = 3*s := by
  norm_num [root21,mix20,matrix21,same21,Fin.sum_univ_two]
  ring

theorem root21_one (s : ℝ) : root21 (same21 s) 1 = (3+Real.sqrt 2)*s := by
  norm_num [root21,mix20,matrix21,same21,Fin.sum_univ_two]
  ring

end KAMDrift.MatrixNF

end
end
