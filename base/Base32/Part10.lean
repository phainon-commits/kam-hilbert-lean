import Base32.Part09

/- KAMIter.Round -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {p : Ladder ρ γ τ M} {n : ℕ}

structure Round (p : Ladder ρ γ τ M) (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d)
    (n : ℕ) where
  source : HS
  target : HS
  rem : MatrixData d
  hist : ℕ → Point d → HS
  left : Kept a source
  right : Kept a target
  hw : Wiener (p.width n) rem
  ha : Anti rem
  hm : size (p.width n) rem ≤ p.cap n
  law : Carries ω a (ρ/2) (fun y => synth F y - source) (chain hist n)
    (fun y => target + synth rem y)

def initial (p : Ladder ρ γ τ M) (ω : Frequency d) (a : ℕ → ℝ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) : Round p ω a F 0 :=
  ⟨0,0,F,0,Kept.zero _,Kept.zero _,by rw [p.start]; exact hf,ha,
    by rw [p.start,p.first]; exact hm,by
      simp only [sub_zero,zero_add]
      exact fun _ _ _ _ h => h⟩

structure Hop (u : Round p ω a F n) (v : Round p ω a F (n+1)) : Prop where
  old : ∀ j < n, v.hist j = u.hist j
  left : ‖v.source-u.source‖ ≤ 2*p.cap n
  right : ‖v.target-u.target‖ ≤ 2*p.cap n
  hol : DifferentiableOn ℂ (v.hist n) (strip d (ρ/2))
  period : ∀ z (m : Mode d), v.hist n (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = v.hist n z
  iso : ∀ θ x, ‖Gauge (v.hist n (lift θ)) x‖ = ‖x‖
  size : ∀ z ∈ strip d (ρ/2), ‖v.hist n z‖ ≤ 4*p.fee n

theorem chain_prefix {U Y : ℕ → Point d → HS} (h : ∀ j < n, U j = Y j) :
    chain U n = chain Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [chain,chain,ih (fun _ hj => h _ (Nat.lt_succ_of_lt hj)),h n n.lt_succ_self]

theorem chain_push (U : ℕ → Point d → HS) (n : ℕ) (H : Point d → HS) :
    chain (Function.update U n H) (n+1) = fun z => chain U n z * (1 + mv (H z)) := by
  have h := chain_prefix (n:=n) (U := Function.update U n H) (Y := U)
    (fun j hj => Function.update_of_ne hj.ne _ _)
  funext z
  rw [chain,h,Function.update_self]

def history (v : ∀ n, Round p ω a F n) (n : ℕ) := (v (n+1)).hist n

theorem coherent (v : ∀ n, Round p ω a F n) (h : ∀ n, Hop (v n) (v (n+1))) (n : ℕ) :
    chain (history v) n = chain (v n).hist n := by
  apply chain_prefix
  intro j hj
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih => exact ih.trans ((h n).old j hj).symm

/-- Countable dependent recursion whose intermediates stay in a chosen invariant. -/
theorem run_rounds (I : ∀ n, Round p ω a F n → Prop)
    (J : ∀ n, Round p ω a F n → Round p ω a F (n+1) → Prop)
    (u : Round p ω a F 0) (h : I 0 u)
    (step : ∀ n v, I n v → ∃ w, I (n+1) w ∧ J n v w) :
    ∃ v : ∀ n, Round p ω a F n, v 0 = u ∧ (∀ n, I n (v n)) ∧ ∀ n, J n (v n) (v (n+1)) := by
  let next (n : ℕ) (v : {v // I n v}) : {w // I (n+1) w} :=
    ⟨(step n _ v.2).choose,(step n _ v.2).choose_spec.1⟩
  let v := Nat.rec (motive := fun n => {u // I n u}) ⟨u,h⟩ next
  exact ⟨fun n => (v n).1,rfl,fun n => (v n).2,fun n => (step n _ (v n).2).choose_spec.2⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Flow -/
section

/-! A product of analytic gauges and its exact action on block trajectories. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
variable {B : HS} {G : Point d → V →L[ℂ] V} {r c M : ℝ}

/-- The limiting gauge intertwines the block evolution with the full
equation for all times. On real phases it is a surjective isometry. -/
structure BlockFlow (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (B : HS)
    (G : Point d → V →L[ℂ] V) (r c : ℝ) : Prop where
  positive : 0 < r
  skew : ∀ i j, star (B (j,i)) = -B (i,j)
  hol : DifferentiableOn ℂ G (strip d r)
  periodic : ∀ z ∈ strip d r, ∀ m : Mode d,
    G (z + lift (fun i => 2*Real.pi*(m i : ℝ))) = G z
  close : ∀ z ∈ strip d r, ‖G z - 1‖ ≤ c
  near : ∀ z ∈ strip d r, ‖G z - 1‖ ≤ 1/2
  inverse : ∀ z ∈ strip d r, ∃ Q : V →L[ℂ] V, ‖Q‖ ≤ 2 ∧
    ∀ x, G z (Q x) = x ∧ Q (G z x) = x
  unitary : ∀ (θ : Frequency d) (v : V), ‖G (lift θ) v‖ = ‖v‖
  equation : ∀ z ∈ strip d r, ∀ w : V,
    IsTrajectory ω a P z (fun t => G (path ω z t) (basisFlow a B w t))
  dynamics : ∀ z ∈ strip d r, ∀ x : V, ∃ w : V, ‖w‖ ≤ 2*‖x‖ ∧
    let u := fun t => G (path ω z t) (basisFlow a B w t)
    u 0 = x ∧ IsTrajectory ω a P z u ∧ (∀ t, ‖u t‖ ≤ 3 * ‖x‖) ∧
    ∀ v, IsTrajectory ω a P z v → v 0 = x → v = u

/-- The complex-strip bound sharpens to norm conservation on the real torus. -/
theorem BlockFlow.real_dynamics (H : BlockFlow ω a P B G r c) (θ : Frequency d) (x : V) :
    ∃ w : V, G (lift θ) w = x ∧ ‖w‖ = ‖x‖ ∧
      let u := fun t => G (path ω (lift θ) t) (basisFlow a B w t)
      IsTrajectory ω a P (lift θ) u ∧ (∀ t, ‖u t‖ = ‖x‖) ∧
      ∀ v, IsTrajectory ω a P (lift θ) v → v 0 = x → v = u := by
  obtain ⟨w,_,hw,hu,_,uniq⟩ := H.dynamics _ ((real_lift θ).mem H.positive) x
  simp only [path_zero,basisFlow,orbit_zero,rotateR_zero] at hw
  have hn := (H.unitary θ w).symm.trans (congrArg norm hw)
  refine ⟨w,hw,hn,hu,?_,uniq⟩
  intro t
  have hp : path ω (lift θ) t = lift (θ + t • ω) := by
    funext i; simp [path,lift,Complex.real_smul]
  simp only [hp,H.unitary,basis_norm H.skew,hn]

theorem flow_limit (Y : ℕ → Point d → HS) (b : ℕ → ℝ)
    (hr : 0 < r) (hb : Summable b) (hn : ∀ j, 0 ≤ b j)
    (hs : ∑' j, b j ≤ 1/4) (hc : 2 * (∑' j, b j) ≤ c)
    (hd : ∀ j, DifferentiableOn ℂ (Y j) (strip d r))
    (hp : ∀ j z (m : Mode d), Y j (z + lift (fun i => 2*Real.pi*(m i : ℝ))) = Y j z)
    (hu : ∀ j (θ : Frequency d) (v : V), ‖Gauge (Y j (lift θ)) v‖ = ‖v‖)
    (hB : ∀ j z, z ∈ strip d r → ‖Y j z‖ ≤ b j)
    (hsk : ∀ i j, star (B (j,i)) = -B (i,j))
    (hcont : ContinuousOn P (strip d r)) (hmax : ∀ z ∈ strip d r, ‖P z‖ ≤ M)
    (heq : ∀ T : Point d → V →L[ℂ] V, TendstoUniformlyOn (chain Y) T atTop (strip d r) →
      (∀ z ∈ strip d r, ‖T z - 1‖ ≤ 1/2) → ∀ z ∈ strip d r, ∀ w : V,
      IsTrajectory ω a P z (fun t => T (path ω z t) (basisFlow a B w t))) :
    ∃ T, TendstoUniformlyOn (chain Y) T atTop (strip d r) ∧ BlockFlow ω a P B T r c := by
  obtain ⟨T,ht,hreg,hi⟩ := chain_limit hd hB hb hn hs
  have bound (z) (hz : z ∈ strip d r) := (hi z hz).1
  have sol := heq T ht bound
  refine ⟨T,ht,hr,hsk,hreg,?_,?_,bound,?_,?_,sol,?_⟩
  · intro z hz m
    let θ : Frequency d := fun i => 2*Real.pi*(m i : ℝ)
    have hh : z + lift θ ∈ strip d r := by
      simpa only [path,one_smul] using path_mem hz θ 1
    have hq (n : ℕ) : chain Y n (z + lift θ) = chain Y n z := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [chain,chain,ih,show Y n (z + lift θ) = Y n z from hp n z m]
    exact tendsto_nhds_unique (ht.tendsto_at hh)
      ((ht.tendsto_at hz).congr (fun n => (hq n).symm))
  · intro z hz
    apply le_of_tendsto' ((ht.tendsto_at hz).sub_const 1).norm
    intro n
    have h : ‖chain Y n z - 1‖ ≤ 2 * ∑ j ∈ Finset.range n, b j := by
      induction n with
      | zero => simp [chain_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ,mul_add,add_comm _ (2 * b n)]
        apply (norm_sub_le_norm_sub_add_norm_sub _ (chain Y n z) _).trans
        exact add_le_add (chain_increments hB hb hn hs n z hz) ih
    exact h.trans ((mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ (fun j _ => hn j))
      zero_le_two).trans hc)
  · intro z hz
    obtain ⟨Q,hQ,hR⟩ := (hi z hz).2
    exact ⟨Q,hQ,fun x => ⟨hR x,op_close_inj (bound z hz) (hR (T z x))⟩⟩
  · intro θ v
    exact chain_isometry (ht.tendsto_at ((real_lift θ).mem hr)) (fun j => hu j θ) v
  intro z hz x
  obtain ⟨Q,hQ,hR⟩ := (hi z hz).2
  have hw := (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have ht0 : T (path ω z 0) (basisFlow a B (Q x) 0) = x := by
    rw [path_zero,basisFlow,orbit_zero,rotateR_zero,hR]
  have ht' := sol z hz (Q x)
  refine ⟨Q x,hw,ht0,ht',?_,fun v hv h => hv.unique ht' hcont hmax hz (h.trans ht0.symm)⟩
  intro t
  let f := T (path ω z t)
  let y := basisFlow a B (Q x) t
  have hh := ((f-1).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (bound _ (path_mem hz ω t)) (norm_nonneg _))
  rw [sub_apply,one_apply_eq_self] at hh
  have hy : ‖y‖ ≤ 2 * ‖x‖ := (basis_norm hsk a _ _).trans_le hw
  change ‖f y‖ ≤ 3*‖x‖
  linarith only [hy,hh,norm_le_norm_sub_add (f y) y]

end KAMDrift.MatrixNF

end
end

/- KAMIter.Product -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {p : Ladder ρ γ τ M}

theorem product_limit (hf : Wiener ρ F) (v : ∀ n, Round p ω a F n)
    (hl : (v 0).source = 0) (hr : (v 0).target = 0)
    (hv : ∀ n, Hop (v n) (v (n+1))) :
    ∃ A B T, Tendsto (fun n => (v n).source) atTop (𝓝 A) ∧
      Tendsto (fun n => (v n).target) atTop (𝓝 B) ∧ Kept a A ∧ Kept a B ∧
      ‖A‖ ≤ 4*M ∧ ‖B‖ ≤ 4*M ∧
      TendstoUniformlyOn (chain (history v)) T atTop (strip d (ρ/2)) ∧
      BlockFlow ω a (fun y => synth F y - A) B T (ρ/2) (16*p.fee 0) := by
  obtain ⟨A,hA,ha,sa⟩ := block_converges (U := fun n => (v n).source)
    (p:=p) (fun n => (v n).left) hl (fun n => (hv n).left)
  obtain ⟨B,hB,hb,sb⟩ := block_converges (U := fun n => (v n).target)
    (p:=p) (fun n => (v n).right) hr (fun n => (hv n).right)
  have cont := wiener_cont hf (half_lt_self p.hr)
  have bd : ∀ y ∈ strip d (ρ/2), ‖synth F y - A‖ ≤ size ρ F + ‖A‖ :=
    fun _ hy => (norm_sub_le _ _).trans (add_le_add
      (hf.norm_synth (mem_larger hy (half_lt_self p.hr).le)) le_rfl)
  have hs : (∑' n, 4*p.fee n) = 4*(p.fee 0*2) := by rw [tsum_mul_left,p.fee_total]
  have H := flow_limit (ω:=ω) (a:=a) (c:=16*p.fee 0) (P:=fun y => synth F y - A)
    (history v) (fun n => 4*p.fee n) (half_pos p.hr) (p.fee_sum.mul_left _)
    (fun n => mul_nonneg (by norm_num) (p.fee_nn n)) (by linarith [p.fee_bound 0])
    (by linarith) (fun n => (hv n).hol) (fun n => (hv n).period)
    (fun n => (hv n).iso) (fun n => (hv n).size) hb.skew (cont.sub continuousOn_const) bd
  have law (n : ℕ) := (v n).law
  obtain ⟨T,hT,hfull⟩ := H (fun _ hg hc _ hz w =>
    carried_limit (p:=p) (Y:=history v) (Rₙ:=fun n => (v n).rem) hf p.hr hb hA hB
      (fun n => (v n).hw) (fun n => (v n).hm)
      (fun n => by rw [coherent v hv];exact law n) hg hc hz w)
  exact ⟨A,B,T,hA,hB,ha,hb,sa,sb,hT,hfull⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Resolves -/
section

/-! A band resolvent for the *current* generator, including its non-scalar
normal block. The coefficient equation retains the whole zero-mode block. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ}

structure Resolves (g N : ℝ) (ω : Frequency d) (a : ℕ → ℝ) (B : HS) : Prop where
  valid : ∃ L : W d →L[ℂ] W d, ‖L‖ ≤ g⁻¹ ∧
    (∀ e, dagger e = -e → dagger (L e) = -(L e)) ∧
    ∀ (e : W d) (k : Mode d) (i : ℕ × ℕ),
      symbol (mode k ω + diff a i) * (L e k i) =
        (if length₁ k ≤ N then e k i else 0) - proj d a e k i +
          (mm B (L e k) - mm (L e k) B) i

structure Moving (ω : Frequency d) (a : ℕ → ℝ) (B : HS) (F : MatrixData d)
    (ρ s M g N : ℝ) (C : HS) (H : Point d → HS) (R : MatrixData d) : Prop where
  positive : 0 < s
  width : s ≤ ρ
  input : Wiener ρ F
  anti : Anti F
  sizeBound : size ρ F ≤ M
  off : ∀ i j, a i ≠ a j → C (i,j) = 0
  skew : ∀ i j, star (C (j,i)) = -C (i,j)
  bound : ‖C‖ ≤ 2*M
  expansion : ‖C - block (diff a) F‖ ≤ 9*g⁻¹*M^2
  hol : ∀ r : ℝ, 0 < r → r < ρ → DifferentiableOn ℂ H (strip d r)
  close : ∀ z ∈ strip d ρ, ‖H z‖ ≤ 4*(g⁻¹*M)
  unitary : ∀ θ : Frequency d, ∀ v : V, ‖Gauge (H (lift θ)) v‖ = ‖v‖
  residual : Wiener s R
  residualAnti : Anti R
  small : size s R ≤ 4*Real.exp (-(ρ-s)*N)*M
  conjugacy : ∀ r : ℝ, 0 < r → r < s →
    Change ω a (fun z => B + synth F z) H (fun z => B+C + synth R z) r (4*(g⁻¹*M))

end KAMDrift.MatrixNF


end
end

/- KAMIter.MovingEquation -/
section

/-! The retained matrix enters through its commutator, both in the Fourier
equation and in the exact nonlinear change of variables. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ s r M g N : ℝ} {F X R : MatrixData d} {z : Point d}
variable {B : HS} {e x : W d}

def adBlock (B : HS) : HS →L[ℂ] HS := mm B - mm.flip B

theorem adBlock_apply (B X : HS) : adBlock B X = mm B X - mm X B := rfl

/-- Put back the angular weight. The zero mode has weight one. -/
theorem weighted_moving (ρ : ℝ)
    (h : ∀ (k : Mode d) (i : Pair), symbol (mode k ω + diff a i) * (x k i) =
       (if length₁ k ≤ N then e k i else 0) - proj d a e k i + (mm B (x k) - mm (x k) B) i)
    (k : Mode d) (i : Pair) :
    symbol (mode k ω + diff a i) * raw ρ x k i =
      cut N (raw ρ e) k i - (if k = 0 then center a ρ e i else 0) + adBlock B (raw ρ x k) i := by
  have hproj : (stripWeight ρ k : ℂ)⁻¹ * proj d a e k i =
      if k = 0 then center a ρ e i else 0 := by
    rw [proj_eq a e ρ]
    by_cases hk : k = 0
    · subst k
      simp [center,stripWeight,length₁]
    rw [lp.single_apply_ne _ _ _ hk,if_neg hk]
    simp
  rw [← hproj,raw,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm,h k i,
    map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,adBlock_apply,mul_add,mul_sub,cut]
  split <;> simp [raw]

theorem moving_recovered (e x : W d)
    (h : ∀ (k : Mode d) (i : Pair), symbol (mode k ω + diff a i) * (x k i) =
       (if length₁ k ≤ N then e k i else 0) - proj d a e k i + (mm B (x k) - mm (x k) B) i)
    (hr : r < ρ) :
    Covariant ω a (synth (raw ρ x))
      (fun z => synth (cut N (raw ρ e)) z - center a ρ e + adBlock B (synth (raw ρ x) z)) r := by
  have hu := raw_wiener ρ x
  have hf := (cut_wiener N (raw_wiener ρ e)).1
  have hd := sub_pos.mpr hr
  constructor
  · intro z hz
    exact (hu.derivative hd (show z ∈ strip d (ρ-(ρ-r)) by
      rwa [sub_sub_cancel])).differentiableAt.differentiableWithinAt
  intro z hz i
  let E := atSite i
  let A := E.comp (ContinuousLinearMap.apply ℂ HS (lift ω))
  have hz' := mem_larger hz hr.le
  have hz₁ : z ∈ strip d (ρ-(ρ-r)) := by rwa [sub_sub_cancel]
  have h1 := ((hu.grad_estimate hd).1.summable hz₁).hasSum.mapL A
  have h2 := (hu.summable hz').hasSum.mapL E
  have h3 := (hf.summable hz').hasSum.mapL E
  have h4 : HasSum (fun k : Mode d => if k = 0 then center a ρ e i else 0) (center a ρ e i) :=
    hasSum_ite_eq (0 : Mode d) _
  have h5 := (hu.summable hz').hasSum.mapL (E.comp (adBlock B))
  rw [(hu.derivative hd hz₁).fderiv]
  apply (h1.add (h2.mul_left (symbol (diff a i)))).unique
  refine ((h3.sub h4).add h5).congr_fun ?_
  intro k
  change ((plane k z • grad (raw ρ x) k) (lift ω)) i +
    symbol (diff a i) * (plane k z • raw ρ x k) i =
      (plane k z • cut N (raw ρ e) k) i - (if k = 0 then center a ρ e i else 0) +
      adBlock B (plane k z • raw ρ x k) i
  have h0 : (if k = 0 then center a ρ e i else 0) =
      plane k z * (if k = 0 then center a ρ e i else 0) := by
    by_cases hk : k = 0
    · subst k; simp [plane,phase_apply]
    simp [hk]
  simp only [grad,ContinuousLinearMap.smulRight_apply,smul_apply,phase_lift,
    map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [h0,← mul_sub,← mul_add,← weighted_moving ρ h k i]
  simp only [symbol,Complex.ofReal_add]
  ring

private theorem action_split (X B C : HS) :
    action X (B+C) = action X B + action X C := by
  simp only [action,map_add,add_apply]
  abel

private theorem action_commutator (B X : HS) :
    action ((2:ℂ)⁻¹ • X) B - action (-((2:ℂ)⁻¹ • X)) B = adBlock B X := by
  let Y := (2:ℂ)⁻¹ • X
  have he : Y + Y = X := by unfold Y; rw [← smul_add,half_add]
  change action Y B - action (-Y) B = _
  calc
    _ = mm B (Y+Y) - mm (Y+Y) B := by
      simp only [action,map_add,add_apply,map_neg,neg_apply,neg_neg]
      abel
    _ = _ := by rw [he,adBlock_apply]

/-- The commutator absorbed into the inverse cancels the contribution from
the old block exactly. No norm of that block enters the nonlinear tail. -/
theorem moving_algebra (B P C Z R H X D : HS) (hs : ‖X‖ ≤ 1/4)
    (hh : H = X + mm H ((2:ℂ)⁻¹ • X))
    (hd : D = C-Z+adBlock B X + mm D ((2:ℂ)⁻¹ • X) +
           mm H ((2:ℂ)⁻¹ • (C-Z+adBlock B X)))
    (hb : R-action ((2:ℂ)⁻¹ • X) R = P-C + action ((2:ℂ)⁻¹ • X) Z -
      action (-((2:ℂ)⁻¹ • X)) P) :
    D = (B+P) + mm (B+P) H - (B+Z+R) - mm H (B+Z+R) := by
  apply algebra (B+P) (B+C+adBlock B X) (B+Z) R H X D hs hh
  · rwa [show B+C+adBlock B X-(B+Z) = C-Z+adBlock B X by abel]
  rw [hb,action_split _ B Z,action_split _ B P,← action_commutator]
  abel

end KAMDrift.MatrixNF


end
end

/- KAMIter.Moving -/
section

/-! A nonlinear step for a matrix normal form which changes at each scale.
The current block enters the band resolvent. The Picard equation and the
tail inversion then have the same bounds as for the scalar background. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ s r M g N : ℝ} {F X R : MatrixData d} {z : Point d}
variable {B : HS} {e x : W d}


theorem moving_residual {b : Mode d → Prop} [DecidablePred b] {q : ℝ}
    (hbe : ∀ k, b (-k) ↔ b k) (hb : Tail b ρ s q)
    (hs : 0 ≤ s) (ht : dagger e = -e) (ha : dagger x = -x)
    (hbound : ‖e‖ ≤ 2*M) (hsize : size ρ (raw ρ x) ≤ 1/4)
    (hid : ∀ z ∈ strip d ρ, let y := (2:ℂ)⁻¹ • synth (raw ρ x) z
           synth (raw ρ e) z = synth F z + action y (center a ρ e) - action (-y) (synth F z)) :
    ∃ R : MatrixData d, Wiener s R ∧ Anti R ∧ size s R ≤ 4*q*M ∧
      ∀ z ∈ strip d s,
        let y := (2:ℂ)⁻¹ • synth (raw ρ x) z
        synth R z - action y (synth R z) =
          synth F z - synth (filterModes b (raw ρ e)) z + action y (center a ρ e)
            - action (-y) (synth F z) := by
  have he := raw_wiener ρ e
  have hc := hb.filt he
  have hw := (he.sub hc).restrict hb.le
  have hx := raw_wiener ρ x
  have hv := hx.restrict hb.le
  let y := (2:ℂ)⁻¹ • encode hv
  have hy : dagger y = -y := by
    unfold y
    rw [dagger_half,(anti_raw ρ ha).encode_skew,smul_neg]
  have hy' : ‖y‖ ≤ (1/4:ℝ)/2 := by
    unfold y
    rw [half_bound,norm_encode]
    exact div_le_div_of_nonneg_right ((size_restrict_le hx hb.le).trans hsize) (by norm_num)
  have hwt := (skew_tail hbe (anti_raw ρ ht)).encode_skew hw
  obtain ⟨u,hu,hu',hu''⟩ := tail_solution hs hwt hy hy'
  refine ⟨raw s u,raw_wiener _ _,anti_raw _ hu',?_,?_⟩
  · rw [raw_size]
    have hh := hb.small he
    rw [raw_size] at hh
    rw [norm_encode] at hu''
    linarith [mul_le_mul_of_nonneg_left hbound hb.nonneg]
  intro z hz
  have id := hid z (mem_larger hz hb.le)
  have hw' : evalW hz (encode hw) =
      synth (raw ρ e) z - synth (filterModes b (raw ρ e)) z := by
    rw [read_encode,(he.restrict hb.le).synth_sub (hc.restrict hb.le) hz]
  have hr := congrArg (evalW hz) hu
  dsimp only [y] at hr
  rw [map_sub,read_op,map_smul,read_encode,hw',evalW_apply] at hr
  dsimp only at id ⊢
  rw [hr,id]
  abel

/-- One moving step for arbitrary multiplicities, conditional only on the
resolvent for the current block and the smallness of the perturbation. -/
theorem moving_step (h : Resolves g N ω a B) (hg : 0 < g) (_hn : 0 ≤ N)
    (hs : 0 < s) (hw : s < ρ) (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : g⁻¹*M ≤ 1/32) : ∃ C H R, Moving ω a B F ρ s M g N C H R := by
  have hρ := hs.le.trans hw.le
  obtain ⟨L,hL,hsk,hrec⟩ := h.valid
  have hp := (norm_encode hf).trans_le hm
  obtain ⟨e,he,hb',ht,_⟩ := fixed_iterates hρ hL (proj_norm d a) hp hsmall
    (ha.encode_skew hf) hsk (fun _ => proj_skew a)
  have hdist := fixed_quadratic hρ hL (proj_norm d a) hp hsmall hb' he
  have first : ‖center a ρ e - block (diff a) F‖ ≤ 9*g⁻¹*M^2 := by
    have h1 := (center_dist a ρ e (encode hf)).trans hdist
    rwa [center,center,raw_encode] at h1
  let X := raw ρ (L e)
  have hx : Wiener ρ X := raw_wiener _ _
  have ax : Anti X := anti_raw ρ (hsk _ ht)
  have gen : size ρ X ≤ 2*(g⁻¹*M) := by
    rw [show X = raw ρ (L e) by rfl,raw_size]
    apply (L.le_opNorm _).trans
    exact (mul_le_mul hL hb' (norm_nonneg _) (inv_nonneg.mpr hg.le)).trans_eq (by ring)
  have sx : size ρ X ≤ 1/4 := gen.trans (by linarith)
  have hid (z) (hz : z ∈ strip d ρ) :
      let y := (2:ℂ)⁻¹ • synth X z
      synth (raw ρ e) z = synth F z + action y (center a ρ e) - action (-y) (synth F z) := by
    have h1 := congrArg (evalW hz) he
    rw [update,map_sub,map_add,read_op,read_op,map_neg,map_smul,proj_eq a e ρ,read_block,
      read_encode] at h1
    exact h1
  have tail := tail_cut d N ρ (sub_pos.mpr hw)
  rw [sub_sub_cancel] at tail
  have even : ∀ k : Mode d, length₁ (-k) ≤ N ↔ length₁ k ≤ N := by
    intro k
    simp [length₁]
  obtain ⟨R,hR,hA,hB,hi⟩ := moving_residual even tail hs.le ht (hsk _ ht) hb' sx hid
  have sg := gauge_spec hρ hx sx
  have sz (z) (hz : z ∈ strip d ρ) := (hx.norm_synth hz).trans sx
  have close (z) (hz : z ∈ strip d ρ) : ‖gauge ρ X z‖ ≤ 4*(g⁻¹*M) := by
    apply (gauge_bound (sg.2 z hz) (sz z hz)).trans
    linarith [(hx.norm_synth hz).trans gen]
  have hzθ (θ : Frequency d) := (real_lift θ).mem (hs.trans hw)
  refine ⟨center a ρ e,gauge ρ X,R,hs,hw.le,hf,ha,hm,fun i j => center_off a ρ e,
    center_skew a ρ ht,(norm_block_le _ (raw_wiener ρ e)).trans
      ((raw_size ρ e).trans_le hb'),first,sg.1,close,
    fun θ v => cayley_isometry hx ax θ (hzθ θ) _ (sg.2 _ (hzθ θ)) (sz _ (hzθ θ)) v,
    hR,hA,hB,?_⟩
  intro r hr hsr
  have hr' := hsr.trans hw
  have hzr := fun {z} (hz : z ∈ strip d r) => mem_larger hz hr'.le
  have hc := moving_recovered e (L e) (hrec e) hr'
  have cont := ((wiener_cont (cut_wiener N (raw_wiener ρ e)).1 hr').sub
    (continuousOn_const (c := center a ρ e))).add
      ((adBlock B).continuous.comp_continuousOn (wiener_cont hx hr'))
  obtain ⟨D,hD,hed⟩ := cayley_covariant hc cont (sg.1 r hr hr')
    (fun z hz => sg.2 z (hzr hz)) (fun z hz => sz _ (hzr hz))
  refine ⟨⟨hD.1,?_⟩,gauge_period _ _,fun z hz => close z (hzr hz),
    fun z hz => invert_gauge ((close z (hzr hz)).trans (by linarith))⟩
  intro z hz i
  rw [hD.2 z hz i,moving_algebra B (synth F z) (synth (cut N (raw ρ e)) z)
    (center a ρ e) (synth R z) _ _ _ (sz z (hzr hz)) (sg.2 z (hzr hz))
    (hed z hz) (hi z (mem_larger hz hsr.le))]
  rfl

end KAMDrift.MatrixNF

end
end

/- KAMIter.Certificate -/
section

/-! A family of inverses on rectangular blocks gives a single bounded inverse
on the Fourier space of Hilbert–Schmidt matrices. Empty fibres and fibres
of infinite multiplicity are both allowed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {g N : ℝ} {a : ℕ → ℝ} {φ : ℕ → ℕ}
variable {B : HS} {R : Mode d → ℕ → ℕ → HS →L[ℂ] HS}

private theorem blocks_sum (U : Blocks ℕ) :
    Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ‖U p.1 p.2‖ ^ (2 : ENNReal).toReal) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply (summable_prod_of_nonneg (fun p => Real.rpow_nonneg (norm_nonneg _) _)).mpr
  refine ⟨fun p => (lp.memℓp (U p)).summable hp,?_⟩
  apply ((lp.memℓp U).summable hp).congr
  intro p
  exact lp.norm_rpow_eq_tsum hp (U p)

/-- Read each matrix entry from the appropriate rectangular block. -/
def rejoin (φ : ℕ → ℕ) (U : Blocks ℕ) : HS :=
  ⟨fun p => U (φ p.1,φ p.2) p, by
    apply memℓp_gen
    exact (blocks_sum U).comp_injective
      (i := fun p : ℕ × ℕ => ((φ p.1,φ p.2),p)) (fun _ _ h => congrArg Prod.snd h)⟩

theorem rejoin_apply (φ : ℕ → ℕ) (U : Blocks ℕ) (i j : ℕ) :
    rejoin φ U (i,j) = U (φ i,φ j) (i,j) := rfl

theorem rejoin_regroup (φ : ℕ → ℕ) (X : HS) : rejoin φ (regroup φ X) = X := by
  apply lp.ext
  funext ⟨i,j⟩
  simp [rejoin_apply,regroup_apply,compress_apply]

theorem regroup_rejoin (φ : ℕ → ℕ) (U : Blocks ℕ) (i j : ℕ) :
    regroup φ (rejoin φ U) (i,j) = compress φ i j (U (i,j)) := by
  apply lp.ext
  funext ⟨l,m⟩
  rw [regroup_apply,compress_apply,compress_apply,rejoin_apply]
  split
  · rename_i h
    rw [h.1,h.2]
  rfl

theorem rejoin_bound (φ : ℕ → ℕ) (U : Blocks ℕ) : ‖rejoin φ U‖ ≤ ‖U‖ := by
  rw [← regroup_norm φ]
  apply lp.norm_mono (by norm_num)
  rintro ⟨i,j⟩
  rw [regroup_rejoin]
  exact compress_bound _ _ _ _

namespace BandSolution

private def matrix (h : BandSolution g N ω a (shifted φ B) R) (e : W d) (k : Mode d) : HS :=
  rejoin φ (h.response (regroupSeries φ e) k)

private theorem matrix_apply (h : BandSolution g N ω a (shifted φ B) R)
    (e : W d) (k : Mode d) (i j : ℕ) :
    matrix h e k (i,j) = R k (φ i) (φ j) (compress φ (φ i) (φ j) (e k)) (i,j) := rfl

private theorem matrix_compress (h : BandSolution g N ω a (shifted φ B) R)
    (e : W d) (k : Mode d) (i j : ℕ) :
    compress φ i j (matrix h e k) = R k i j (compress φ i j (e k)) := by
  rw [matrix,← regroup_apply,regroup_rejoin]
  exact h.response_compressed e k i j

private theorem matrix_bound (h : BandSolution g N ω a (shifted φ B) R)
    (e : W d) (k : Mode d) : ‖matrix h e k‖ ≤ 2/g * ‖e k‖ := by
  refine (rejoin_bound _ _).trans ?_
  have hg : 0 ≤ 2/g := div_nonneg zero_le_two h.pos.le
  rw [← regroup_norm φ (e k),← Real.norm_of_nonneg hg,← norm_smul]
  apply lp.norm_mono (by norm_num)
  rintro ⟨i,j⟩
  rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hg]
  exact ((R k i j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h.bound k i j) (norm_nonneg _))

private def family (h : BandSolution g N ω a (shifted φ B) R) (e : W d) : W d :=
  ⟨matrix h e,by
    apply (lp.memℓp ((2/g : ℝ) • e)).mono'
    intro k
    rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (div_nonneg zero_le_two h.pos.le)]
    exact matrix_bound h e k⟩

private theorem family_bound (h : BandSolution g N ω a (shifted φ B) R) (e : W d) :
    ‖family h e‖ ≤ 2/g * ‖e‖ := by
  have hg : 0 ≤ 2/g := div_nonneg zero_le_two h.pos.le
  rw [← Real.norm_of_nonneg hg,← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro k
  rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hg]
  exact matrix_bound h e k

private theorem comp_add (φ : ℕ → ℕ) (i j : ℕ) (X Y : HS) :
    compress φ i j (X+Y) = compress φ i j X + compress φ i j Y := by
  rw [← sub_neg_eq_add,compress_sub,compress_neg,sub_neg_eq_add]

private theorem comp_smul (φ : ℕ → ℕ) (i j : ℕ) (c : ℂ) (X : HS) :
    compress φ i j (c • X) = c • compress φ i j X := by
  apply lp.ext
  funext ⟨l,m⟩
  simp only [compress_apply,lp.coeFn_smul,Pi.smul_apply]
  split <;> simp

/-- The solution operator acting on encoded Hilbert–Schmidt Fourier coefficients. -/
def assemble (h : BandSolution g N ω a (shifted φ B) R) : W d →L[ℂ] W d :=
  LinearMap.mkContinuous
    { toFun := family h
      map_add' := by
        intro e f
        apply lp.ext
        funext k
        apply lp.ext
        funext ⟨i,j⟩
        change matrix h (e+f) k (i,j) = matrix h e k (i,j) + matrix h f k (i,j)
        simp only [matrix_apply,lp.coeFn_add,Pi.add_apply,comp_add,map_add]
      map_smul' := by
        intro c e
        apply lp.ext
        funext k
        apply lp.ext
        funext ⟨i,j⟩
        change matrix h (c • e) k (i,j) = c • matrix h e k (i,j)
        simp only [matrix_apply,lp.coeFn_smul,Pi.smul_apply,comp_smul,map_smul] }
    (2/g) (family_bound h)

theorem assemble_compress (h : BandSolution g N ω a (shifted φ B) R)
    (e : W d) (k : Mode d) (i j : ℕ) :
    compress φ i j (h.assemble e k) = R k i j (compress φ i j (e k)) :=
  matrix_compress h e k i j

theorem assemble_bound (h : BandSolution g N ω a (shifted φ B) R) :
    ‖h.assemble‖ ≤ 2/g :=
  h.assemble.opNorm_le_bound (div_nonneg zero_le_two h.pos.le) (family_bound h)

theorem assemble_skew (h : BandSolution g N ω a (shifted φ B) R)
    (ha : ∀ i j, star (B (j,i)) = -B (i,j)) (e : W d) (he : dagger e = -e) :
    dagger (h.assemble e) = -(h.assemble e) := by
  have hf : Anti (d := d) e := by
    intro k i j
    rw [← dagger_entry,he]
    rfl
  have hs := h.skew (shifted_anti φ ha) (regroup_skew φ hf)
  apply lp.ext
  funext k
  apply lp.ext
  funext ⟨i,j⟩
  have hentry := congrArg (fun X : HS => X (i,j)) (hs k (φ i) (φ j))
  exact hentry

private theorem left_entry (hb : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (X : HS) (i j : ℕ) :
    mm (compress φ (φ i) (φ i) B) (compress φ (φ i) (φ j) X) (i,j) =
      mm B X (i,j) := by
  rw [mm_entry,mm_entry]
  apply tsum_congr
  intro m
  by_cases hm : φ m = φ i
  · simp [compress_apply,hm]
  simp [compress_apply,hm,hb i m (Ne.symm hm)]

private theorem right_entry (hb : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (X : HS) (i j : ℕ) :
    mm (compress φ (φ i) (φ j) X) (compress φ (φ j) (φ j) B) (i,j) =
      mm X B (i,j) := by
  rw [mm_entry,mm_entry]
  apply tsum_congr
  intro m
  by_cases hm : φ m = φ j
  · simp [compress_apply,hm]
  simp [compress_apply,hm,hb m j hm]

open scoped Classical in
private theorem active_entry (hi : Function.Injective a) (hn : 0 ≤ N)
    (φ : ℕ → ℕ) (e : W d) (k : Mode d) (i j : ℕ) :
    (if activeBlock N k (φ i) (φ j) then compress φ (φ i) (φ j) (e k) else (0:HS)) (i,j) =
      (if length₁ k ≤ N then e k (i,j) else 0) - proj d (a ∘ φ) e k (i,j) := by
  rw [proj_apply]
  by_cases hk : k = 0
  · subst k
    have h0 : length₁ (0 : Mode d) ≤ N := by simpa [length₁] using hn
    by_cases he : φ i = φ j <;>
      simp [activeBlock,h0,diff,sub_eq_zero,hi.eq_iff,he,compress_apply]
  by_cases hu : length₁ k ≤ N <;> simp [activeBlock,hk,hu,compress_apply]

theorem assemble_equation (h : BandSolution g N ω a (shifted φ B) R)
    (hi : Function.Injective a) (hb : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (hn : 0 ≤ N) (e : W d) (k : Mode d) (i j : ℕ) :
    symbol (mode k ω + diff (a ∘ φ) (i,j)) * (h.assemble e k (i,j)) =
      (if length₁ k ≤ N then e k (i,j) else 0) - proj d (a ∘ φ) e k (i,j) +
        (mm B (h.assemble e k) - mm (h.assemble e k) B) (i,j) := by
  classical
  have he := h.equation k (φ i) (φ j) (compress φ (φ i) (φ j) (e k))
  dsimp only at he
  rw [← h.assemble_compress,shifted,shifted,map_neg,neg_apply,map_neg] at he
  have hq := congrArg (fun X : HS => X (i,j)) he
  dsimp only at hq
  rw [active_entry hi hn] at hq
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_neg,Pi.neg_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,left_entry hb,right_entry hb] at hq
  rw [compress_apply,if_pos ⟨rfl,rfl⟩] at hq
  rw [lp.coeFn_sub,Pi.sub_apply,← hq]
  simp only [offset,diff,Function.comp_apply]
  abel

/-- The block Sylvester test for the full moving homological equation. -/
theorem resolves (h : BandSolution g N ω a (shifted φ B) R)
    (hi : Function.Injective a) (hb : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (ha : ∀ i j, star (B (j,i)) = -B (i,j)) (hn : 0 ≤ N) :
    Resolves (g/2) N ω (a ∘ φ) B := by
  refine ⟨h.assemble,by rw [inv_div]; exact h.assemble_bound,h.assemble_skew ha,?_⟩
  rintro e k ⟨i,j⟩
  exact h.assemble_equation hi hb hn e k i j

/-- Stability of the assembled response, with the same constants as the
individual rectangular inverses and no loss from the shell dimensions. -/
theorem assemble_difference {ν : Frequency d} {a' : ℕ → ℝ} {B' : HS} {α : ℝ}
    {S : Mode d → ℕ → ℕ → HS →L[ℂ] HS}
    (h : BandSolution g N ω a (shifted φ B) R)
    (h' : BandSolution g N ν a' (shifted φ B') S)
    (hn : 0 ≤ N) (hα : 0 ≤ α) (ha : ∀ i, |a i - a' i| ≤ α) :
    ‖h.assemble - h'.assemble‖ ≤ (2/g)^2 * (N*‖ω-ν‖ + 2*α + 2*‖B-B'‖) := by
  have hB (i : ℕ) : ‖shifted φ B i - shifted φ B' i‖ ≤ ‖B-B'‖ := by
    rw [shifted,shifted,neg_sub_neg,norm_sub_rev,← compress_sub]
    exact compress_bound _ _ _ _
  let C := (2/g)^2 * (N*‖ω-ν‖ + 2*α + 2*‖B-B'‖)
  have hc : 0 ≤ C := by unfold C; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro e
  rw [← Real.norm_of_nonneg hc,← norm_smul,sub_apply]
  apply lp.norm_mono (by norm_num)
  intro k
  rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc,
    ← regroup_norm φ,← regroup_norm φ (e k),← Real.norm_of_nonneg hc,← norm_smul]
  apply lp.norm_mono (by norm_num)
  rintro ⟨i,j⟩
  rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc,regroup_apply,regroup_apply,
    compress_sub,h.assemble_compress,h'.assemble_compress]
  exact ((R k i j - S k i j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.difference h' hn ha hB k i j) (norm_nonneg _))

end BandSolution
variable {γ τ : ℝ}

/-- A direct sufficient test via the scalar gap and a bound on each block of B. -/
theorem resolves_band (h : UpTo γ τ N ω a) (hi : Function.Injective a)
    (hp : Separated γ (diff a)) (hg : 0 < γ) (ht : 0 ≤ τ) (hn : 0 ≤ N)
    (hb : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (ha : ∀ i j, star (B (j,i)) = -B (i,j))
    (hs : ∀ i, ‖compress φ i i B‖ ≤ bandFloor γ τ N / 4) :
    Resolves (bandFloor γ τ N / 2) N ω (a ∘ φ) B := by
  have hs' (i : ℕ) : ‖shifted φ B i‖ ≤ bandFloor γ τ N / 4 := by
    rw [shifted,norm_neg]
    exact hs i
  obtain ⟨_,hR⟩ := moving_band h hi hp hg ht hs'
  exact hR.resolves hi hb ha hn

/-- After the first normal form step, certify a moving inverse on a new band. -/
theorem Form.resolves {F P : MatrixData d} {ρ s M r q : ℝ} {H : Point d → HS}
    (J : Form ω (a ∘ φ) F ρ s M r q B H P)
    (ha : Near a) (hp : UpTo γ τ N ω a) (hg : 0 < γ) (h1 : γ ≤ 1)
    (ht : 0 ≤ τ) (hn : 0 ≤ N) (hm : 8*M ≤ bandFloor γ τ N) :
    Resolves (bandFloor γ τ N / 2) N ω (a ∘ φ) B := by
  apply resolves_band hp ha.no_collision (ha.separated (by linarith)) hg ht hn _ J.skew
  · intro i
    exact ((compress_bound _ _ _ _).trans J.bound).trans (by linarith)
  intro i j he
  exact J.off i j (ha.no_collision.ne he)

end KAMDrift.MatrixNF

end
end

/- KAMIter.ShiftTest -/
section

/-! Absorb an arbitrary diagonal shift before testing the remaining block.
Its norm need not be small compared with the current gap. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {g N : ℝ} {a a' : ℕ → ℝ} {B D : HS}

private theorem diag_left (hd : ∀ i j, i ≠ j → D (i,j) = 0)
    (X : HS) (i j : ℕ) : mm D X (i,j) = D (i,i) * X (i,j) := by
  rw [mm_entry,tsum_eq_single i]
  intro k hk
  rw [hd i k hk.symm,zero_mul]

private theorem diag_right (hd : ∀ i j, i ≠ j → D (i,j) = 0)
    (X : HS) (i j : ℕ) : mm X D (i,j) = X (i,j) * D (j,j) := by
  rw [mm_entry,tsum_eq_single j]
  intro k hk
  rw [hd k j hk,mul_zero]

/-- Transferring the diagonal keeps the same operator and the same gap.
The partition retained at mode zero must agree. -/
theorem Resolves.shift (h : Resolves g N ω a' B)
    (he : ∀ i j, a i = a j ↔ a' i = a' j)
    (hd : ∀ i j, i ≠ j → D (i,j) = 0)
    (hs : ∀ i, D (i,i) = symbol (a i - a' i)) :
    Resolves g N ω a (B+D) := by
  obtain ⟨L,hl,hsk,hr⟩ := h.valid
  refine ⟨L,hl,hsk,?_⟩
  rintro e k ⟨i,j⟩
  have hh := hr e k (i,j)
  have hz : symbol (mode k ω + diff a (i,j)) =
      symbol (mode k ω + diff a' (i,j)) + D (i,i) - D (j,j) := by
    rw [hs,hs]
    simp only [symbol,diff,Complex.ofReal_add,Complex.ofReal_sub]
    ring
  rw [proj_same d he,hz,map_add,add_apply,map_add]
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,diag_left hd,diag_right hd] at hh ⊢
  linear_combination hh

/-- Large scalar centres may first be absorbed in the shell frequencies.
Only the remaining (possibly noncommuting) blocks have to pass the test. -/
theorem resolves_shifted_band {γ τ : ℝ} {φ : ℕ → ℕ}
    (h : UpTo γ τ N ω a') (hi : Function.Injective a) (hi' : Function.Injective a')
    (hp : Separated γ (diff a')) (hg : 0 < γ) (ht : 0 ≤ τ) (hn : 0 ≤ N)
    (hd : ∀ i j, i ≠ j → D (i,j) = 0)
    (hs : ∀ i, D (i,i) = symbol (a (φ i) - a' (φ i)))
    (hb : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (ha : ∀ i j, star (B (j,i)) = -B (i,j))
    (hm : ∀ i, ‖compress φ i i B‖ ≤ bandFloor γ τ N / 4) :
    Resolves (bandFloor γ τ N / 2) N ω (a ∘ φ) (B+D) :=
  (resolves_band h hi' hp hg ht hn hb ha hm).shift
    (fun _ _ => hi.eq_iff.trans hi'.eq_iff.symm) hd hs

end KAMDrift.MatrixNF

end
end

/- KAMIter.Extend -/
section

/-! Inheriting old Sylvester inverses. Only the newly admitted Fourier
modes require fresh inverses when the old band has enough margin to
pay for the change of the blocks. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {g f N M δ : ℝ} {a : ℕ → ℝ} {φ : ℕ → ℕ}
variable {A B A' B' : HS} {R : HS →L[ℂ] HS}

/-- Quantitative perturbation of one inverse, with an additive gap loss. -/
theorem SylvesterInverse.perturb (h : SylvesterInverse g δ A B R)
    (hg : 0 < g) (hf : 0 < f) (hc : f + 2*(‖A-A'‖ + ‖B-B'‖) ≤ g) :
    ∃ S, SylvesterInverse f δ A' B' S := by
  let T := sylvester δ A B
  let U := sylvester δ A' B'
  let L := R.comp (T-U)
  have hh : ‖T-U‖ ≤ ‖A-A'‖ + ‖B-B'‖ := by
    simpa only [sub_self,abs_zero,zero_add] using sylvester_change δ δ A B A' B'
  have hl : ‖L‖ < 1 := by
    apply lt_of_le_of_lt ((R.opNorm_comp_le _).trans
      (mul_le_mul h.bound hh (norm_nonneg _) (by positivity)))
    rw [div_mul_eq_mul_div,div_lt_iff₀ hg]
    linarith
  let e := Units.oneSub L hl
  let Q : HS →L[ℂ] HS := ↑e⁻¹
  have hq (X : HS) : Q (X - L X) = X ∧ Q X - L (Q X) = X := by
    constructor
    · change (↑e⁻¹ * (↑e : HS →L[ℂ] HS)) X = X
      rw [Units.inv_mul]
      rfl
    · change ((↑e : HS →L[ℂ] HS) * ↑e⁻¹) X = X
      rw [Units.mul_inv]
      rfl
  have eq (X : HS) : X - L X = R (U X) := by
    change X - R (sylvester δ A B X - U X) = _
    rw [map_sub,h.left,sub_sub_cancel]
  let S := Q.comp R
  have right (X : HS) : U (S X) = X := by
    have hr := (hq (R X)).2
    rw [eq] at hr
    have ht := congrArg T hr
    change sylvester δ A B (R (U (S X))) = sylvester δ A B (R X) at ht
    simpa only [h.right] using ht
  refine ⟨S,?_,fun X => ?_,right⟩
  · apply S.opNorm_le_bound (by positivity)
    intro X
    have bound (Y : HS) : g*‖Y‖ ≤ 2*‖T Y‖ := by
      have hY := h.estimate (sylvester δ A B Y)
      rw [h.left,div_mul_eq_mul_div,le_div_iff₀ hg,mul_comm] at hY
      exact hY
    have hu := ((T-U).le_opNorm (S X)).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    rw [sub_apply,right] at hu
    have hn := (norm_sub_norm_le (T (S X)) X).trans hu
    rw [div_mul_eq_mul_div,le_div_iff₀ hf]
    linarith [bound (S X),mul_le_mul_of_nonneg_right hc (norm_nonneg (S X))]
  change Q (R (U X)) = X
  rw [← eq,(hq X).1]

variable {ι : Type} {u : ι → ℝ} {P Q : ι → HS}
variable {S : Mode d → ι → ι → HS →L[ℂ] HS}

/-- Supply Sylvester inverses only for modes strictly above the previous cutoff. -/
theorem BandSolution.extend (h : BandSolution g N ω u P S)
    (hf : 0 < f) (hc : ∀ i j, f + 2*(‖P i - Q i‖ + ‖P j - Q j‖) ≤ g)
    (fresh : ∀ k i j, activeBlock M k i j → N < length₁ k →
      ∃ L, SylvesterInverse f (offset ω u k i j) (Q i) (Q j) L) :
    ∃ S', BandSolution f M ω u Q S' := by
  classical
  have ex (k : Mode d) (i j : ι) :
      ∃ L : HS →L[ℂ] HS,
        (activeBlock M k i j → SylvesterInverse f (offset ω u k i j) (Q i) (Q j) L) ∧
        (¬activeBlock M k i j → L = 0) := by
    by_cases hk : activeBlock M k i j
    · have H : ∃ L, SylvesterInverse f (offset ω u k i j) (Q i) (Q j) L := by
        rcases le_or_gt (length₁ k) N with hold|hnew
        · exact (h.active k i j ⟨hold,hk.2⟩).perturb h.pos hf (hc i j)
        exact fresh k i j hk hnew
      obtain ⟨L,hL⟩ := H
      exact ⟨L,fun _ => hL,fun hn => (hn hk).elim⟩
    exact ⟨0,fun he => (hk he).elim,fun _ => rfl⟩
  choose S' hS' using ex
  exact ⟨S',hf,fun k i j => (hS' k i j).1,fun k i j => (hS' k i j).2⟩

/-- A change of size ε costs at most 4ε in the block gap. -/
theorem BandSolution.extend_shifted {T : Mode d → ℕ → ℕ → HS →L[ℂ] HS}
    (h : BandSolution g N ω a (shifted φ B) T)
    (hf : 0 < f) (hc : f + 4*‖B-B'‖ ≤ g)
    (fresh : ∀ k i j, activeBlock M k i j → N < length₁ k →
      ∃ L, SylvesterInverse f (offset ω a k i j) (shifted φ B' i) (shifted φ B' j) L) :
    ∃ T', BandSolution f M ω a (shifted φ B') T' := by
  have hb (i : ℕ) : ‖shifted φ B i - shifted φ B' i‖ ≤ ‖B-B'‖ := by
    rw [shifted,shifted,neg_sub_neg,norm_sub_rev,← compress_sub]
    exact compress_bound _ _ _ _
  exact h.extend hf (fun i j => by linarith [hb i,hb j]) fresh

/-- Combined block certificate and full inverse for the next step. -/
theorem BandSolution.extend_resolves {T : Mode d → ℕ → ℕ → HS →L[ℂ] HS}
    (h : BandSolution g N ω a (shifted φ B) T)
    (hi : Function.Injective a) (hb : ∀ i j, φ i ≠ φ j → B' (i,j) = 0)
    (ha : ∀ i j, star (B' (j,i)) = -B' (i,j)) (hm : 0 ≤ M)
    (hf : 0 < f) (hc : f + 4*‖B-B'‖ ≤ g)
    (fresh : ∀ k i j, activeBlock M k i j → N < length₁ k →
      ∃ L, SylvesterInverse f (offset ω a k i j) (shifted φ B' i) (shifted φ B' j) L) :
    (∃ T', BandSolution f M ω a (shifted φ B') T') ∧
      Resolves (f/2) M ω (a ∘ φ) B' := by
  obtain ⟨T',h'⟩ := h.extend_shifted hf hc fresh
  exact ⟨⟨T',h'⟩,h'.resolves hi hb ha hm⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Inheritance -/
section

/-! A margin for moving inverses on the iteration ladder. At each round
old modes are propagated by perturbation and only the incoming band
needs a new Sylvester test. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {ρ γ τ M : ℝ} {a : ℕ → ℝ} {φ : ℕ → ℕ}
variable {B : HS} {N g f : ℝ}

theorem Resolves.weaken (h : Resolves g N ω a B) (hf : 0 < f) (hle : f ≤ g) :
    Resolves f N ω a B := by
  obtain ⟨L,hL,hsk,hr⟩ := h.valid
  exact ⟨⟨L,hL.trans (by simpa only [one_div] using one_div_le_one_div_of_le hf hle),hsk,hr⟩⟩

namespace Ladder

variable (p : Ladder ρ γ τ M)

def margin (n : ℕ) := 2*p.gap n + 16*p.cap n

theorem margin_bounds (n : ℕ) :
    2*p.gap n ≤ p.margin n ∧ p.margin n ≤ 3*p.gap n := by
  have hc := p.fee_bound n
  rw [fee,inv_mul_le_iff₀ (p.gap_pos _)] at hc
  unfold margin
  constructor <;> linarith [p.pos n]

theorem margin_step (ht : 0 ≤ τ) (hm : Monotone p.cutAt) (n : ℕ) :
    p.margin (n+1) + 8*p.cap n ≤ p.margin n := by
  have hg : p.gap (n+1) ≤ p.gap n := by
    exact div_le_div_of_nonneg_left p.hg.le
      (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn n)) _)
      (Real.rpow_le_rpow (by linarith [p.nn n]) (by linarith [hm (Nat.le_succ n)]) ht)
  have he : p.fee (n+1) = p.fee n * (1/2) := by
    rw [p.fee_eq,p.fee_eq n,pow_succ,mul_assoc]
  have hcap (j : ℕ) : p.gap j * p.fee j = p.cap j := by
    rw [fee,mul_inv_cancel_left₀ (p.gap_pos _).ne']
  have hc := mul_le_mul_of_nonneg_right hg (p.fee_nn (n+1))
  rw [hcap,he,← mul_assoc,hcap] at hc
  unfold margin
  linarith

/-- Certify the full moving inverse at all rounds of a sequence satisfying
the step bound. No repeated tests on previously admitted modes. -/
theorem inherited {C : ℕ → HS}
    (ht : 0 ≤ τ) (hm : Monotone p.cutAt)
    (hi : Function.Injective a)
    (hb : ∀ n i j, φ i ≠ φ j → C n (i,j) = 0)
    (ha : ∀ n i j, star (C n (j,i)) = -C n (i,j))
    (hc : ∀ n, ‖C (n+1) - C n‖ ≤ 2*p.cap n)
    (first : ∃ T, BandSolution (p.margin 0) (p.cutAt 0) ω a (shifted φ (C 0)) T)
    (fresh : ∀ n k i j, activeBlock (p.cutAt (n+1)) k i j → p.cutAt n < length₁ k →
      ∃ L, SylvesterInverse (p.margin (n+1)) (offset ω a k i j)
        (shifted φ (C (n+1)) i) (shifted φ (C (n+1)) j) L) (n : ℕ) :
    Resolves (p.gap n) (p.cutAt n) ω (a ∘ φ) (C n) := by
  have hall (m : ℕ) :
      ∃ T, BandSolution (p.margin m) (p.cutAt m) ω a (shifted φ (C m)) T := by
    induction m with
    | zero => exact first
    | succ m ih =>
      obtain ⟨T,H⟩ := ih
      have hpos : 0 < p.margin (m+1) := by
        linarith [(p.margin_bounds (m+1)).1,p.gap_pos (m+1)]
      apply H.extend_shifted hpos _ (fresh m)
      rw [norm_sub_rev]
      linarith [p.margin_step ht hm m,hc m]
  obtain ⟨_,H⟩ := hall n
  exact (H.resolves hi (hb n) (ha n) (p.nn n)).weaken (p.gap_pos n)
    (by linarith [(p.margin_bounds n).1])

end Ladder
end KAMDrift.MatrixNF

end
end

/- KAMIter.Natural -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {p : Ladder ρ γ τ M} {n : ℕ} {φ : ℕ → ℕ}

def Pass (u : Round p ω a F n) := Resolves (p.gap n) (p.cutAt n) ω a u.target

/-- One step of the original, unmodified equation. -/
theorem take_step (u : Round p ω a F n) (h : Pass u) :
    ∃ v : Round p ω a F (n+1), Hop u v ∧ v.source = u.source ∧
      ‖v.target-u.target-block (diff a) u.rem‖ ≤ 9*(p.gap n)⁻¹*(p.cap n)^2 := by
  obtain ⟨C,H,R,j⟩ := moving_step h (p.gap_pos _) (p.nn _) (p.width_pos _)
    (p.drop n) u.hw u.ha u.hm ((p.fee_bound n).trans (by norm_num))
  have c := j.conjugacy _ (half_pos p.hr) (p.room _)
  let v : Round p ω a F (n+1) :=
    ⟨u.source,u.target+C,R,Function.update u.hist n H,u.left,u.right.add ⟨j.off,j.skew⟩,
      j.residual,j.residualAnti,j.small.trans (p.next n),by
        rw [chain_push]
        exact u.law.step c (continuousOn_const.add (wiener_cont u.hw (p.room _)))
          (continuousOn_const.add (wiener_cont j.residual (p.room _)))⟩
  refine ⟨v,?_,rfl,?_⟩
  · constructor
    · exact fun _ h0 => Function.update_of_ne h0.ne _ _
    · simp only [v,sub_self,norm_zero]; exact mul_nonneg zero_le_two (p.pos _)
    · simpa only [v,add_sub_cancel_left] using j.bound
    · simpa only [v,Function.update_self] using c.equation.1
    · simpa only [v,Function.update_self] using c.periodic
    · simpa only [v,Function.update_self] using j.unitary
    · simp only [v,Function.update_self]; exact c.close
  · simpa only [v,add_sub_cancel_left] using j.expansion

def advance (u : Round p ω a F n) (h : Pass u) := (take_step u h).choose

/-- Only finite prefixes reached from the given data, stopping if a test fails. -/
inductive Visit (p : Ladder ρ γ τ M) (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d) :
    (n : ℕ) → Round p ω a F n → Prop
  | start (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) :
      Visit p ω a F 0 (initial p ω a hf ha hm)
  | next {n : ℕ} {u : Round p ω a F n} (old : Visit p ω a F n u) (pass : Pass u) :
      Visit p ω a F (n+1) (advance u pass)

def Tests (p : Ladder ρ γ τ M) (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d) :=
  ∀ n u, Visit p ω a F n u → Pass u

def ExactBlocks (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d) (ρ M c : ℝ) :=
  ∃ B T, Kept a B ∧ ‖B‖ ≤ 4*M ∧ BlockFlow ω a (synth F) B T (ρ/2) c

theorem moving_kam (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (h : Tests p ω a F) : ExactBlocks ω a F ρ M (16*p.fee 0) := by
  let u := initial p ω a hf ha hm
  have step (n) (v : Round p ω a F n) (hv : Visit p ω a F n v) :
      ∃ w : Round p ω a F (n+1), Visit p ω a F (n+1) w ∧ Hop v w ∧ w.source = v.source := by
    have he := h n v hv
    have hw := (take_step v he).choose_spec
    exact ⟨advance v he,hv.next he,hw.1,hw.2.1⟩
  obtain ⟨v,hv,_,hj⟩ := run_rounds (Visit p ω a F) (fun _ v w => Hop v w ∧ w.source = v.source)
    u (.start hf ha hm) step
  obtain ⟨A,B,T,hA,_,_,hb,_,hM,_,hT⟩ := product_limit hf v (by rw [hv];rfl)
    (by rw [hv];rfl) (fun n => (hj n).1)
  have he (n : ℕ) : (v n).source = 0 := by
    induction n with
    | zero => rw [hv]; rfl
    | succ n ih => exact (hj n).2.trans ih
  have hz : A = 0 := tendsto_nhds_unique hA
    (tendsto_const_nhds.congr (fun n => (he n).symm))
  simp only [hz,sub_zero] at hT
  exact ⟨B,T,hb,hM,hT⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Incoming -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {p : Ladder ρ γ τ M} {n : ℕ} {φ : ℕ → ℕ}

def Enters (p : Ladder ρ γ τ M) (n : ℕ) (k : Mode d) :=
  length₁ k ≤ p.cutAt n ∧ ∀ m < n, p.cutAt m < length₁ k

theorem Enters.unique {m : ℕ} {k : Mode d} (hn : Enters p n k) (hm : Enters p m k) :
    n = m := by
  rcases lt_trichotomy n m with h | e | h
  · exact (not_lt.mpr hn.1 (hm.2 n h)).elim
  · exact e
  exact (not_lt.mpr hm.1 (hn.2 m h)).elim

def Incoming (p : Ladder ρ γ τ M) (ω : Frequency d) (a : ℕ → ℝ)
    (φ : ℕ → ℕ) (F : MatrixData d) : Prop :=
  ∀ n u, Visit p ω (a ∘ φ) F n u → ∀ k : Mode d, k ≠ 0 → Enters p n k →
    ∀ i j, ∃ L, SylvesterInverse (p.margin n) (offset ω a k i j)
      (shifted φ u.target i) (shifted φ u.target j) L

theorem Ladder.margin_pos (p : Ladder ρ γ τ M) (n : ℕ) : 0 < p.margin n :=
  (mul_pos zero_lt_two (p.gap_pos n)).trans_le (p.margin_bounds n).1

theorem Ladder.margin_le (p : Ladder ρ γ τ M) (ht : 0 ≤ τ) (n : ℕ) :
    p.margin n ≤ 3*γ := by
  apply (p.margin_bounds n).2.trans
  exact mul_le_mul_of_nonneg_left (div_le_self p.hg.le
    (Real.one_le_rpow (le_add_of_nonneg_right (p.nn n)) ht)) (by norm_num)

theorem Incoming.band (h : Incoming p ω a φ F) (ht : 0 ≤ τ)
    (hm : Monotone p.cutAt) (hp : ∀ i j, i ≠ j → 3*γ ≤ |a i - a j|)
    {u : Round p ω (a ∘ φ) F n} (hv : Visit p ω (a ∘ φ) F n u) :
    ∃ T, BandSolution (p.margin n) (p.cutAt n) ω a (shifted φ u.target) T := by
  classical
  induction hv with
  | start hf ha hs =>
    let U := initial p ω (a ∘ φ) hf ha hs
    have ex (k : Mode d) (i j : ℕ) :
        ∃ L : HS →L[ℂ] HS,
          (activeBlock (p.cutAt 0) k i j → SylvesterInverse (p.margin 0) (offset ω a k i j)
            (shifted φ U.target i) (shifted φ U.target j) L) ∧
          (¬activeBlock (p.cutAt 0) k i j → L = 0) := by
      by_cases hk : activeBlock (p.cutAt 0) k i j
      · suffices ∃ L, SylvesterInverse (p.margin 0) (offset ω a k i j)
            (shifted φ U.target i) (shifted φ U.target j) L by
          obtain ⟨L,hL⟩ := this
          exact ⟨L,fun _ => hL,fun hn => (hn hk).elim⟩
        by_cases he : k = 0
        · subst k
          have hij := hk.2.resolve_left (not_not.mpr rfl)
          apply sylvester_inverse (p.margin_pos 0)
          · simpa [offset,mode] using (p.margin_le ht 0).trans (hp i j hij)
          have h0 (l : ℕ) : ‖shifted φ U.target l‖ ≤ 0 := by
            rw [shifted,norm_neg]
            exact (compress_bound _ _ _ _).trans_eq (norm_zero)
          linarith [h0 i,h0 j,p.margin_pos 0]
        exact h 0 U (.start hf ha hs) k he ⟨hk.1,fun _ hl => (Nat.not_lt_zero _ hl).elim⟩ i j
      exact ⟨0,fun he => (hk he).elim,fun _ => rfl⟩
    choose T hT using ex
    exact ⟨T,p.margin_pos 0,fun k i j => (hT k i j).1,fun k i j => (hT k i j).2⟩
  | @next n u old pass ih =>
    obtain ⟨_,hT⟩ := ih
    apply hT.extend_shifted (p.margin_pos _)
    · have hd : ‖(advance u pass).target-u.target‖ ≤ 2*p.cap n :=
        (take_step u pass).choose_spec.1.right
      rw [norm_sub_rev]
      linarith [p.margin_step ht hm n]
    intro k i j hk hn
    have hnz : k ≠ 0 := by
      intro he
      subst k
      simp [length₁] at hn
      exact (not_lt.mpr (p.nn _)) hn
    exact h _ _ (old.next pass) k hnz ⟨hk.1,fun m he =>
      (hm (Nat.le_of_lt_succ he)).trans_lt hn⟩ i j

theorem incoming_kam (h : Incoming p ω a φ F) (ht : 0 ≤ τ)
    (hn : Monotone p.cutAt) (hi : Function.Injective a)
    (hp : ∀ i j, i ≠ j → 3*γ ≤ |a i - a j|)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) :
    ExactBlocks ω (a ∘ φ) F ρ M (16*p.fee 0) := by
  apply moving_kam (p:=p) hf ha hm
  intro n u hv
  obtain ⟨T,hT⟩ := h.band ht hn hp hv
  exact (hT.resolves hi (fun i j hne => u.right.off i j (fun he => hne (hi he)))
    u.right.skew (p.nn n)).weaken (p.gap_pos n) (by linarith [(p.margin_bounds n).1])

end KAMDrift.MatrixNF

end
end

/- KAMIter.Chart -/
section

/-! Exact Sylvester inversion in isometric spectral coordinates. The left
and right bases may be unrelated. The branch maps need not be injective. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite

def Chart {ι : Type} (a b : ℝ) (A B : HS) (u v : ι → ℝ) : Prop :=
  ∃ (e : HS ≃ₗᵢ[ℂ] HS) (l r : ℕ × ℕ → ι), ∀ X : HS, ∀ p,
    e (exchange A B X) p = symbol ((u (l p) - a) - (v (r p) - b)) * e X p

namespace Chart

variable {ι : Type} {a b g t : ℝ} {A B : HS} {u v : ι → ℝ}

private theorem multiplier (q : ℕ × ℕ → ℝ) (hg : 0 < g) (hd : ∀ p, g ≤ |q p|) :
    ∃ L : HS →L[ℂ] HS, ‖L‖ ≤ g⁻¹ ∧ ∀ X : HS, ∀ p, L X p = X p / symbol (q p) := by
  let f (X : HS) (p : ℕ × ℕ) := X p / symbol (q p)
  have hp := inv_nonneg.mpr hg.le
  have hb (X : HS) (p) : ‖f X p‖ ≤ g⁻¹ * ‖X p‖ := by
    rw [inv_mul_eq_div]
    exact norm_solve hg (hd p) _
  let m (X : HS) : HS := ⟨f X,mem_bound hp (hb X)⟩
  have hm (X : HS) : ‖m X‖ ≤ g⁻¹ * ‖X‖ := norm_bound hp (hb X)
  let L : HS →L[ℂ] HS := LinearMap.mkContinuous
    { toFun := m
      map_add' := by
        intro X Y
        apply lp.ext
        funext p
        change (X p + Y p) / symbol (q p) = X p / symbol (q p) + Y p / symbol (q p)
        exact add_div _ _ _
      map_smul' := by
        intro c X
        apply lp.ext
        funext p
        change c * X p / symbol (q p) = c * (X p / symbol (q p))
        exact mul_div_assoc _ _ _ } g⁻¹ hm
  exact ⟨L,L.opNorm_le_bound hp hm,fun _ _ => rfl⟩

/-- The exact spectral test gives the sharper bound 1/g. -/
theorem solve_sharp (h : Chart a b A B u v) (hg : 0 < g)
    (hd : ∀ i j, g ≤ |t + (u i - v j)|) :
    ∃ R, SylvesterInverse g (t + (a-b)) A B R ∧ ‖R‖ ≤ g⁻¹ := by
  obtain ⟨e,l,r,he⟩ := h
  let q := fun p => t + (u (l p) - v (r p))
  have hq (p) : g ≤ |q p| := hd _ _
  have hne (p) := symbol_ne_zero hg (hq p)
  have hs (X : HS) (p) :
      e (sylvester (t+(a-b)) A B X) p = symbol (q p) * e X p := by
    change e (symbol (t+(a-b)) • X + exchange A B X) p = _
    rw [map_add,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he]
    simp only [q,symbol,Complex.ofReal_add,Complex.ofReal_sub]
    ring
  obtain ⟨L,hL,hp⟩ := multiplier q hg hq
  let R := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hR (X) : R X = e.symm (L (e X)) := rfl
  have hb : ‖R‖ ≤ g⁻¹ := by
    apply R.opNorm_le_bound (inv_nonneg.mpr hg.le)
    intro X
    rw [hR,e.symm.norm_map]
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq
      (by rw [e.norm_map]))
  refine ⟨R,⟨hb.trans ?_,?_,?_⟩,hb⟩
  · rw [← one_div]
    exact div_le_div_of_nonneg_right one_le_two hg.le
  · intro X
    apply e.injective
    apply lp.ext
    funext p
    rw [hR,e.apply_symm_apply,hp,hs,mul_div_cancel_left₀ _ (hne p)]
  intro X
  apply e.injective
  apply lp.ext
  funext p
  rw [hs,hR,e.apply_symm_apply,hp,mul_div_cancel₀ _ (hne p)]

theorem solve (h : Chart a b A B u v) (hg : 0 < g) (hd : ∀ i j, g ≤ |t + (u i - v j)|) :
    ∃ R, SylvesterInverse g (t + (a-b)) A B R := by
  obtain ⟨R,hr,_⟩ := h.solve_sharp hg hd
  exact ⟨R,hr⟩

private def inCols (U : V ≃ₗᵢ[ℂ] V) (X : HS) :=
  leftHS U.toContinuousLinearEquiv.toContinuousLinearMap X

private theorem col_apply (U : V ≃ₗᵢ[ℂ] V) (X : HS) (j : ℕ) :
    row (transHS (inCols U X)) j = U (row (transHS X) j) := rfl

private theorem cols_inv (U : V ≃ₗᵢ[ℂ] V) (X : HS) :
    inCols U.symm (inCols U X) = X := by
  apply mv_injective
  ext x : 1
  rw [inCols,inCols,leftHS_apply,leftHS_apply]
  exact U.symm_apply_apply _

private theorem cols_norm (U : V ≃ₗᵢ[ℂ] V) (X : HS) : ‖inCols U X‖ = ‖X‖ := by
  have h : rowSize (transHS (inCols U X)) = rowSize (transHS X) := by
    apply lp.ext
    funext j
    change (‖row (transHS (inCols U X)) j‖ : ℂ) = (‖row (transHS X) j‖ : ℂ)
    rw [col_apply,U.norm_map]
  rw [← transHS_norm (inCols U X),← rowSize_eq,h,rowSize_eq,transHS_norm]

/-- Apply a unitary to each column. -/
def columns (U : V ≃ₗᵢ[ℂ] V) : HS ≃ₗᵢ[ℂ] HS where
  toFun := inCols U
  invFun := inCols U.symm
  left_inv := cols_inv U
  right_inv := cols_inv U.symm
  map_add' X Y := map_add (leftHS U.toContinuousLinearEquiv.toContinuousLinearMap) X Y
  map_smul' c X := map_smul (leftHS U.toContinuousLinearEquiv.toContinuousLinearMap) c X
  norm_map' := cols_norm U

private def swap : HS ≃ₗᵢ[ℂ] HS where
  toFun := transHS
  invFun := transHS
  left_inv := transHS_involutive
  right_inv := transHS_involutive
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := transHS_norm

/-- Apply a unitary to each row, considered as a vector. -/
def rows (W : V ≃ₗᵢ[ℂ] V) : HS ≃ₗᵢ[ℂ] HS :=
  (swap.trans (columns W)).trans swap

theorem rows_apply (W : V ≃ₗᵢ[ℂ] V) (X : HS) (i j : ℕ) :
    rows W X (i,j) = W (row X i) j := rfl

theorem columns_apply (U : V ≃ₗᵢ[ℂ] V) (X : HS) (i j : ℕ) :
    columns U X (i,j) = U (row (transHS X) j) i := rfl

private theorem columns_product (U : V ≃ₗᵢ[ℂ] V) (X B : HS) :
    columns U (mm X B) = mm (columns U X) B := by
  change inCols U (mm X B) = mm (inCols U X) B
  apply mv_injective
  ext x : 1
  rw [inCols,inCols,leftHS_apply,mm_apply,mm_apply,leftHS_apply]

private theorem row_product (X B : HS) (i : ℕ) :
    row (mm X B) i = mv (transHS B) (row X i) := by
  apply lp.ext
  funext j
  change mm X B (i,j) = _
  rw [mm_entry,mv_apply]
  exact tsum_congr fun k => mul_comm _ _

/-- Two separate vector-space diagonalizations induce an isometric chart
on the Hilbert–Schmidt space. Right multiplication acts on a row by the
transpose of the right block. -/
theorem of_columns_rows (U W : V ≃ₗᵢ[ℂ] V) (l r : ℕ → ι)
    (hA : ∀ (x : V) i, U (mv A x) i = symbol (u (l i) - a) * U x i)
    (hB : ∀ (x : V) j, W (mv (transHS B) x) j = symbol (v (r j) - b) * W x j) :
    Chart a b A B u v := by
  have ha (X : HS) (i : ℕ) :
      row (columns U (mm A X)) i = symbol (u (l i) - a) • row (columns U X) i := by
    apply lp.ext
    funext j
    change columns U (mm A X) (i,j) = symbol (u (l i) - a) * columns U X (i,j)
    rw [columns_apply,columns_apply]
    exact hA (row (transHS X) j) i
  refine ⟨(columns U).trans (rows W),fun p => l p.1,fun p => r p.2,?_⟩
  rintro X ⟨i,j⟩
  change rows W (columns U (exchange A B X)) (i,j) =
    symbol ((u (l i)-a)-(v (r j)-b)) * rows W (columns U X) (i,j)
  rw [exchange_apply,map_sub,map_sub,lp.coeFn_sub,Pi.sub_apply,columns_product U X B,
    rows_apply,rows_apply,rows_apply,ha,row_product,map_smul,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,hB]
  simp only [symbol,Complex.ofReal_sub]
  ring

private def conjugated (W : V ≃ₗᵢ[ℂ] V) : V ≃ₗᵢ[ℂ] V where
  toFun x := star (W (star x))
  invFun x := star (W.symm (star x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' c x := by simp [star_smul]
  norm_map' x := by simp

private theorem adjoint_rule (h : ∀ i j, star (B (j,i)) = -B (i,j)) (x : V) :
    star (mv (transHS B) x) = -mv B (star x) := by
  apply lp.ext
  funext i
  rw [lp.star_apply,mv_apply,tsum_star,lp.coeFn_neg,Pi.neg_apply,mv_apply,← tsum_neg]
  apply tsum_congr
  intro j
  rw [star_mul,transHS_apply,h,lp.star_apply,mul_neg,mul_comm]

/-- Independent unitary diagonalizations of the two skew blocks suffice.
Complex conjugation converts the right basis to the required row action. -/
theorem of_unitaries (U W : V ≃ₗᵢ[ℂ] V) (l r : ℕ → ι)
    (hA : ∀ (x : V) i, U (mv A x) i = symbol (u (l i) - a) * U x i)
    (hB : ∀ (x : V) j, W (mv B x) j = symbol (v (r j) - b) * W x j)
    (hb : ∀ i j, star (B (j,i)) = -B (i,j)) : Chart a b A B u v := by
  apply of_columns_rows U (conjugated W) l r hA
  intro x j
  change star (W (star (mv (transHS B) x)) j) =
    symbol (v (r j) - b) * star (W (star x) j)
  rw [adjoint_rule hb,map_neg,lp.coeFn_neg,Pi.neg_apply,hB,star_neg,star_mul]
  simp [symbol,mul_comm]

/-- In the original coordinate basis no change of variables is needed.
Repeated branch labels also account for zero-padded directions. -/
theorem of_diagonal (l r : ℕ → ι)
    (hA : ∀ i j, A (i,j) = if i = j then symbol (u (l i) - a) else 0)
    (hB : ∀ i j, B (i,j) = if i = j then symbol (v (r j) - b) else 0) :
    Chart a b A B u v := by
  apply of_columns_rows (LinearIsometryEquiv.refl ℂ V) (LinearIsometryEquiv.refl ℂ V) l r
  · intro x i
    change mv A x i = symbol (u (l i)-a) * x i
    rw [mv_apply,tsum_eq_single i]
    · simp [hA]
    intro j hj
    rw [hA,if_neg (Ne.symm hj),zero_mul]
  intro x j
  change mv (transHS B) x j = symbol (v (r j)-b) * x j
  rw [mv_apply,tsum_eq_single j]
  · simp [transHS_apply,hB]
  intro i hi
  rw [transHS_apply,hB,if_neg hi,zero_mul]

/-- Extend the eigenvector identities on the coordinate basis by density. -/
private theorem diagonalized (E : V ≃ₗᵢ[ℂ] V) (d : ℕ → ℝ)
    (h : ∀ i, mv A (E (lp.single 2 i 1)) = symbol (d i) • E (lp.single 2 i 1))
    (x : V) (i : ℕ) : E.symm (mv A x) i = symbol (d i) * E.symm x i := by
  let S := E.toContinuousLinearEquiv.toContinuousLinearMap
  let T := E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := ((atSite i).comp T).comp ((mv A).comp S)
  let R := symbol (d i) • atSite i
  have hh : L = R := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro j
    apply ContinuousLinearMap.ext
    intro z
    change E.symm (mv A (E (lp.single 2 j z))) i = symbol (d i) * (lp.single 2 j z : V) i
    have hz : (lp.single 2 j z : V) = z • (lp.single 2 j 1 : V) := by
      apply lp.ext
      funext k
      by_cases hj : k = j
      · subst k
        simp
      rw [lp.single_apply_ne _ _ _ hj,lp.coeFn_smul,Pi.smul_apply,
        lp.single_apply_ne _ _ _ hj,smul_zero]
    rw [hz,map_smul,map_smul,h,map_smul,map_smul,E.symm_apply_apply]
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hj : i = j
    · subst j
      ring
    rw [lp.single_apply_ne _ _ _ hj]
    ring
  have hx := DFunLike.congr_fun hh (E.symm x)
  change E.symm (mv A (E (E.symm x))) i = symbol (d i) * E.symm x i at hx
  rwa [E.apply_symm_apply] at hx

/-- A pair of orthonormal eigenbases, expressed as unitary maps from
coordinate vectors, supplies the spectral chart. Only the eigenvector
identities on the basis elements are required. -/
theorem of_eigenbases (E F : V ≃ₗᵢ[ℂ] V) (l r : ℕ → ι)
    (hA : ∀ i, mv A (E (lp.single 2 i 1)) = symbol (u (l i)-a) • E (lp.single 2 i 1))
    (hB : ∀ j, mv B (F (lp.single 2 j 1)) = symbol (v (r j)-b) • F (lp.single 2 j 1))
    (hb : ∀ i j, star (B (j,i)) = -B (i,j)) : Chart a b A B u v :=
  of_unitaries E.symm F.symm l r (diagonalized E (fun i => u (l i)-a) hA)
    (diagonalized F (fun j => v (r j)-b) hB) hb

end Chart
end KAMDrift.MatrixNF

end
end

/- KAMIter.SplitLoss -/
section

/-! Counting resonances between two moving branches of a split spectrum.
The representative (0,0) covers *all* sufficiently high diagonal pairs.
Lower pairs are shifted to positive coordinates, keeping the original count. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D u γ : ℝ}
variable {b c : Frequency d → ℕ → ℝ}

theorem length_one {k : Mode d} (hk : k ≠ 0) : 1 ≤ length₁ k := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have h : (1 : ℝ) ≤ |(k j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact h.trans (Finset.single_le_sum (f := fun i => |(k i:ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

private def splitRep (b c : Frequency d → ℕ → ℝ) (ω : Frequency d) : ℕ × ℕ → ℝ
  | (i+1,j+1) => b ω i - c ω j
  | _ => 0

theorem split_slow (hb : Regular b) (hc : Regular c) (i j : ℕ) :
    SlowShift (fun ω => b ω i - c ω j) := by
  intro ω ν
  change |b ω i - c ω j - (b ν i - c ν j)| ≤ _
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (hb.slow _ _ _) (hc.slow _ _ _)).trans_eq (by ring))

private theorem rep_slow (hb : Regular b) (hc : Regular c) (p : ℕ × ℕ) :
    SlowShift (fun ω => splitRep b c ω p) := by
  rcases p with ⟨_|i,_|j⟩
  · intro ω ν; simp only [splitRep,sub_self,abs_zero]; positivity
  · intro ω ν; simp only [splitRep,sub_self,abs_zero]; positivity
  · intro ω ν; simp only [splitRep,sub_self,abs_zero]; positivity
  · exact split_slow hb hc i j

private theorem split_growth (hb : Regular b) (hc : Regular c) (ω : Frequency d)
    {i j : ℕ} (hne : i ≠ j) :
    ((max i j : ℕ) : ℝ)+1 ≤ |b ω i - c ω j| + 1/2 := by
  have h {f g : Frequency d → ℕ → ℝ} (hf : Regular f) (hg : Regular g)
      (r s : ℕ) (hrs : s < r) : (r:ℝ)+1 ≤ |f ω r - g ω s| + 1/2 := by
    have he : (s:ℝ)+1 ≤ r := by exact_mod_cast hrs
    have hl := (abs_le.mp (hf.near ω r)).1
    have hu := (abs_le.mp (hg.near ω s)).2
    nlinarith [le_abs_self (f ω r - g ω s),sq_le_sq' (by linarith : -(r:ℝ) ≤ s+1) he]
  rcases lt_or_gt_of_ne hne with hij|hij
  · rw [max_eq_right hij.le,abs_sub_comm]; exact h hc hb j i hij
  · rw [max_eq_left hij.le]; exact h hb hc i j hij

private theorem split_representative (hb : Regular b) (hc : Regular c)
    (hD : 0 ≤ D) (hu : 0 ≤ u) (hg : 0 < γ) (h1 : γ ≤ 1/2)
    {k : Mode d} {ω : Frequency d} (hk : k ≠ 0)
    (hω : ω ∈ Metric.closedBall (0 : Frequency d) D)
    (hdec : ∀ i, |b ω i - c ω i| * ((i:ℝ)+1)^u ≤ γ)
    (i j : ℕ) (hr : |mode k ω + (b ω i - c ω j)| * length₁ k ^ u < γ) :
    ∃ p ∈ pairs D k, |mode k ω + splitRep b c ω p| * length₁ k ^ u < 2*γ := by
  have hL := length_one hk
  have hl := zero_le_one.trans hL
  have hDL := mul_nonneg hD hl
  have hm (r s : ℕ) (he : ((max r s : ℕ):ℝ)+1 ≤ (D+2)*length₁ k) :
      (r,s) ∈ pairs D k := by
    have hn : max r s + 1 ≤ ⌊(D+2)*length₁ k⌋₊ := Nat.le_floor (by exact_mod_cast he)
    simp only [pairs,Finset.mem_product,Finset.mem_range]
    omega
  by_cases hbig : i = j ∧ length₁ k ≤ (i:ℝ)+1
  · obtain ⟨rfl,hidx⟩ := hbig
    refine ⟨(0,0),hm _ _ (by simp; linarith),?_⟩
    simp only [splitRep,add_zero]
    have hh := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl hidx hu)
      (abs_nonneg _)).trans (hdec _)
    have ht : |mode k ω| ≤ |mode k ω + (b ω i - c ω i)| + |b ω i - c ω i| := by
      simpa only [add_sub_cancel_right] using
        abs_sub (mode k ω + (b ω i - c ω i)) (b ω i - c ω i)
    apply (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hl u)).trans_lt
    rw [add_mul,two_mul]
    exact add_lt_add_of_lt_of_le hr hh
  refine ⟨(i+1,j+1),hm _ _ ?_,show |mode k ω + (b ω i - c ω j)| * length₁ k ^ u < 2*γ
    by linarith only [hr,hg]⟩
  rw [show max (i+1) (j+1) = max i j + 1 by omega, Nat.cast_succ]
  by_cases hij : i = j
  · subst j
    rw [max_self]
    have hs : (i:ℝ)+1 < length₁ k := lt_of_not_ge fun h => hbig ⟨rfl,h⟩
    linarith
  have hs : |mode k ω + (b ω i - c ω j)| ≤ 1/2 :=
    (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hL hu)).trans (hr.le.trans h1)
  have hw : ‖ω‖ ≤ D := by simpa using hω
  have hmode : |mode k ω| ≤ length₁ k * D := by
    have hh : |mode k ω| ≤ length₁ k * ‖ω‖ := by simpa [mode] using mode_sub_le k ω 0
    exact hh.trans (mul_le_mul_of_nonneg_left hw hl)
  have hp : |b ω i - c ω j| ≤ length₁ k * D + 1/2 := by
    calc
      _ = |(mode k ω + (b ω i - c ω j)) - mode k ω| := by rw [add_sub_cancel_left]
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  linarith only [split_growth hb hc ω hij,hp,hL]

variable {Ω : Set (Frequency (n+1))}

theorem split_slab {f g : Frequency (n+1) → ℕ → ℝ}
    (hf : Regular f) (hg' : Regular g) (hD : 0 ≤ D)
    (hu : 0 ≤ u) (hg : 0 < γ) (h1 : γ ≤ 1/2)
    (hw : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hdec : ∀ ω ∈ Ω, ∀ i, |f ω i - g ω i| * ((i:ℝ)+1)^u ≤ γ)
    (k : Mode (n+1)) (hk : k ≠ 0) :
    volume {ω ∈ Ω | ∃ i j, |mode k ω + (f ω i - g ω j)| * (length₁ k)^u < γ} ≤
      ENNReal.ofReal ((D+2)^2 * rayCost n D * (2*γ) * (length₁ k)^(-(u-1))) := by
  let E (ij : ℕ × ℕ) := {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      |mode k ω + splitRep f g ω ij| * (length₁ k)^u < 2*γ}
  have hL := zero_lt_one.trans_le (length_one hk)
  have hC : 0 ≤ rayCost n D := by unfold rayCost; positivity
  let b := rayCost n D * (2*γ) * (length₁ k)^(-(u+1))
  have hb : 0 ≤ b := by unfold b; positivity
  have hc (ij : ℕ × ℕ) : volume (E ij) ≤ ENNReal.ofReal b :=
    moving_slab hD (by positivity) u k hk (rep_slow hf hg' ij)
  have sub : {ω ∈ Ω | ∃ i j, |mode k ω + (f ω i - g ω j)| * (length₁ k)^u < γ} ⊆
      ⋃ ij ∈ pairs D k, E ij := by
    rintro ω ⟨hω,i,j,hp⟩
    have hball : ω ∈ Metric.closedBall (0 : Frequency (n+1)) D := by
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hD]
      intro j
      simpa using hw ω hω j
    obtain ⟨l,hl,he⟩ := split_representative hf hg' hD hu hg h1 hk hball (hdec ω hω) i j hp
    exact Set.mem_iUnion₂.mpr ⟨l,hl,hball,he⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ E).trans ?_)
  refine (Finset.sum_le_sum (fun ij _ => hc ij)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul' hb]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_pairs hD hk) hb).trans_eq ?_)
  have hpow : length₁ k ^ (2 : ℕ) * length₁ k ^ (-(u+1)) = length₁ k ^ (-(u-1)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hL]
    push_cast
    ring_nf
  unfold b
  rw [← hpow]
  ring

variable {f g : Mode (n+1) → Frequency (n+1) → ℕ → ℝ}

/-- The two branches can be selected separately at the first scale of each
mode. Same-shell decay need only hold in the parameter set being measured.
No additional power of the Fourier length is needed. -/
theorem split_charged_loss_on (hf : ∀ k, Regular (f k)) (hg' : ∀ k, Regular (g k))
    (hD : 0 ≤ D) (hu : (n:ℝ)+2 < u) (hg : 0 < γ) (h1 : γ ≤ 1/2)
    (hw : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hdec : ∀ k, ∀ ω ∈ Ω, ∀ i, |f k ω i - g k ω i| * ((i:ℝ)+1)^u ≤ γ) :
    volume {ω ∈ Ω | ¬ Charged γ u ω (fun k x p => f k x p.1 - g k x p.2)} ≤
      ENNReal.ofReal (2 * pairCost n D u * γ) := by
  have ht' : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun k : Mode (n+1) => (length₁ k)^(-(u-1))) := by
    have h := Resonance.lattice_summable (Nat.succ_pos n) (τ := u-1-1)
      (by push_cast; linarith)
    simpa only [sub_add_cancel] using h
  let E (k : Mode (n+1)) := {ω ∈ Ω |
    k ≠ 0 ∧ ∃ i j, |mode k ω + (f k ω i - g k ω j)| * (length₁ k)^u < γ}
  have sub : {ω ∈ Ω | ¬ Charged γ u ω (fun k x p => f k x p.1 - g k x p.2)} ⊆
      ⋃ k, E k := by
    rintro ω ⟨hω,hn⟩
    unfold Charged at hn
    push Not at hn
    obtain ⟨k,hk,⟨i,j⟩,hp⟩ := hn
    exact Set.mem_iUnion.mpr ⟨k,hω,hk,i,j,hp⟩
  let c := (D+2)^2*rayCost n D*(2*γ)
  have hc : 0 ≤ c := by unfold c rayCost; positivity
  rw [show 2 * pairCost n D u * γ = pairCost n D u * (2*γ) by ring]
  unfold pairCost
  rw [mul_right_comm,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_tsum_of_nonneg (fun k =>
      Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg (fun _ _ => abs_nonneg _)) _) hs,
    ← ENNReal.tsum_mul_left]
  refine (measure_mono sub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro k
  by_cases hk : k = 0
  · simp [E,hk]
  · rw [← ENNReal.ofReal_mul hc]
    refine (measure_mono ?_).trans (split_slab (hf k) (hg' k) hD ht' hg h1 hw (hdec k) k hk)
    exact fun _ h => ⟨h.1,h.2.2⟩

/-- The usual weaker exponent is immediate from the uniform estimate. -/
theorem split_charged_loss (hf : ∀ k, Regular (f k)) (hg' : ∀ k, Regular (g k))
    (hD : 0 ≤ D) (hu : (n:ℝ)+2 < u) (hg : 0 < γ) (h1 : γ ≤ 1/2)
    (hw : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hdec : ∀ k ω i, |f k ω i - g k ω i| * ((i:ℝ)+1)^u ≤ γ) :
    volume {ω ∈ Ω | ¬ Charged γ (u+1) ω (fun k x p => f k x p.1 - g k x p.2)} ≤
      ENNReal.ofReal (2 * pairCost n D u * γ) := by
  refine (measure_mono ?_).trans (split_charged_loss_on hf hg' hD hu hg h1 hw
    (fun k ω _ => hdec k ω))
  rintro ω ⟨hω,hn⟩
  refine ⟨hω,fun h => hn ?_⟩
  intro k hk p
  exact (h k hk p).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (length_one hk) (by linarith)) (abs_nonneg _))

/-- One ordered pair of moving branches, independent of the Fourier mode. -/
theorem split_loss {b c : Frequency (n+1) → ℕ → ℝ} (hb : Regular b) (hc : Regular c)
    (hD : 0 ≤ D) (hu : (n:ℝ)+2 < u) (hg : 0 < γ) (h1 : γ ≤ 1/2)
    (hw : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hdec : ∀ ω i, |b ω i - c ω i| * ((i:ℝ)+1)^u ≤ γ) :
    volume {ω ∈ Ω | ¬ Gap γ (u+1) ω (fun p : ℕ × ℕ => b ω p.1 - c ω p.2)} ≤
      ENNReal.ofReal (2 * pairCost n D u * γ) :=
  split_charged_loss (f := fun _ => b) (g := fun _ => c) (fun _ => hb) (fun _ => hc)
    hD hu hg h1 hw (fun _ => hdec)

/-- The charged condition is closed even when the branch choice varies with k. -/
theorem closed_split_charged (hf : ∀ k, Regular (f k)) (hg' : ∀ k, Regular (g k))
    (γ u : ℝ) :
    IsClosed {ω | Charged γ u ω (fun k x p => f k x p.1 - g k x p.2)} := by
  simp only [Charged,Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun p => ?_
  have h : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const
    ((h.add (split_slow (hf k) (hg' k) p.1 p.2).continuous).abs.mul continuous_const)

end KAMDrift.MatrixNF

end
end
