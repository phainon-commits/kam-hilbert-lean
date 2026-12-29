import Matrix38

/-! The reduced equation determines every entry for all time from its
initial value, including after the limiting train and a nonlinear gauge. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {Ψ : Flows24 d}
  {Φ : Time25 d} {h l : ℝ} {r : Ang25 d → ℝ}

theorem ode38_smooth (h l : ℝ) : ContDiff ℝ 1 (ode38 h l) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have hc (k m : Label38) : ContDiff ℝ 1 (fun A : Matrix38 => A k m) :=
    (contDiff_apply ℝ ℂ m).comp (contDiff_apply ℝ (Label38 → ℂ) k)
  have hd (k : Fin 2) : ContDiff ℝ 1 (fun A : Matrix38 => diag38 A k) :=
    Complex.reCLM.contDiff.comp ((hc (k,0) (k,0)).add (hc (k,1) (k,1)))
  have hg (k : Fin 2) : ContDiff ℝ 1 (fun A : Matrix38 => root21 (diag38 A) k) :=
    by
      unfold root21 mix20
      exact ContDiff.sum fun m _ => (contDiff_const (c:=matrix21 k m)).mul (hd m)
  have ht : ContDiff ℝ 1 (fun A : Matrix38 =>
      symbol (root21 (diag38 A) j.1 - root21 (diag38 A) i.1)) :=
    (contDiff_const (c:=Complex.I)).mul (Complex.ofRealCLM.contDiff.comp ((hg j.1).sub (hg i.1)))
  exact (((ht.mul (hc i j)).add (contDiff_const.mul (hc i (crossIndex38 j)))).sub
    (contDiff_const.mul (hc (crossIndex38 i) j))).add
    (contDiff_const.mul ((hc i (exchange38 j)).sub (hc (exchange38 i) j)))

theorem ode38_unique {U V : ℝ → Matrix38}
    (hu : ∀ t, HasDerivAt U (ode38 h l (U t)) t)
    (hv : ∀ t, HasDerivAt V (ode38 h l (V t)) t) (h0 : U 0 = V 0) : U = V := by
  funext τ
  let R := |τ| + 1
  have hτ : τ ∈ Set.Ioo (-R) R := by
    unfold R
    exact ⟨by linarith only [neg_le_abs τ],by linarith only [le_abs_self τ]⟩
  have hz : (0:ℝ) ∈ Set.Ioo (-R) R := by
    have hr : 0 < R := by unfold R; positivity
    exact ⟨neg_lt_zero.mpr hr,hr⟩
  let S := U '' Set.Icc (-R) R ∪ V '' Set.Icc (-R) R
  have hc : IsCompact S :=
    (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt)).union
      (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (ode38_smooth h l).locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Ioo (v:=fun _ => ode38 h l) (s:=fun _ => S)
    (fun _ _ => hK) hz
    (fun t ht => ⟨hu t,Or.inl ⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩⟩)
    (fun t ht => ⟨hv t,Or.inr ⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩⟩) h0 hτ

structure Closed38 (h l : ℝ) (Φ : Time25 d) (M : State25 d → Matrix38) : Prop where
  initial : ∀ p, M (Φ 0 p) = M p
  motion : ∀ p t, HasDerivAt (fun s => M (Φ s p)) (ode38 h l (M (Φ t p))) t

variable {M : State25 d → Matrix38}

theorem Closed38.same (H : Closed38 h l Φ M) {p q : State25 d}
    (he : M p = M q) (t : ℝ) : M (Φ t p) = M (Φ t q) :=
  congrFun (ode38_unique (H.motion p) (H.motion q)
    ((H.initial p).trans (he.trans (H.initial q).symm))) t

theorem Closed38.transport (H : Closed38 h l Φ M) (L : State25 d ≃ₜ State25 d)
    (F : State25 d → Matrix38) (he : ∀ p, F (L p) = M p) :
    Closed38 h l (fun t => L.symm.trans ((Φ t).trans L)) F := by
  constructor
  · intro q
    obtain ⟨p,rfl⟩ := L.surjective q
    change F (L (Φ 0 (L.symm (L p)))) = _
    rw [L.symm_apply_apply,he,he,H.initial]
  · intro q t
    obtain ⟨p,rfl⟩ := L.surjective q
    change HasDerivAt (fun s => F (L (Φ s (L.symm (L p)))))
      (ode38 h l (F (L (Φ t (L.symm (L p)))))) t
    simp only [L.symm_apply_apply,he]
    exact H.motion p t

theorem Dynamics24.closed38 {ρ : ℝ} {F : MatrixData d}
    (H : Dynamics24 ω (a ∘ key23) (synth (twin23 ∘ F)) Ψ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (h l : ℝ) :
    Closed38 h l (Ψ (h,l)) (fun p => table38 p.2) := by
  have hh : Flow21 ω (a ∘ key23) (synth (twin23 ∘ F)) (field24 h l) (Ψ (h,l)) :=
    H.flow (h,l)
  refine ⟨fun p => by rw [hh.zero],?_⟩
  rintro ⟨p,x⟩ t
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  have hy := field22_data hr hw ha ω b
  exact (hh.solves b x).table38_deriv
    (fun _ => twin_synth23 hw (path_mem ((real_lift b).mem hr) ω _)) hy.1 hy.2 t

def Train26.table (T : Train26 d) (p : State25 d) := table38 (T.undo p.1 p.2)

theorem Closed38.train (H : Closed38 h l Φ (fun p => table38 p.2)) (T : Train26 d) :
    Closed38 h l (T.orbit Φ) T.table := by
  refine H.transport T.homeo T.table fun p => ?_
  change table38 (T.undo p.1 (T.act p.1 p.2)) = _
  rw [T.undo_act]

theorem table38_phase (x : Pair25) (z : ℂ) (hz : ‖z‖ = 1) :
    table38 (z • x) = table38 x := by
  have he : merge21 (z • x) = z • merge21 x := by
    funext j
    fin_cases j <;> simp [merge21,smul_add,smul_sub]
  funext i j
  rw [table38,he,table38,array38,array38,cell38,cell38,cell38,cell38]
  simp only [Pi.smul_apply,map_smul]
  rw [inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',hz]
  simp

theorem Closed38.gauge {T : Train26 d} (H : Closed38 h l Φ T.table) (A : Gauge37 ω r) :
    Closed38 h l (A.transport Φ) T.table := by
  refine H.transport A.homeo T.table fun p => ?_
  change table38 (T.undo p.1 (kick37 (A.phase p.1) p.2)) = _
  rw [kick37,map_smul,table38_phase _ _ (by simp [Complex.norm_exp,symbol])]
  rfl

open TwoAngles in
theorem Dynamics24.augmented38 {Ω : Frequency 2} {Ψ : Flows24 2}
    (H : Dynamics24 Ω levels25 drive23 Ψ) (T : Train26 2) {u : Ang25 2 → ℝ}
    (A : Gauge37 Ω u) (h l : ℝ) :
    Closed38 h l (A.transport (T.family Ψ (h,l))) T.table := by
  have hx := small 1 cross_example24.1
  have hc := H.closed38 (a:=sizes20) (F:=forcing amplitude20) zero_lt_one hx.1 hx.2.1 h l
  exact (hc.train T).gauge A

end KAMDrift.MatrixNF
