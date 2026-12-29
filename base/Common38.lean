import Gram38

/-!
Exact scalar dynamics survive a fibre conjugacy preserving the Gram data.
In particular the limiting unitary train and the state-dependent gauge can
be applied in either order, without differentiating the conjugating maps.
-/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {ω : Frequency d} {Φ : Time25 d}

structure Closes38 (ω : Frequency d) (Φ : Time25 d) : Prop where
  base : ∀ t p, (Φ t p).1 = rotate19 ω p.1 t
  mass : ∀ t p, mass21 (merge21 (Φ t p).2) = mass21 (merge21 p.2)
  beat : ∀ t p, beat38 (Φ t p).2 = Complex.exp (symbol (gap38 p.2 * t)) * beat38 p.2

theorem Closes38.deriv (H : Closes38 ω Φ) (t : ℝ) (p : State25 d) :
    HasDerivAt (fun s => beat38 (Φ s p).2) (symbol (gap38 p.2) * beat38 (Φ t p).2) t := by
  simp only [H.beat]
  convert! (phase_deriv20 (gap38 p.2) t).mul_const (beat38 p.2) using 1
  ring

theorem Closes38.gap (H : Closes38 ω Φ) (t : ℝ) (p : State25 d) :
    gap38 (Φ t p).2 = gap38 p.2 := by
  simp only [gap38,H.mass]

theorem Closes38.conjugate (H : Closes38 ω Φ) (L : State25 d ≃ₜ State25 d)
    (hb : ∀ p, (L p).1 = p.1)
    (hm : ∀ p, mass21 (merge21 (L p).2) = mass21 (merge21 p.2))
    (hw : ∀ p, beat38 (L p).2 = beat38 p.2) :
    Closes38 ω (fun t => L.symm.trans ((Φ t).trans L)) := by
  constructor
  · intro t q
    obtain ⟨p,rfl⟩ := L.surjective q
    change (L (Φ t (L.symm (L p)))).1 = _
    rw [L.symm_apply_apply,hb,H.base,hb]
  · intro t q
    obtain ⟨p,rfl⟩ := L.surjective q
    change mass21 (merge21 (L (Φ t (L.symm (L p)))).2) = _
    rw [L.symm_apply_apply,hm,H.mass,hm]
  · intro t q
    obtain ⟨p,rfl⟩ := L.surjective q
    change beat38 (L (Φ t (L.symm (L p)))).2 = _
    rw [L.symm_apply_apply,hw,H.beat,hw]
    simp only [gap38,hm]

theorem Train26.beat (T : Train26 d) (p : Ang25 d) (x : Pair25) :
    beat38 (T.act p x) = beat38 x := by
  rw [beat38,T.merge]
  let L : V →ₗᵢ[ℂ] V := ⟨(T.top p).toLinearMap,T.top_norm p⟩
  exact L.inner_map_map (merge21 x 0) (merge21 x 1)

theorem Closes38.train (H : Closes38 ω Φ) (T : Train26 d) :
    Closes38 ω (T.orbit Φ) :=
  H.conjugate T.homeo (fun _ => rfl)
    (fun p => (congrArg mass21 (T.merge p.1 p.2)).trans (T.mass p.1 (merge21 p.2)))
    (fun p => T.beat p.1 p.2)

theorem kick37_gram38 (r : ℝ) (x : Pair25) :
    mass21 (merge21 (kick37 r x)) = mass21 (merge21 x) ∧
    beat38 (kick37 r x) = beat38 x := by
  have hm : merge21 (kick37 r x) = turn37 (r * total37 x) (merge21 x) := by
    funext j
    fin_cases j
    · exact (smul_add (Complex.exp (symbol (r * total37 x))) (x 0) (x 1)).symm
    exact (smul_sub (Complex.exp (symbol (r * total37 x))) (x 0) (x 1)).symm
  rw [beat38,hm,turn37_mass]
  refine ⟨rfl,?_⟩
  simp only [turn37,Pi.smul_apply]
  rw [inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul']
  simp [Complex.norm_exp,symbol,beat38]

theorem Closes38.gauge (H : Closes38 ω Φ) {r : Ang25 d → ℝ} (A : Gauge37 ω r) :
    Closes38 ω (A.transport Φ) :=
  H.conjugate A.homeo (fun _ => rfl)
    (fun p => (kick37_gram38 (A.phase p.1) p.2).1)
    (fun p => (kick37_gram38 (A.phase p.1) p.2).2)

end KAMDrift.MatrixNF
