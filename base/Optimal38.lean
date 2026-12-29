import Leak38

/-! Minimax loss of a Gram-only rate, with all states tested at time zero. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
  {Ψ : Flows24 d} {Φ : Time25 d}

def Approx38 (Φ : Time25 d) (B : ℝ) : Prop :=
  ∃ f : Ang25 d → Frequency 2 → ℂ → ℂ, ∀ p : State25 d,
    ∃ v, HasDerivAt (fun s => beat38 (Φ s p).2) v 0 ∧
      ‖v - f p.1 (mass21 (merge21 p.2)) (beat38 p.2)‖ ≤ B * (2 * total37 p.2)

theorem Dynamics24.approx38_iff (H : Dynamics24 ω a P Ψ)
    (hc : ∀ b, Continuous (fun t => P (path ω (lift b) t)))
    (hs : ∀ b t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (h l B : ℝ) : Approx38 (Ψ (h,l)) B ↔ |h| ≤ B := by
  have hh : Flow21 ω a P (field24 h l) (Ψ (h,l)) := H.flow (h,l)
  have hd (b : Frequency d) (x : Pair25) :
      HasDerivAt (fun s => beat38 (Ψ (h,l) s (base25 b,x)).2)
        (symbol (gap38 x) * beat38 x + leak38 h x) 0 := by
    have hx := (hh.solves b x).leak38_deriv (hc b) (hs b) 0
    rw [hh.zero] at hx
    exact hx
  constructor
  · rintro ⟨f,hf⟩
    let c := f (base25 0) ![1,0] 0
    have he (j : Fin 2) : ‖symbol (![h,-h] j) - c‖ ≤ B := by
      obtain ⟨v,hv,hb⟩ := hf (base25 0,witness38 j)
      have hm := merge21_mass (witness38 j)
      rw [(witness38_data j).1,Fin.sum_univ_two] at hm
      norm_num at hm
      have hm' : 2 * total37 (witness38 j) = 1 := by
        rw [total37,Fin.sum_univ_two,← hm]
      rw [hv.unique (hd 0 (witness38 j))] at hb
      simpa only [hm',(witness38_data j).1,(witness38_data j).2,mul_zero,
        zero_add,witness38_leak,mul_one] using hb
    have h₀ : ‖symbol h - c‖ ≤ B := he 0
    have h₁ : ‖symbol (-h) - c‖ ≤ B := he 1
    have hb := (norm_sub_le (symbol h - c) (symbol (-h) - c)).trans (add_le_add h₀ h₁)
    rw [sub_sub_sub_cancel_right,show symbol h - symbol (-h) = symbol (2*h) by
      simp [symbol]; ring,norm_symbol,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
    linarith
  · intro hb
    refine ⟨fun _ m z => symbol (root21 m 1 - root21 m 0) * z,?_⟩
    rintro ⟨p,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    refine ⟨_,hd b x,?_⟩
    change ‖symbol (gap38 x) * beat38 x + leak38 h x - symbol (gap38 x) * beat38 x‖ ≤ _
    rw [add_sub_cancel_left]
    apply (leak38_bound h x).trans
    change 2 * |h| * total37 x ≤ B * (2 * total37 x)
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num) (total37_nn x))

theorem Approx38.conjugate_iff (Φ : Time25 d) (B : ℝ) (L : State25 d ≃ₜ State25 d)
    (hb : ∀ p, (L p).1 = p.1)
    (hm : ∀ p, mass21 (merge21 (L p).2) = mass21 (merge21 p.2))
    (hw : ∀ p, beat38 (L p).2 = beat38 p.2) :
    Approx38 (fun t => L.symm.trans ((Φ t).trans L)) B ↔ Approx38 Φ B := by
  have ht (p : State25 d) : total37 (L p).2 = total37 p.2 := by
    have he := merge21_mass (L p).2
    rw [hm,merge21_mass] at he
    unfold total37
    linarith only [he]
  have he (p : State25 d) (s : ℝ) :
      beat38 ((L.symm.trans ((Φ s).trans L)) (L p)).2 = beat38 (Φ s p).2 := by
    change beat38 (L (Φ s (L.symm (L p)))).2 = _
    rw [L.symm_apply_apply,hw]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun p => ?_⟩
    simpa only [he,hb,hm,hw,ht] using hf (L p)
  · rintro ⟨f,hf⟩
    refine ⟨f,fun q => ?_⟩
    obtain ⟨p,rfl⟩ := L.surjective q
    simpa only [he,hb,hm,hw,ht] using hf p

theorem Approx38.train_iff (Φ : Time25 d) (B : ℝ) (T : Train26 d) :
    Approx38 (T.orbit Φ) B ↔ Approx38 Φ B :=
  Approx38.conjugate_iff Φ B T.homeo (fun _ => rfl)
    (fun p => (congrArg mass21 (T.merge p.1 p.2)).trans (T.mass p.1 (merge21 p.2)))
    (fun p => T.beat p.1 p.2)

theorem Approx38.gauge_iff (Φ : Time25 d) (B : ℝ) {r : Ang25 d → ℝ} (A : Gauge37 ω r) :
    Approx38 (A.transport Φ) B ↔ Approx38 Φ B :=
  Approx38.conjugate_iff Φ B A.homeo (fun _ => rfl)
    (fun p => (kick37_gram38 (A.phase p.1) p.2).1)
    (fun p => (kick37_gram38 (A.phase p.1) p.2).2)

open TwoAngles in
theorem Dynamics24.optimal38 {Ω : Frequency 2} {Ψ : Flows24 2}
    (H : Dynamics24 Ω a drive23 Ψ) (T : Train26 2) {r : Ang25 2 → ℝ}
    (A : Gauge37 Ω r) (h l B : ℝ) :
    Approx38 (A.transport (T.family Ψ (h,l))) B ↔ |h| ≤ B := by
  rw [Approx38.gauge_iff,Train26.family,Approx38.train_iff]
  have hx := small 1 cross_example24.1
  have hy := field22_data zero_lt_one (twin_wiener23 hx.1) (twin_anti23 hx.2.1) Ω
  exact H.approx38_iff (fun b => (hy b).1) (fun b => (hy b).2) h l B

end KAMDrift.MatrixNF
