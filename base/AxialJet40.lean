import Drift40
import Row40

/-! Connection to the actual remainder. Along the D direction in Gram
coordinates at D=R=I=0, the derivative of the v39 energy remainder equals
the updated v40 D-row divided by four. Its coefficient of ε² is m²
times the scalar forcing of Drift40. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def axialResponse40 (a b s δ m ε : ℝ) :=
  -δ/4 * (Real.cos (4*b*m*ε) * Real.cos (4*a*m*ε) - 1) -
    ε * (s*m * (Real.sin (4*b*m*ε)*Real.cos (4*a*m*ε)) + δ*a*m*Real.sin (4*a*m*ε))

theorem axialResponse40_row (a b s δ m ε : ℝ) :
    axialResponse40 a b s δ m ε =
      nextD40 δ 0 (4*s*m*ε) (4*a*m*ε) (4*b*m*ε) / 4 := by
  unfold axialResponse40 nextD40 bump40
  ring_nf

theorem effect39_axis (a b s δ m ε : ℝ) (h : speed39 m 0 = δ) :
    HasDerivAt (fun D => effect39 ε a b s δ m D 0 0) (axialResponse40 a b s δ m ε) 0 := by
  let U := Real.cos (4*b*m*ε)*Real.cos (4*a*m*ε)
  let V := s*m*(Real.sin (4*b*m*ε)*Real.cos (4*a*m*ε)) + δ*a*m*Real.sin (4*a*m*ε)
  have hE : (fun D => effect39 ε a b s δ m D 0 0) =
      (fun D => pot39 m (U * D) - pot39 m D - ε * (V * D)) := by
    funext D
    simp only [effect39,work39,moved39,turnD39,turnI39,U,V,
      show 4*(ε*a)*m = 4*a*m*ε by ring,show 4*(ε*b)*m = 4*b*m*ε by ring]
    ring_nf
  rw [hE]
  have hD := hasDerivAt_id' (0:ℝ)
  have hp := pot39_deriv m 0
  rw [h] at hp
  have hU := hp.comp_of_eq 0 (hD.const_mul U) (by simp)
  convert! (hU.sub hp).sub ((hD.const_mul V).const_mul ε) using 1
  dsimp [axialResponse40,U,V]
  ring_nf

private def responseD40 (a b s δ m ε : ℝ) :=
  let k := 4*a*m
  let l := 4*b*m;
  -δ/4 * ((-Real.sin (l*ε)*l) * Real.cos (k*ε) + Real.cos (l*ε)*(-Real.sin (k*ε)*k)) -
    (1 * (s*m * (Real.sin (l*ε)*Real.cos (k*ε)) + δ*a*m*Real.sin (k*ε)) +
      ε * (s*m * (Real.cos (l*ε)*l*Real.cos (k*ε) + Real.sin (l*ε)*(-Real.sin (k*ε)*k)) +
        δ*a*m*(Real.cos (k*ε)*k)))

private theorem scaleD40 (t c : ℝ) : HasDerivAt (fun x => c*x) c t := by
  simpa using (hasDerivAt_id' t).const_mul c

private theorem response_deriv40 (a b s δ m ε : ℝ) :
    HasDerivAt (axialResponse40 a b s δ m) (responseD40 a b s δ m ε) ε := by
  have ha := scaleD40 ε (4*a*m)
  have hb := scaleD40 ε (4*b*m)
  exact (((hb.cos.mul ha.cos).sub_const 1).const_mul (-δ/4)).sub
    ((hasDerivAt_id' ε).mul (((hb.sin.mul ha.cos).const_mul (s*m)).add
      (ha.sin.const_mul (δ*a*m))))

theorem axialResponse40_jet (a b s δ m : ℝ) :
    HasDerivAt (deriv (axialResponse40 a b s δ m))
      (2*m^2*axialCoeff40 a b s δ) 0 := by
  rw [show deriv (axialResponse40 a b s δ m) = responseD40 a b s δ m by
    funext ε; exact (response_deriv40 a b s δ m ε).deriv]
  let k := 4*a*m
  let l := 4*b*m
  have ha := scaleD40 0 k
  have hb := scaleD40 0 l
  have hA := ha.sin.neg.mul_const k
  have hB := hb.sin.neg.mul_const l
  have hC := ha.cos.mul_const k
  have hD := hb.cos.mul_const l
  have hU := ((hB.mul ha.cos).add (hb.cos.mul hA)).const_mul (-δ/4)
  have hV := (((hb.sin.mul ha.cos).const_mul (s*m)).add (ha.sin.const_mul (δ*a*m))).const_mul 1
  have hW := (hasDerivAt_id' (0:ℝ)).mul
    ((((hD.mul ha.cos).add (hb.sin.mul hA)).const_mul (s*m)).add (hC.const_mul (δ*a*m)))
  convert! hU.sub (hV.add hW) using 1
  simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,k,l,mul_zero,Real.sin_zero,Real.cos_zero,axialCoeff40]
  ring_nf

theorem effect39_axialJet (a b s δ m : ℝ) (h : speed39 m 0 = δ) :
    deriv (deriv (fun ε => deriv (fun D => effect39 ε a b s δ m D 0 0) 0)) 0 =
      2*m^2*axialCoeff40 a b s δ := by
  simp only [fun ε => (effect39_axis a b s δ m ε h).deriv]
  exact (axialResponse40_jet a b s δ m).deriv


variable {d : ℕ} {k : Mode d} {Ω : Frequency d} {δ m : ℝ}

def harmonicJet40 (k : Mode d) (β : ℝ) (Ω : Frequency d) (δ m : ℝ) (u : Frequency d) :=
  deriv (deriv (fun ε => deriv (fun D => effect39 ε
    (alpha39 (tone37 k β) Ω δ u) (beta39 (tone37 k β) Ω δ u)
    ((tone37 k β).val (base25 u)) δ m D 0 0) 0)) 0 / 2

theorem harmonicJet40_iff (hm : speed39 m 0 = δ) (h : (mode k Ω)^2 - δ^2 ≠ 0)
    (hn : mode k Ω ≠ 0) (β c : ℝ) :
    Primitive40 Ω (harmonicJet40 k β Ω δ m) c ↔ c = m^2*(δ / ((mode k Ω)^2 - δ^2)) := by
  obtain ⟨A,hA,ha⟩ := (harmonicDrift40_iff h hn β _).mpr rfl
  have hb : Primitive40 Ω (harmonicJet40 k β Ω δ m) (m^2*(δ / ((mode k Ω)^2 - δ^2))) := by
    refine ⟨fun p => m^2*A p,continuous_const.mul hA,fun u t => ?_⟩
    convert! (ha u t).const_mul (m^2) using 1
    rw [harmonicJet40,effect39_axialJet _ _ _ _ _ hm,harmonicDrift40]
    ring
  exact ⟨fun hc => hc.unique hb, fun hc => hc.symm ▸ hb⟩

theorem harmonicJet40_obstruction (hm : speed39 m 0 = δ) (h : (mode k Ω)^2 - δ^2 ≠ 0)
    (hn : mode k Ω ≠ 0) (hd : δ ≠ 0) (β : ℝ) :
    ¬ Primitive40 Ω (harmonicJet40 k β Ω δ m) 0 := by
  have hm' : m ≠ 0 := by
    intro he
    apply hd
    rw [← hm,he]
    simp [speed39]
  rw [harmonicJet40_iff hm h hn]
  exact (mul_ne_zero (pow_ne_zero _ hm') (div_ne_zero hd h)).symm

end KAMDrift.MatrixNF
