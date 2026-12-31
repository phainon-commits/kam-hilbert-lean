import Return41

/-! Integer winding of the balanced torus changes the two normal phase rates
by opposite amounts while fixing the external angles and the marked point. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor Topology

variable {d : ℕ}

private theorem windingChar_rot (k : Mode d) (Ω : Frequency d) (q : Ang25 d) (t : ℝ) :
    char31 k (rot25 Ω q t) = Circle.exp (t * mode k Ω) * char31 k q := by
  obtain ⟨a, ha⟩ := baseCircle19_surj d q
  change base25 a = q at ha
  subst q
  simp only [rot25_base, char31_base, mode31_path, Circle.exp_add]
  exact mul_comm _ _

private def windingFactor (k : Mode d) (b q : Ang25 d) (j : Fin 2) : Circle :=
  if j = 0 then char31 k b * (char31 k q)⁻¹ else char31 k q * (char31 k b)⁻¹

private theorem windingFactor_cont (k : Mode d) (b : Ang25 d) (j : Fin 2) :
    Continuous (fun q => windingFactor k b q j) := by
  by_cases hj : j = 0
  · simpa only [windingFactor, if_pos hj, Pi.mul_apply, Pi.inv_apply] using!
      ((continuous_const : Continuous (fun _ : Ang25 d => char31 k b)).mul
        (char31_cont k).inv)
  · simpa only [windingFactor, if_neg hj, Pi.mul_apply] using!
      ((char31_cont k).mul (continuous_const :
        Continuous (fun _ : Ang25 d => (char31 k b)⁻¹)))

/-- Multiply the two channel phases by opposite characters, normalized at b. -/
def windingHomeomorph41 (k : Mode d) (b : Ang25 d) :
    TorusAngles41 d ≃ₜ TorusAngles41 d where
  toFun p := (p.1, fun j => p.2 j * windingFactor k b p.1 j)
  invFun p := (p.1, fun j => p.2 j * (windingFactor k b p.1 j)⁻¹)
  left_inv p := by
    refine Prod.ext rfl ?_
    funext j
    change (p.2 j * windingFactor k b p.1 j) * (windingFactor k b p.1 j)⁻¹ = p.2 j
    simp [mul_assoc]
  right_inv p := by
    refine Prod.ext rfl ?_
    funext j
    change (p.2 j * (windingFactor k b p.1 j)⁻¹) * windingFactor k b p.1 j = p.2 j
    simp [mul_assoc]
  continuous_toFun := continuous_fst.prodMk (continuous_pi fun j =>
    ((continuous_apply j).comp continuous_snd).mul
      ((windingFactor_cont k b j).comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_pi fun j =>
    ((continuous_apply j).comp continuous_snd).mul
      (((windingFactor_cont k b j).comp continuous_fst).inv))

theorem windingHomeomorph41_base (k : Mode d) (b : Ang25 d) :
    windingHomeomorph41 k b (b, 1) = (b, 1) := by
  refine Prod.ext rfl ?_
  funext j
  change (1 : Circle) * windingFactor k b b j = 1
  simp [windingFactor]

private theorem windingFactor_rot (Ω : Frequency d) (k : Mode d) (b q : Ang25 d)
    {τ δ : ℝ} (hk : τ = δ + 2 * mode k Ω) (t : ℝ) (j : Fin 2) :
    windingFactor k b (rot25 Ω q t) j =
      Circle.exp ((phaseRate41 τ j - phaseRate41 δ j) * t) * windingFactor k b q j := by
  have hchar := windingChar_rot k Ω q t
  fin_cases j
  · change char31 k b * (char31 k (rot25 Ω q t))⁻¹ =
      Circle.exp ((-τ / 2 - (-δ / 2)) * t) * (char31 k b * (char31 k q)⁻¹)
    have hphase : (-τ / 2 - (-δ / 2)) * t = -(t * mode k Ω) := by
      rw [hk]
      ring
    rw [hchar, hphase, Circle.exp_neg, mul_inv_rev]
    ac_rfl
  · change char31 k (rot25 Ω q t) * (char31 k b)⁻¹ =
      Circle.exp ((τ / 2 - δ / 2) * t) * (char31 k q * (char31 k b)⁻¹)
    have hphase : (τ / 2 - δ / 2) * t = t * mode k Ω := by
      rw [hk]
      ring
    rw [hchar, hphase, mul_assoc]

/-- Winding conjugates the rotation with gap δ to the rotation with gap τ. -/
theorem windingHomeomorph41_conjugacy (Ω : Frequency d) (k : Mode d) (b : Ang25 d)
    {τ δ : ℝ} (hk : τ = δ + 2 * mode k Ω) (t : ℝ) (p : TorusAngles41 d) :
    windingHomeomorph41 k b (rotateTorus41 Ω δ t p) =
      rotateTorus41 Ω τ t (windingHomeomorph41 k b p) := by
  refine Prod.ext rfl ?_
  funext j
  change (Circle.exp (phaseRate41 δ j * t) * p.2 j) *
      windingFactor k b (rot25 Ω p.1 t) j =
    Circle.exp (phaseRate41 τ j * t) * (p.2 j * windingFactor k b p.1 j)
  rw [windingFactor_rot Ω k b p.1 hk t j]
  have hphase : phaseRate41 δ j * t + (phaseRate41 τ j - phaseRate41 δ j) * t =
      phaseRate41 τ j * t := by ring
  calc
    _ = (Circle.exp (phaseRate41 δ j * t) *
          Circle.exp ((phaseRate41 τ j - phaseRate41 δ j) * t)) *
          (p.2 j * windingFactor k b p.1 j) := by ac_rfl
    _ = _ := by rw [← Circle.exp_add, hphase]

variable {Ω : Frequency d} {τ δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}

/-- The balanced torus conclusion with the indicated physical frequency gap. -/
def WoundTori41 (c : Chain40 Ω τ γ γ₀ h e) (hh : 0 < h) (m δ : ℝ) : Prop :=
  ∀ {z : Point40 d}, Shell40 m z →
    ∃ E : TorusAngles41 d → State25 d,
      IsClosedEmbedding E ∧ IsCompact (Set.range E) ∧ E (base25 z.1, 1) = projectPoint41 z ∧
      (∀ p, Shell40 m (z.1, (E p).2)) ∧
      (∀ t p, c.torusFlow41 hh m t (E p) = E (rotateTorus41 Ω δ t p)) ∧
      ∀ t, c.torusFlow41 hh m t '' Set.range E = Set.range E

theorem Return41.woundTori41 {c : Chain40 Ω τ γ γ₀ h e} {hh : 0 < h}
    (H : Return41 c hh μ m ε f) (k : Mode d) (hk : τ = δ + 2 * mode k Ω) :
    WoundTori41 c hh m δ := by
  intro z hz
  obtain ⟨E, hE, hcompact, hbase, hshell, hflow, hinvariant⟩ := H.torus hz
  let W := windingHomeomorph41 k (base25 z.1)
  have hrange : Set.range (E ∘ W) = Set.range E := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨W p, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨q, hq⟩ := W.surjective p
      exact ⟨q, congrArg E hq⟩
  refine ⟨E ∘ W, hE.comp W.isClosedEmbedding, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrange]
    exact hcompact
  · exact (congrArg E (windingHomeomorph41_base k (base25 z.1))).trans hbase
  · intro p
    exact hshell (W p)
  · intro t p
    exact (hflow t (W p)).trans
      (congrArg E (windingHomeomorph41_conjugacy Ω k (base25 z.1) hk t p).symm)
  · intro t
    rw [hrange]
    exact hinvariant t

end KAMDrift.MatrixNF
