import Base32.Part06

/- KAMGeneral.TwistBound -/
section

/-! Size of the constant correction from entrywise bounds on the twist
and on the inverse of its average. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor MeasureTheory Matrix
variable {d : ℕ} {ρ G D T Q : ℝ}
  {g ds : Fin d → Point d → ℂ} {S : Fin d → Fin d → Point d → ℂ}

def meanSource (g ds : Fin d → Point d → ℂ) (S : Fin d → Fin d → Point d → ℂ)
    (c : Point d) : Point d := fun i => modes (angularSource g ds S c i) 0

theorem angular_mean (hρ : 0 < ρ) (hg : ∀ i, Regular ρ (g i))
    (hd : ∀ i, Regular ρ (ds i)) (hS : ∀ i j, Regular ρ (S i j)) (c : Point d) :
    meanSource g ds S c = meanSource g ds S 0 + averageTwist S *ᵥ c := by
  obtain ⟨μ, _, hμ⟩ := Average.exists_integral_mean ℂ (torusMeasure d)
  have hmean (F : Point d → ℂ) (hr : Regular ρ F) : μ (sectionAt F 0) = modes F 0 := by
    rw [zero_mode_eq_average]
    refine hμ _ (integrableOn_univ.mp ?_)
    exact (hr.continuous_trace (zero_mem d hρ)).continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ
  let W : Tor d → Matrix (Fin d) (Fin d) ℂ :=
    fun x => Matrix.of (fun i j => sectionAt (S i j) 0 x)
  let V : Tor d → Point d := fun x i => sectionAt (g i) 0 x
  let Y : Tor d → Point d := fun x j => sectionAt (ds j) 0 x
  have hm : Step.meanMat μ W = averageTwist S :=
    Matrix.ext fun i j => hmean _ (hS i j)
  have he (a : Point d) : Step.meanVec μ (Step.source W V Y a) = meanSource g ds S a :=
    funext fun i => hmean _ (angular_regular hg hd hS a i)
  rw [← he c, ← he 0, ← hm, Step.mean_source]

theorem angular_bound (bg : ∀ i, ∀ z ∈ strip d ρ, ‖g i z‖ ≤ G)
    (bd : ∀ i, ∀ z ∈ strip d ρ, ‖ds i z‖ ≤ D)
    (bS : ∀ i j, ∀ z ∈ strip d ρ, ‖S i j z‖ ≤ T)
    {c : Point d} {C : ℝ} (bc : ∀ j, ‖c j‖ ≤ C) (i : Fin d) (z : Point d)
    (hz : z ∈ strip d ρ) : ‖angularSource g ds S c i z‖ ≤ G + d*T*(C+D) := by
  apply (norm_add_le _ _).trans
  refine add_le_add (bg i z hz) ((norm_sum_le _ _).trans ?_)
  have he : (d:ℝ)*T*(C+D) = ∑ _j : Fin d, T*(C+D) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [he]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (bS i j z hz) ((norm_add_le _ _).trans (add_le_add (bc j) (bd j z hz)))
    (norm_nonneg _) ((norm_nonneg _).trans (bS i j z hz))

def boundC (d : ℕ) (Q G T D : ℝ) := d*Q*(G+d*T*D)

theorem constant_bound (hρ : 0 < ρ) (hg : ∀ i, Regular ρ (g i))
    (hd : ∀ i, Regular ρ (ds i)) (hS : ∀ i j, Regular ρ (S i j))
    (hi : IsUnit (averageTwist S).det)
    (bg : ∀ i, ∀ z ∈ strip d ρ, ‖g i z‖ ≤ G)
    (bd : ∀ i, ∀ z ∈ strip d ρ, ‖ds i z‖ ≤ D)
    (bS : ∀ i j, ∀ z ∈ strip d ρ, ‖S i j z‖ ≤ T)
    (bQ : ∀ i j, ‖(averageTwist S)⁻¹ i j‖ ≤ Q) {c : Point d}
    (hc : ∀ i, modes (angularSource g ds S c i) 0 = 0) (i : Fin d) :
    ‖c i‖ ≤ boundC d Q G T D := by
  let b := meanSource g ds S 0
  have h0 : b + averageTwist S *ᵥ c = 0 :=
    (angular_mean hρ hg hd hS c).symm.trans (funext hc)
  have h1 := Geometry.twist_constant (averageTwist S) b hi
  have h2 : c = -((averageTwist S)⁻¹ *ᵥ b) := by
    apply mulVec_injective_iff_isUnit.mpr (((averageTwist S).isUnit_iff_isUnit_det).mpr hi)
    exact add_left_cancel (h0.trans h1.symm)
  have hb (j : Fin d) : ‖b j‖ ≤ G+d*T*D := by
    have hb0 (z : Point d) (hz : z ∈ strip d ρ) :
        ‖angularSource g ds S 0 j z‖ ≤ G+d*T*D := by
      simpa only [zero_add] using angular_bound bg bd bS (c := 0) (C := 0)
        (fun _ => (norm_zero).le) j z hz
    exact coeff_le (f := sectionAt (angularSource g ds S 0 j) 0)
      (fun x => hb0 _ (lift_add_mem (zero_mem d hρ) (Function.surjInv (wrap_surjective d) x))) 0
  rw [h2, Pi.neg_apply, norm_neg, mulVec, dotProduct, boundC]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, Q * (G+d*T*D) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (bQ i j) (hb j) (norm_nonneg _) ((norm_nonneg _).trans (bQ i j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end KAMGeneral.Band


end
end

/- KAMGeneral.NextPair -/
section

/-! Two consecutive cohomological equations from analytic function data.
The first equation consumes 3σ, one further σ is used for its gradient,
and the second equation consumes another 3σ. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor

def inner (r σ : ℝ) := r-σ-σ-σ
def mid (r σ : ℝ) := inner r σ - σ

variable {d : ℕ} {ω : Frequency d} {ρ σ γ τ M G T Q : ℝ}
    {F : Point d → ℂ} {g : Fin d → Point d → ℂ}
    {S : Fin d → Fin d → Point d → ℂ}

def nextSource (ω : Frequency d) (F : Point d → ℂ)
    (g : Fin d → Point d → ℂ) (S : Fin d → Fin d → Point d → ℂ) (c : Point d) :=
  angularSource g (actionGrad ω F) S c

def angularCost (d : ℕ) (G T Q D : ℝ) := G + d*T*(boundC d Q G T D + D)

/-- The functions in both equations are explicit. The only existential datum
is the unique constant that removes the second zero mode. -/
structure NextPair (ω : Frequency d) (F : Point d → ℂ) (g : Fin d → Point d → ℂ)
    (S : Fin d → Fin d → Point d → ℂ) (ρ σ γ τ M G T Q : ℝ) (c : Point d) : Prop where
  first : Solves ω (-F) (potential ω F) (inner ρ σ) (costValue d γ τ σ M)
    (loss 1 σ * costValue d γ τ σ M)
  partials : ∀ j, Regular (mid ρ σ) (actionGrad ω F j) ∧
    ∀ z ∈ strip d (inner ρ σ), actionGrad ω F j z =
      fderiv ℂ (potential ω F) z (Pi.single j 1)
  zero : ∀ i, modes (nextSource ω F g S c i) 0 = 0
  constant : ∀ i, ‖c i‖ ≤ boundC d Q G T (loss 1 σ * costValue d γ τ σ M)
  second : ∀ i,
    let H := nextSource ω F g S c i
    let V := costValue d γ τ σ (angularCost d G T Q (loss 1 σ * costValue d γ τ σ M))
    Solves ω H (inverse ω H) (inner (mid ρ σ) σ) V (loss 1 σ * V)

/-- Assumptions concern only strip data and the twist, not Fourier decay,
the existence of a potential, a constant correction, or an angular solution. -/
theorem next_pair (hF : Regular ρ F) (h0 : modes F 0 = 0)
    (bF : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M)
    (hg : ∀ i, Regular ρ (g i)) (bg : ∀ i, ∀ z ∈ strip d ρ, ‖g i z‖ ≤ G)
    (hS : ∀ i j, Regular (mid ρ σ) (S i j))
    (bS : ∀ i j, ∀ z ∈ strip d (mid ρ σ), ‖S i j z‖ ≤ T)
    (hi : IsUnit (averageTwist S).det) (bQ : ∀ i j, ‖(averageTwist S)⁻¹ i j‖ ≤ Q)
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hs : σ ≤ 1) (room : 7*σ < ρ) :
    ∃! c : Point d, NextPair ω F g S ρ σ γ τ M G T Q c := by
  have hρ : 0 < ρ := by linarith
  have hm : 0 < mid ρ σ := by unfold mid inner; linarith
  have hle : mid ρ σ ≤ ρ := by unfold mid inner; linarith
  have he : Solves ω (-F) (potential ω F) (inner ρ σ) (costValue d γ τ σ M)
      (loss 1 σ * costValue d γ τ σ M) := (hF.solve hρ bF h0 hω hγ hτ hσ hs).neg
  have hd := hF.gradient hρ bF hω hγ hτ hσ hs
  have hd' : ∀ j, Regular (mid ρ σ) (actionGrad ω F j) := fun j => (hd j).1
  have hg' := fun i => (hg i).shrink hle
  have bg' := fun i z (hz : z ∈ strip d (mid ρ σ)) => bg i z (mem_larger hz hle)
  have bd : ∀ j, ∀ z ∈ strip d (mid ρ σ),
      ‖actionGrad ω F j z‖ ≤ loss 1 σ * costValue d γ τ σ M := by
    intro j z hz
    have hz' := mem_larger hz (show mid ρ σ ≤ inner ρ σ from sub_le_self _ hσ.le)
    rw [(hd j).2 z hz']
    refine ((fderiv ℂ (potential ω F) z).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact he.deriv z hz'
  obtain ⟨c, hc, unique⟩ := select_constant hm hg' hd' hS hi
  have bc := constant_bound hm hg' hd' hS hi bg' bd bS bQ hc
  refine ⟨c, ⟨he, hd, hc, bc, ?_⟩, fun a ha => unique a ha.zero⟩
  intro i
  exact (angular_regular hg' hd' hS c i).solve hm (angular_bound bg' bd bS bc i)
    (hc i) hω hγ hτ hσ hs

end KAMGeneral.Band


end
end

/- KAMGeneral.Velocity -/
section

/-!
The angular residual after a graph step. The source h is compared with its
own translate before applying the inverse matrix. This gives Lδ rather
than twice its supremum. Bounds are componentwise on the complex strip.
-/

noncomputable section
namespace KAMGeneral.Band

open KAMGeneral.Divisor Matrix

variable {d : ℕ}

/-- Here R already includes multiplication by the old inverse angular Jacobian. -/
def nextVelocity (h R : Fin d → Point d → ℂ) (u : Point d → Point d)
    (N : Fin d → Fin d → Point d → ℂ) (i : Fin d) (z : Point d) : ℂ :=
  ∑ j, N i j z * ((h j (z + u z) - h j z) + R j (z + u z))

/-- Component expansion of the matrix product on the right in Step.graph_step. -/
theorem nextVelocity_mulVec (h R u : Point d → Point d)
    (U : Point d → Matrix (Fin d) (Fin d) ℂ) (z : Point d) :
    (fun i => nextVelocity (fun j x => h x j) (fun j x => R x j) u
      (fun i j x => (1 + U x)⁻¹ i j) i z) =
    (1 + U z)⁻¹ *ᵥ (h (z + u z) - h z + R (z + u z)) := rfl

/-- The same expression is the new velocity defect. The cohomological
equation and invertibility are required only at the current point. -/
theorem nextVelocity_step (A Hpp U : Point d → Matrix (Fin d) (Fin d) ℂ)
    (Hp Hp₁ η u : Point d → Point d) (ω z : Point d)
    (hU : IsUnit (1 + U z).det)
    (hu : U z *ᵥ ω = Step.velocity (A z) (Hp z) ω + Step.twist (A z) (Hpp z) *ᵥ η z) :
    let h := fun x => Step.velocity (A x) (Hp x) ω + Step.twist (A x) (Hpp x) *ᵥ η x
    let R := fun x => (A x)⁻¹ *ᵥ Step.gradientTail (Hp x) (Hp₁ x) (Hpp x) (Step.shift (A x) (η x))
    Step.velocity (A (z + u z) * (1 + U z)) (Hp₁ (z + u z)) ω =
      (fun i => nextVelocity (fun j x => h x j) (fun j x => R x j) u
        (fun i j x => (1 + U x)⁻¹ i j) i z) := by
  intro h R
  rw [nextVelocity_mulVec h R u U z, Step.velocity, Matrix.mul_inv_rev, ← mulVec_mulVec,
    Step.velocity_split (A (z + u z)) (Hpp (z + u z)) ω (Hp (z + u z)) (Hp₁ (z + u z))
      (η (z + u z))]
  exact Geometry.angular_residual (U z) ω (h z) (h (z + u z)) (R (z + u z)) hU hu

/-- The inverse matrix is bounded entrywise by C, the angular source
is L-Lipschitz, and the old-frame momentum remainder is bounded by B. -/
theorem nextVelocity_regular {ρ δ C L B : ℝ} {h R : Fin d → Point d → ℂ}
    {u : Point d → Point d} {N : Fin d → Fin d → Point d → ℂ}
    (hh : ∀ j, Regular ρ (h j)) (hR : ∀ j, Regular ρ (R j))
    (hN : ∀ i j, Regular (ρ - δ) (N i j))
    (bN : ∀ i j, ∀ z ∈ strip d (ρ - δ), ‖N i j z‖ ≤ C)
    (hl : ∀ j, Compose.LocalLip (strip d ρ) (h j) L)
    (bR : ∀ j, ∀ z ∈ strip d ρ, ‖R j z‖ ≤ B)
    (hp : VectorPeriodic u) (hu : DifferentiableOn ℂ u (strip d (ρ - δ)))
    (hs : ∀ z ∈ strip d (ρ - δ), ‖u z‖ ≤ δ) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (i : Fin d) :
    Regular (ρ - δ) (nextVelocity h R u N i) ∧
      ∀ z ∈ strip d (ρ - δ), ‖nextVelocity h R u N i z‖ ≤ d * C * (L * δ + B) := by
  have hm : Set.MapsTo (fun z => z + u z) (strip d (ρ - δ)) (strip d ρ) :=
    fun z hz => strip_shift hz (hs z hz)
  have ht : strip d (ρ - δ) ⊆ strip d ρ := fun _ hz => mem_larger hz (sub_le_self _ hδ)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z m
    unfold nextVelocity
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hN i j).periodic z m, hp z m, add_right_comm z _ (u z),
      (hh j).periodic (z + u z) m, (hh j).periodic z m, (hR j).periodic (z + u z) m]
  · unfold nextVelocity
    refine DifferentiableOn.fun_sum (fun j _ => ?_)
    have hd := differentiableOn_id.add hu
    exact (hN i j).hol.mul
      ((((hh j).hol.comp hd hm).sub ((hh j).hol.mono ht)).add ((hR j).hol.comp hd hm))
  · intro z hz
    unfold nextVelocity
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, C * (L * δ + B) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_mul]
        have hz' : z + u z ∈ strip d ρ := hm hz
        have hi := hl j _ hz' _ (ht hz)
        rw [add_sub_cancel_left] at hi
        have hb := hi.trans (mul_le_mul_of_nonneg_left (hs z hz) hL)
        exact mul_le_mul (bN i j z hz)
          ((norm_add_le _ _).trans (add_le_add hb (bR j _ hz'))) (norm_nonneg _)
          ((norm_nonneg _).trans (bN i j z hz))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end KAMGeneral.Band

end
end

/- KAMGeneral.Reentry -/
section

/-! The corrected energy and velocity on the left below are not free inputs.
They are built out of the exact remainders of one graph step. On positive
remaining width both equations for the next correction are solved. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor
variable {d : ℕ}

def nextEnergy (g η : Fin d → Point d → ℂ) (R : Point d → ℂ) (u : Point d → Point d) :=
  reset (fun z => (∑ j, g j (z+u z) * η j (z+u z)) + R (z+u z))

/-- Reentry for both residuals. R₁ denotes the remainder in the old
angular frame. N represents the inverse angular derivative (1+Du)⁻¹.
The cost of the two solves is explicit; the new twist is a hypothesis. -/
theorem graph_reentry {ρ δ G A B L C D T Q γ τ σ : ℝ} {ω : Frequency d}
    {g η h R₁ : Fin d → Point d → ℂ} {R₀ : Point d → ℂ}
    {u : Point d → Point d} {N S : Fin d → Fin d → Point d → ℂ}
    (hg : ∀ j, Regular ρ (g j)) (hη : ∀ j, Regular ρ (η j)) (hR₀ : Regular ρ R₀)
    (bg : ∀ j, ∀ z ∈ strip d ρ, ‖g j z‖ ≤ G)
    (bη : ∀ j, ∀ z ∈ strip d ρ, ‖η j z‖ ≤ A)
    (bR₀ : ∀ z ∈ strip d ρ, ‖R₀ z‖ ≤ B)
    (hh : ∀ j, Regular ρ (h j)) (hR₁ : ∀ j, Regular ρ (R₁ j))
    (hN : ∀ i j, Regular (ρ - δ) (N i j))
    (bN : ∀ i j, ∀ z ∈ strip d (ρ - δ), ‖N i j z‖ ≤ C)
    (hl : ∀ j, Compose.LocalLip (strip d ρ) (h j) L)
    (bR₁ : ∀ j, ∀ z ∈ strip d ρ, ‖R₁ j z‖ ≤ D)
    (hp : VectorPeriodic u) (hu : DifferentiableOn ℂ u (strip d (ρ - δ)))
    (bu : ∀ z ∈ strip d (ρ - δ), ‖u z‖ ≤ δ) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hS : ∀ i j, Regular (mid (ρ - δ) σ) (S i j))
    (bS : ∀ i j, ∀ z ∈ strip d (mid (ρ - δ) σ), ‖S i j z‖ ≤ T)
    (hi : IsUnit (averageTwist S).det) (bQ : ∀ i j, ‖(averageTwist S)⁻¹ i j‖ ≤ Q)
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hs : σ ≤ 1) (room : 7*σ < ρ-δ) :
    let F := nextEnergy g η R₀ u
    let V := nextVelocity h R₁ u N
    let M := 2 * (d * G * A + B)
    let K := d * C * (L * δ + D)
    Regular (ρ-δ) F ∧ modes F 0 = 0 ∧
    (∀ z ∈ strip d (ρ-δ), ‖F z‖ ≤ M) ∧
    (∀ i, Regular (ρ-δ) (V i) ∧ ∀ z ∈ strip d (ρ-δ), ‖V i z‖ ≤ K) ∧
    ∃! c, NextPair ω F V S (ρ-δ) σ γ τ M K T Q c := by
  obtain ⟨he, be⟩ := energy_regular hg hη hR₀ bg bη bR₀
  obtain ⟨he', be'⟩ := he.remap be hp hu bu
  obtain ⟨hf, hz, bf⟩ := he'.reset_all (by linarith) be'
  have hv := nextVelocity_regular hh hR₁ hN bN hl bR₁ hp hu bu hδ hL
  exact ⟨hf, hz, bf, hv, next_pair hf hz bf (fun i => (hv i).1) (fun i => (hv i).2)
    hS bS hi bQ hω hγ hτ hσ hs room⟩

end KAMGeneral.Band


end
end

/- KAMGeneral.Coordinates -/
section

/-! Return the two Fréchet differential equations to the row and matrix
identities used by the graph update. Synthesis chooses explicit functions. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor Matrix
variable {d : ℕ} {ω : Frequency d} {ρ σ γ τ M G T Q : ℝ}
    {F : Point d → ℂ} {g : Fin d → Point d → ℂ}
    {S : Fin d → Fin d → Point d → ℂ} {c z : Point d}

theorem basis_apply (D : Point d →L[ℂ] ℂ) (v : Point d) :
    v ⬝ᵥ (fun j => D (Pi.single j 1)) = D v := by
  have he : (∑ j, v j • (Pi.single j 1 : Point d)) = v := by
    funext i
    rw [Finset.sum_apply, Fintype.sum_eq_single i]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j hj
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj), smul_zero]
  calc
    _ = D (∑ j, v j • (Pi.single j 1 : Point d)) := by
      simp only [dotProduct, map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [he]

def angularJac (ω : Frequency d) (F : Point d → ℂ)
    (g : Fin d → Point d → ℂ) (S : Fin d → Fin d → Point d → ℂ)
    (c z : Point d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    fderiv ℂ (inverse ω (nextSource ω F g S c i)) z (Pi.single j 1)

theorem NextPair.rows (H : NextPair ω F g S ρ σ γ τ M G T Q c)
    (hσ : 0 < σ) (hz : z ∈ strip d (inner (mid ρ σ) σ)) :
    lift ω ⬝ᵥ (fun j => actionGrad ω F j z) = -F z ∧
    angularJac ω F g S c z *ᵥ lift ω =
      (fun i => g i z) + Matrix.of (fun i j => S i j z) *ᵥ
        (c + fun j => actionGrad ω F j z) := by
  have hx := mem_larger hz (show inner (mid ρ σ) σ ≤ inner ρ σ by
    unfold mid inner; linarith)
  constructor
  · have hd : (fun j => actionGrad ω F j z) =
        fun j => fderiv ℂ (potential ω F) z (Pi.single j 1) :=
      funext fun j => (H.partials j).2 z hx
    rw [hd, basis_apply]
    exact H.first.equation z hx
  · funext i
    change (fun j => fderiv ℂ (inverse ω (nextSource ω F g S c i)) z
      (Pi.single j 1)) ⬝ᵥ lift ω = nextSource ω F g S c i z
    rw [dotProduct_comm, basis_apply]
    exact (H.second i).equation z hz

/-- A corrected energy need only agree with its residual up to a constant
on the strip. Centering removes the constant *after* the angle change. -/
theorem reset_congr_const {E R : Point d → ℂ} {b : ℂ} (hr : 0 < ρ)
    (hR : Regular ρ R) (he : ∀ x ∈ strip d ρ, E x = b + R x) :
    Set.EqOn (reset E) (reset R) (strip d ρ) := by
  have ht : sectionAt E 0 = fun x => b + sectionAt R 0 x := by
    funext x
    exact he _ (lift_add_mem (zero_mem d hr) (Function.surjInv (wrap_surjective d) x))
  have hi : MeasureTheory.Integrable (sectionAt R 0) (torusMeasure d) :=
    MeasureTheory.integrableOn_univ.mp
      ((hR.continuous_trace (zero_mem d hr)).continuousOn.integrableOn_compact'
        isCompact_univ MeasurableSet.univ)
  intro x hx
  rw [reset, reset, he x hx, zero_mode_eq_average, ht, zero_mode_eq_average,
    MeasureTheory.integral_add (MeasureTheory.integrable_const _) hi,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, add_sub_add_left_eq_sub]

end KAMGeneral.Band


end
end

/- KAMGeneral.GraphEnergy -/
section

/-! Check that the energy expression fed into graph_reentry is the centered
energy of the shifted, reparametrized graph, not a separately centered
pre-composition expression. The functions need agree only on the strip. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor Matrix
variable {d : ℕ} {ρ : ℝ}

/-- A directly usable energy identity at a single angle. The differential
hypothesis is exactly the first conclusion of NextPair.rows. -/
theorem energy_step_at (A : Matrix (Fin d) (Fin d) ℂ) (ω Hp c ds : Point d)
    (m E E₁ : ℂ) (hA : IsUnit A.det) (hs : ω ⬝ᵥ ds = -(E - m)) :
    E₁ = (m + ω ⬝ᵥ c) + ((∑ j, Step.velocity A Hp ω j * (c j + ds j)) +
      Step.energyTail E E₁ Hp (Step.shift A (c + ds))) :=
  Step.energy_split A ω Hp c ds m E E₁ hA hs

/-- Here E₁ is the shifted energy before the change of angle. E is the old
energy. Center the full new graph after the shift, using only real-slice means. -/
theorem nextEnergy_step
    (A : Point d → Matrix (Fin d) (Fin d) ℂ) (Hp ds u : Point d → Point d)
    (E E₁ : Point d → ℂ) (c ω : Point d)
    (hρ : 0 < ρ)
    (hA : ∀ z ∈ strip d ρ, IsUnit (A (z + u z)).det)
    (hs : ∀ z ∈ strip d ρ, ω ⬝ᵥ ds (z+u z) = -reset E (z+u z)) :
    let g := fun i z => Step.velocity (A z) (Hp z) ω i
    let η := fun i z => c i + ds z i
    let R := fun z => Step.energyTail (E z) (E₁ z) (Hp z) (Step.shift (A z) (c + ds z))
    Regular ρ (fun z => (∑ j, g j (z+u z) * η j (z+u z)) + R (z+u z)) →
    Set.EqOn (reset (fun z => E₁ (z+u z))) (nextEnergy g η R u) (strip d ρ) := by
  intro g η R hR
  apply reset_congr_const (b := modes E 0 + ω ⬝ᵥ c) hρ hR
  intro z hz
  exact energy_step_at _ _ _ _ _ _ _ _ (hA z hz) (hs z hz)

end KAMGeneral.Band


end
end

/- KAMGeneral.Consecutive -/
section

/-! Use the actual output of one pair of homological solves to form the
next one. Only scalar room tests, Taylor tails, inverse-Jacobian control
and the new twist need to be added to the old strip data. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor Matrix

variable {d : ℕ} {ω : Frequency d} {ρ σ γ τ M G T Q : ℝ}
    {F : Point d → ℂ} {g : Fin d → Point d → ℂ}
    {S : Fin d → Fin d → Point d → ℂ} {c : Point d}

def finished (ρ σ : ℝ) := inner (mid ρ σ) σ

def angleMove (ω : Frequency d) (F : Point d → ℂ)
    (g : Fin d → Point d → ℂ) (S : Fin d → Fin d → Point d → ℂ)
    (c z : Point d) : Point d := fun i => inverse ω (nextSource ω F g S c i) z

def increment (ω : Frequency d) (F : Point d → ℂ) (c : Point d) (j : Fin d) (z : Point d) :=
  c j + actionGrad ω F j z

def slopeBudget (d : ℕ) (σ γ τ M : ℝ) := loss 1 σ * costValue d γ τ σ M
def moveBudget (d : ℕ) (σ γ τ M G T Q : ℝ) :=
  costValue d γ τ σ (angularCost d G T Q (slopeBudget d σ γ τ M))
def shiftBudget (d : ℕ) (σ γ τ M G T Q : ℝ) :=
  boundC d Q G T (slopeBudget d σ γ τ M) + slopeBudget d σ γ τ M
def lipBudget (d : ℕ) (σ γ τ M G T Q : ℝ) :=
  loss 1 σ * (angularCost d G T Q (slopeBudget d σ γ τ M) * (3/σ)^d)

theorem NextPair.angle (H : NextPair ω F g S ρ σ γ τ M G T Q c)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : moveBudget d σ γ τ M G T Q ≤ δ) :
    VectorPeriodic (angleMove ω F g S c) ∧
    DifferentiableOn ℂ (angleMove ω F g S c) (strip d (finished ρ σ)) ∧
    ∀ z ∈ strip d (finished ρ σ), ‖angleMove ω F g S c z‖ ≤ δ := by
  refine ⟨fun z m => funext fun i => (H.second i).regular.periodic z m,
    differentiableOn_pi.mpr (fun i => (H.second i).regular.hol), ?_⟩
  exact fun z hz => (pi_norm_le_iff_of_nonneg hδ).2 fun i =>
    ((H.second i).value z hz).trans hs

theorem NextPair.jacobian (H : NextPair ω F g S ρ σ γ τ M G T Q c)
    {z : Point d} (hz : z ∈ strip d (finished ρ σ)) (v : Point d) :
    angularJac ω F g S c z *ᵥ v = fderiv ℂ (angleMove ω F g S c) z v := by
  have hd : ∀ i, DifferentiableAt ℂ (inverse ω (nextSource ω F g S c i)) z :=
    fun i => (H.second i).regular.hol.differentiableAt ((open_strip d _).mem_nhds hz)
  unfold angleMove
  rw [fderiv_pi hd]
  funext i
  change (fun j => fderiv ℂ (inverse ω (nextSource ω F g S c i)) z
    (Pi.single j 1)) ⬝ᵥ v = fderiv ℂ (inverse ω (nextSource ω F g S c i)) z v
  rw [dotProduct_comm, basis_apply]

theorem NextPair.slope (H : NextPair ω F g S ρ σ γ τ M G T Q c) (hσ : 0 < σ)
    (j : Fin d) (z : Point d) (hz : z ∈ strip d (mid ρ σ)) :
    ‖actionGrad ω F j z‖ ≤ slopeBudget d σ γ τ M := by
  have hz' := mem_larger hz (show mid ρ σ ≤ inner ρ σ from sub_le_self _ hσ.le)
  rw [(H.partials j).2 z hz']
  refine ((fderiv ℂ (potential ω F) z).le_opNorm _).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]
  exact H.first.deriv z hz'

theorem NextPair.shift (H : NextPair ω F g S ρ σ γ τ M G T Q c) (hσ : 0 < σ)
    (j : Fin d) : Regular (mid ρ σ) (increment ω F c j) ∧
      ∀ z ∈ strip d (mid ρ σ), ‖increment ω F c j z‖ ≤ shiftBudget d σ γ τ M G T Q := by
  refine ⟨⟨?_, (differentiableOn_const _).add (H.partials j).1.hol⟩, ?_⟩
  · intro z m
    unfold increment
    rw [(H.partials j).1.periodic z m]
  · intro z hz
    exact (norm_add_le _ _).trans (add_le_add (H.constant j) (H.slope hσ j z hz))

theorem Regular.spatial {X : ℝ} (h : Regular ρ F) (hρ : 0 < ρ)
    (b : ∀ z ∈ strip d ρ, ‖F z‖ ≤ X) (hσ : 0 < σ) (hs : σ ≤ 1) :
    Compose.LocalLip (strip d (inner ρ σ)) F (loss 1 σ * (X * (3/σ)^d)) := by
  obtain ⟨hw, bw⟩ := h.wiener hρ b hσ hs
  have hr : inner ρ σ ≤ ρ-σ-σ := sub_le_self _ hσ.le
  have hr' : inner ρ σ ≤ ρ := by unfold inner; linarith
  intro x hx y hy
  rw [← h.inversion hρ b (mem_larger hx hr'), ← h.inversion hρ b (mem_larger hy hr')]
  exact (hw.spatial hσ x (mem_larger hx hr) y (mem_larger hy hr)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bw (loss_pos zero_lt_one hσ).le)
      (norm_nonneg _))

def invAngular (ω : Frequency d) (F : Point d → ℂ)
    (g : Fin d → Point d → ℂ) (S : Fin d → Fin d → Point d → ℂ)
    (c : Point d) (i j : Fin d) (z : Point d) : ℂ :=
  (1 + angularJac ω F g S c z)⁻¹ i j

/-- Consecutive pairs at a fixed frequency. The displacement, linearized
source, action increment and inverse matrix in the residuals are all
functions of the old solution. The two Taylor tails remain external. -/
theorem NextPair.consecutive [NeZero d] (H : NextPair ω F g S ρ σ γ τ M G T Q c)
    {δ B C D σ' T' Q' : ℝ} {R₀ : Point d → ℂ} {R₁ : Fin d → Point d → ℂ}
    {S' : Fin d → Fin d → Point d → ℂ}
    (hg : ∀ i, Regular ρ (g i)) (bg : ∀ i, ∀ z ∈ strip d ρ, ‖g i z‖ ≤ G)
    (hS : ∀ i j, Regular (mid ρ σ) (S i j))
    (bS : ∀ i j, ∀ z ∈ strip d (mid ρ σ), ‖S i j z‖ ≤ T)
    (hR₀ : Regular (finished ρ σ) R₀) (hR₁ : ∀ i, Regular (finished ρ σ) (R₁ i))
    (bR₀ : ∀ z ∈ strip d (finished ρ σ), ‖R₀ z‖ ≤ B)
    (bR₁ : ∀ i, ∀ z ∈ strip d (finished ρ σ), ‖R₁ i z‖ ≤ D)
    (hδ : 0 ≤ δ) (budget : moveBudget d σ γ τ M G T Q ≤ δ)
    (hu : ∀ z ∈ strip d (finished ρ σ - δ), IsUnit (1 + angularJac ω F g S c z).det)
    (hN : ∀ i j, Regular (finished ρ σ - δ) (invAngular ω F g S c i j))
    (bN : ∀ i j, ∀ z ∈ strip d (finished ρ σ - δ), ‖invAngular ω F g S c i j z‖ ≤ C)
    (hS' : ∀ i j, Regular (mid (finished ρ σ - δ) σ') (S' i j))
    (bS' : ∀ i j, ∀ z ∈ strip d (mid (finished ρ σ - δ) σ'), ‖S' i j z‖ ≤ T')
    (hi : IsUnit (averageTwist S').det) (bQ : ∀ i j, ‖(averageTwist S')⁻¹ i j‖ ≤ Q')
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hs : σ ≤ 1) (hσ' : 0 < σ') (hs' : σ' ≤ 1)
    (room : 7*σ' < finished ρ σ - δ) :
    let r := finished ρ σ - δ
    let u := angleMove ω F g S c
    let E := nextEnergy g (increment ω F c) R₀ u
    let V := nextVelocity (nextSource ω F g S c) R₁ u (invAngular ω F g S c)
    let M' := 2 * (d * G * shiftBudget d σ γ τ M G T Q + B)
    let G' := d * C * (lipBudget d σ γ τ M G T Q * δ + D)
    (∀ z ∈ strip d r, (1 + angularJac ω F g S c z) *
      Matrix.of (fun i j => invAngular ω F g S c i j z) = 1) ∧
    Regular r E ∧ modes E 0 = 0 ∧ (∀ z ∈ strip d r, ‖E z‖ ≤ M') ∧
    (∀ i, Regular r (V i) ∧ ∀ z ∈ strip d r, ‖V i z‖ ≤ G') ∧
    ∃! c', NextPair ω E V S' r σ' γ τ M' G' T' Q' c' := by
  have h₁ : mid ρ σ ≤ ρ := by unfold mid inner; linarith
  have h₂ : finished ρ σ ≤ mid ρ σ := by unfold finished inner; linarith
  have hm : 0 < mid ρ σ := by linarith
  have hg' := fun i => (hg i).shrink h₁
  have bg' := fun i z (hz : z ∈ strip d (mid ρ σ)) => bg i z (mem_larger hz h₁)
  have hh : ∀ i, Regular (mid ρ σ) (nextSource ω F g S c i) :=
    angular_regular hg' (fun i => (H.partials i).1) hS c
  have bh : ∀ i, ∀ z ∈ strip d (mid ρ σ), ‖nextSource ω F g S c i z‖ ≤
      angularCost d G T Q (slopeBudget d σ γ τ M) :=
    angular_bound bg' (H.slope hσ) bS H.constant
  have hl : ∀ i, Compose.LocalLip (strip d (finished ρ σ)) (nextSource ω F g S c i)
      (lipBudget d σ γ τ M G T Q) := fun i => (hh i).spatial hm (bh i) hσ hs
  have hL : 0 ≤ lipBudget d σ γ τ M G T Q :=
    mul_nonneg (loss_pos zero_lt_one hσ).le
      (mul_nonneg ((norm_nonneg _).trans (bh 0 0 (zero_mem d hm))) (by positivity))
  obtain ⟨hp, hd, bu⟩ := H.angle hδ budget
  refine ⟨fun z hz => Matrix.mul_nonsing_inv _ (hu z hz), ?_⟩
  exact graph_reentry (fun i => (hg' i).shrink h₂)
    (fun j => (H.shift hσ j).1.shrink h₂) hR₀
    (fun i z hz => bg' i z (mem_larger hz h₂))
    (fun j z hz => (H.shift hσ j).2 z (mem_larger hz h₂)) bR₀
    (fun i => (hh i).shrink h₂) hR₁ hN bN hl bR₁ hp
    (hd.mono (fun _ hz => mem_larger hz (sub_le_self _ hδ)))
    (fun z hz => bu z (mem_larger hz (sub_le_self _ hδ))) hδ hL
    hS' bS' hi bQ hω hγ hτ hσ' hs' room

end KAMGeneral.Band

end
end

/- KAMGeneral.FourierReality -/
section

/-! Reality of the homological correction. The conjugate of mode k is
mode -k, both before and after division by i k⋅ω. Negation permutes the
whole integer lattice. The convention for the zero mode is unchanged. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor UnitAddTorus MeasureTheory
open scoped ComplexConjugate

variable {d : ℕ} {z v : Point d} {F : Point d → ℂ} {r : ℝ}

def RealPoint (z : Point d) : Prop := ∀ i, star (z i) = z i
def RealOnSlice (F : Point d → ℂ) : Prop := ∀ z, RealPoint z → star (F z) = F z

theorem real_lift (ω : Frequency d) : RealPoint (lift ω) :=
  fun j => Complex.conj_ofReal (ω j)

theorem RealPoint.mem (h : RealPoint z) (hr : 0 < r) : z ∈ strip d r := by
  intro j
  rw [Complex.conj_eq_iff_im.mp (h j), abs_zero]
  exact hr

theorem real_basis (j : Fin d) : RealPoint (Pi.single j 1) := by
  intro i
  rw [Pi.single_apply]
  split <;> simp

theorem RealPoint.add (h : RealPoint z) (hv : RealPoint v) : RealPoint (z + v) := by
  intro j
  rw [Pi.add_apply, star_add, h j, hv j]

theorem RealPoint.smul (h : RealPoint z) (a : ℝ) : RealPoint (a • z) := by
  intro j
  rw [Pi.smul_apply, star_smul, star_trivial, h j]

/-- Real line differentiation of a real trace commutes with conjugation. -/
theorem RealOnSlice.direction (h : RealOnSlice F) (hz : RealPoint z)
    (hd : DifferentiableAt ℂ F z) (hv : RealPoint v) :
    star (fderiv ℂ F z v) = fderiv ℂ F z v := by
  let a := fun t : ℝ => z + t • v
  have ha : HasDerivAt a v 0 := by
    simpa only [id_eq, one_smul] using! (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z)
  have hf : HasDerivAt (F ∘ a) (fderiv ℂ F z v) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ha (by simp [a])
  have hc : HasDerivAt (Complex.conjCLE ∘ F ∘ a) (star (fderiv ℂ F z v)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hf
  have he : Complex.conjCLE ∘ F ∘ a = F ∘ a :=
    funext fun t => h _ (hz.add (hv.smul t))
  rw [he] at hc
  exact hc.unique hf

theorem RealOnSlice.partial (h : RealOnSlice F) (hz : RealPoint z)
    (hd : DifferentiableAt ℂ F z) (j : Fin d) :
    star (fderiv ℂ F z (Pi.single j 1)) = fderiv ℂ F z (Pi.single j 1) :=
  h.direction hz hd (real_basis j)

theorem RealOnSlice.modes_conj (h : RealOnSlice F) (k : Mode d) :
    conj (modes F k) = modes F (-k) := by
  have hr (x : Tor d) : conj (sectionAt F 0 x) = sectionAt F 0 x := by
    unfold sectionAt
    rw [add_zero]
    exact h _ (real_lift _)
  unfold modes
  rw [as_integral, as_integral, ← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [map_mul, hr, ← mFourier_neg]

theorem RealOnSlice.zeroMode (h : RealOnSlice F) : star (modes F 0) = modes F 0 := by
  simpa only [Complex.star_def, neg_zero] using h.modes_conj 0

theorem RealOnSlice.reset (h : RealOnSlice F) : RealOnSlice (reset F) := by
  intro z hz
  rw [Band.reset, star_sub, h _ hz, h.zeroMode]

theorem RealOnSlice.coeff_conj (h : RealOnSlice F) (ω : Frequency d) (k : Mode d) :
    conj (coeff ω (modes F) k) = coeff ω (modes F) (-k) := by
  have hn : mode (-k) ω = -mode k ω := by
    simp only [mode, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  rw [coeff, coeff, solve, solve, map_div₀, h.modes_conj, hn, symbol, symbol,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

theorem RealPoint.phase_conj (h : RealPoint z) (k : Mode d) :
    conj (phase k z) = phase (-k) z := by
  have hc (i : Fin d) : conj (z i) = z i := h i
  simp only [phase_apply, map_mul, map_sum, Complex.conj_I, map_intCast, hc,
    Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem RealPoint.plane_conj (h : RealPoint z) (k : Mode d) :
    conj (plane k z) = plane (-k) z := by
  rw [plane, ← Complex.exp_conj, h.phase_conj k, plane]

private theorem real_sum {a : Mode d → ℂ} (ha : ∀ k, conj (a k) = a (-k)) :
    star (∑' k, a k) = ∑' k, a k := by
  rw [Complex.star_def, Complex.conj_tsum]
  exact (tsum_congr ha).trans ((Equiv.neg (Mode d)).tsum_eq a)

theorem RealOnSlice.inverse (h : RealOnSlice F) (ω : Frequency d) :
    RealOnSlice (inverse ω F) := by
  intro z hz
  unfold Band.inverse synth
  refine real_sum fun k => ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, hz.plane_conj, h.coeff_conj]

theorem RealOnSlice.potential (h : RealOnSlice F) (ω : Frequency d) :
    RealOnSlice (potential ω F) := by
  intro z hz
  rw [Band.potential, star_neg, h.inverse ω z hz]

/-- Evaluation of the derivative series in any real direction is real.
In the nonsummable case the totalized sum is zero. On the strip used by
NextPair the established derivative theorem supplies summability. -/
theorem RealOnSlice.grad_real (h : RealOnSlice F) (ω : Frequency d)
    (hz : RealPoint z) (hv : RealPoint v) :
    star (synth (grad (coeff ω (modes F))) z v) = synth (grad (coeff ω (modes F))) z v := by
  let a := fun k => plane k z • grad (coeff ω (modes F)) k
  let ev := ContinuousLinearMap.apply ℂ ℂ v
  change star (ev (∑' k, a k)) = ev (∑' k, a k)
  by_cases hs : Summable a
  · rw [ev.map_tsum hs]
    refine real_sum fun k => ?_
    simp only [a, ev, ContinuousLinearMap.apply_apply, _root_.smul_apply, grad,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_mul, hz.plane_conj,
      hv.phase_conj, h.coeff_conj]
  · rw [tsum_eq_zero_of_not_summable hs, map_zero, star_zero]

theorem RealOnSlice.actionGrad (h : RealOnSlice F) (ω : Frequency d) (j : Fin d) :
    RealOnSlice (actionGrad ω F j) := by
  intro z hz
  rw [Band.actionGrad, star_neg, h.grad_real ω hz (real_basis j)]

variable {ω : Frequency d} {g : Fin d → Point d → ℂ}
    {S : Fin d → Fin d → Point d → ℂ} {c : Point d}

theorem angle_real (hs : ∀ i, RealOnSlice (nextSource ω F g S c i))
    (hz : RealPoint z) : RealPoint (angleMove ω F g S c z) :=
  fun i => (hs i).inverse ω z hz

end KAMGeneral.Band

end
end

/- KAMUnit.Unitary -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} {ρ : ℝ} {F : MatrixData d}

/-- The index reversal in Fourier space precisely cancels conjugation of the real phases. -/
theorem synth_anti_real (hf : Wiener ρ F) (ha : Anti F)
    (θ : Frequency d) (hz : lift θ ∈ strip d ρ) (i j : ℕ) :
    star (synth F (lift θ) (j,i)) = -synth F (lift θ) (i,j) := by
  have hc (i j : ℕ) : synth F (lift θ) (i,j) = ∑' k, plane k (lift θ) * F k (i,j) :=
    ((hf.summable hz).hasSum.mapL (atSite (i,j))).tsum_eq.symm
  rw [hc,hc,tsum_star]
  calc
    _ = ∑' k, -(plane (-k) (lift θ) * F (-k) (i,j)) := by
      apply tsum_congr
      intro k
      have h : star (F k (j,i)) = -F (-k) (i,j) := by simpa only [neg_neg] using ha (-k) i j
      have hp : star (plane k (lift θ)) = plane (-k) (lift θ) := (real_lift θ).plane_conj k
      rw [star_mul,h,hp]
      ring
    _ = _ := by
      rw [tsum_neg]
      exact congrArg Neg.neg ((Equiv.neg (Mode d)).tsum_eq (fun k => plane k (lift θ) * F k (i,j)))

/-- Testing on single coordinates avoids rearrangement of a double infinite sum. -/
theorem mv_skew_inner {A : HS} (ha : ∀ i j, star (A (j,i)) = -A (i,j)) (x y : V) :
    ⟪mv A x,y⟫_ℂ = - ⟪x,mv A y⟫_ℂ := by
  let L := innerSL ℂ (mv A x)
  let R := - (innerSL ℂ x).comp (mv A)
  have h := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) y
  refine (h.mapL L).unique ((h.mapL R).congr_fun ?_)
  intro i
  change ⟪mv A x,lp.single 2 i (y i)⟫_ℂ = - ⟪x,mv A (lp.single 2 i (y i))⟫_ℂ
  rw [lp.inner_single_right,lp.inner_eq_tsum]
  have hin (a b : ℂ) : ⟪a,b⟫_ℂ = b * star a := rfl
  rw [hin,mv_apply,tsum_star,← tsum_mul_left,← tsum_neg]
  apply tsum_congr
  intro j
  rw [hin,mv_single,star_mul,ha j i]
  ring

theorem skew_opposite_norm {A : HS} (ha : ∀ i j, star (A (j,i)) = -A (i,j)) (x : V) :
    ‖x + mv A x‖ = ‖x - mv A x‖ := by
  have h : ⟪x + mv A x,x + mv A x⟫_ℂ = ⟪x - mv A x,x - mv A x⟫_ℂ := by
    rw [inner_add_left,inner_add_right,inner_add_right,inner_sub_left,inner_sub_right,
      inner_sub_right,mv_skew_inner ha x x]
    ring
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  nlinarith [norm_nonneg (x + mv A x),norm_nonneg (x - mv A x)]

/-- The Cayley equation intertwines the two opposite gauges of the half generator.
Invertibility of the minus gauge then transfers their norm equality to every vector. -/
theorem cayley_isometry (hf : Wiener ρ F) (ha : Anti F)
    (θ : Frequency d) (hz : lift θ ∈ strip d ρ) (U : HS)
    (he : U = synth F (lift θ) + mm U ((2 : ℂ)⁻¹ • synth F (lift θ)))
    (hs : ‖synth F (lift θ)‖ ≤ 1/4) (v : V) : ‖Gauge U v‖ = ‖v‖ := by
  let A := (2 : ℂ)⁻¹ • synth F (lift θ)
  have hA (i j : ℕ) : star (A (j,i)) = -A (i,j) := by
    simp only [A,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,star_mul,star_inv₀,star_ofNat,
      synth_anti_real hf ha θ hz]
    ring
  have hsmall : ‖-A‖ ≤ 1/2 := by
    unfold A
    rw [norm_neg,norm_smul,norm_inv,show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    linarith
  obtain ⟨Q,hQ⟩ := invert_gauge hsmall
  let w := Q v
  have hv : v = w - mv A w := by
    simpa only [Gauge,map_neg,neg_apply,sub_eq_add_neg] using (hQ.2 v).2.symm
  have hx : synth F (lift θ) = A + A := by
    unfold A
    rw [← add_smul,show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num,one_smul]
  have hU : mv U w = mv A w + mv A w + mv U (mv A w) := by
    have h := congrArg (fun B : HS => mv B w) he
    change mv U w = mv (synth F (lift θ) + mm U A) w at h
    rw [hx,map_add,add_apply,map_add,add_apply,mm_apply] at h
    exact h
  have heq : Gauge U v = w + mv A w := by
    rw [Gauge,hv,map_sub,hU]
    abel
  rw [heq,hv]
  exact skew_opposite_norm hA w

/-- The ordered product retains its isometry property in the operator norm limit. -/
theorem chain_isometry {X : ℕ → Point d → HS} {T : Point d → V →L[ℂ] V} {z : Point d}
    (hc : Tendsto (fun m => chain X m z) atTop (𝓝 (T z)))
    (hi : ∀ j v, ‖Gauge (X j z) v‖ = ‖v‖) (v : V) : ‖T z v‖ = ‖v‖ := by
  have hchain (m : ℕ) : ∀ w : V, ‖chain X m z w‖ = ‖w‖ := by
    induction m with
    | zero => intro w; rfl
    | succ m ih => intro w; rw [chain_succ_apply,ih,hi]
  have h : Tendsto (fun n => ‖chain X n z v‖) atTop (𝓝 ‖T z v‖) :=
    (((ContinuousLinearMap.apply ℂ V v).continuous.tendsto (T z)).comp hc).norm
  simp_rw [hchain] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end KAMDrift


end
end

/- KAMBlocks.Tail -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open Cay

def filterModes (b : Mode d → Prop) [DecidablePred b] (F : MatrixData d) :
    MatrixData d := fun k => if b k then F k else 0

structure Tail (b : Mode d → Prop) [DecidablePred b] (ρ s q : ℝ) : Prop where
  le : s ≤ ρ
  nonneg : 0 ≤ q
  filt : ∀ {F : MatrixData d}, Wiener ρ F → Wiener ρ (filterModes b F)
  small : ∀ {F : MatrixData d}, Wiener ρ F → size s (F - filterModes b F) ≤ q * size ρ F

theorem tail_full (d : ℕ) (ρ : ℝ) : Tail (fun _ : Mode d => True) ρ ρ 0 := by
  refine ⟨le_rfl,le_rfl,?_,?_⟩
  · intro F hf
    exact hf
  · intro F _
    change size ρ (F-F) ≤ _
    simp [size]

theorem tail_cut (d : ℕ) (N ρ : ℝ) {σ : ℝ} (hs : 0 < σ) :
    Tail (fun k : Mode d => length₁ k ≤ N) ρ (ρ-σ) (Real.exp (-σ*N)) :=
  ⟨sub_le_self _ hs.le,(Real.exp_pos _).le,
    fun hf => (cut_wiener N hf).1,fun hf => cut_remainder N hs hf⟩

variable [DecidablePred b]

theorem filter_block (hb : b 0) (a : ℕ → ℝ) (E : MatrixData d) :
    block (diff a) (filterModes b E) = block (diff a) E := by
  apply lp.ext
  funext i
  simp only [block_apply,filterModes,if_pos hb]

theorem skew_tail (he : ∀ k, b (-k) ↔ b k) (h : Anti E) :
    Anti (E - filterModes b E) := by
  intro k i j
  simp only [filterModes,Pi.sub_apply,he k]
  split
  · simp
  · simpa using h k i j

theorem read_block (hz : z ∈ strip d ρ) (A : HS) :
    evalW hz (lp.single 1 0 A) = A := by
  simpa [stripWeight,length₁,plane,phase_apply] using evalW_single hz (0 : Mode d) A

theorem read_op (hr : 0 ≤ ρ) (hz : z ∈ strip d ρ) (x y : W d) :
    evalW hz (op hr x y) = action (evalW hz x) (evalW hz y) := by
  have hmul (x y : W d) : evalW hz (conv hr x y) = mm (evalW hz x) (evalW hz y) :=
    conv_synth hr x y hz
  rw [op_apply,map_add,map_sub,map_smul,map_add,hmul,hmul,hmul,hmul,hmul,hmul,mm_assoc,half_add]
  rfl

theorem read_encode (hz : z ∈ strip d ρ) (hf : Wiener ρ F) :
    evalW hz (encode hf) = synth F z := by rw [evalW_apply,raw_encode]

theorem wiener_cont (hf : Wiener ρ F) (hr : r < ρ) : ContinuousOn (synth F) (strip d r) :=
  fun z hz => (hf.derivative (sub_pos.mpr hr)
    (show z ∈ strip d (ρ-(ρ-r)) by rwa [sub_sub_cancel])).continuousAt.continuousWithinAt

theorem raw_bound (hz : z ∈ strip d ρ) (e : W d) : ‖evalW hz e‖ ≤ ‖e‖ :=
  ((raw_wiener ρ e).norm_synth hz).trans_eq (raw_size ρ e)

theorem tail_solution (hr : 0 ≤ s) {y w : W d} (hw : dagger w = -w) (hy : dagger y = -y)
    (hs : ‖y‖ ≤ (1/4:ℝ)/2) :
    ∃ u : W d, u - op hr y u = w ∧ dagger u = -u ∧ ‖u‖ ≤ 2*‖w‖ := by
  obtain ⟨Q,hQ,hI⟩ := small_inverse _ (op_small hr hs le_rfl)
  have hu := (hI w).2
  have hb : Balance hr 0 0 w y (Q w) := by
    rw [Balance,map_zero,map_zero,add_zero,sub_zero]
    exact hu
  have h0 : dagger (0 : W d) = -0 := by
    apply lp.ext
    funext k
    apply lp.ext
    funext ⟨i,j⟩
    simp [dagger_entry]
  exact ⟨Q w,hu,hb.skew h0 h0 hw hy hs le_rfl,
    (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))⟩

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Inverse -/
section

/-! A uniform inverse on any symmetric Fourier mask, with a projection retaining
every entry between equal roots at mode zero. No enumeration of the roots or
dimensional bound on their eigenspaces is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {g : ℝ} {a : ℕ → ℝ} {b : Mode d → Prop}

structure Active (g : ℝ) (ω : Frequency d) (a : ℕ → ℝ) (b : Mode d → Prop) : Prop where
  pos : 0 < g
  zero : b 0
  even : ∀ k, b (-k) ↔ b k
  gap : ∀ k, b k → ∀ i j, k ≠ 0 ∨ a i ≠ a j → g ≤ |mode k ω + diff a (i,j)|

theorem entry_bound {u v : W d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k i, ‖u k i‖ ≤ c*‖v k i‖) : ‖u‖ ≤ c*‖v‖ := by
  have hv : ‖u‖ ≤ ‖c • v‖ := by
    apply lp.norm_mono (by norm_num)
    intro k
    rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc]
    exact norm_bound hc (h k)
  rwa [norm_smul,Real.norm_of_nonneg hc] at hv

private theorem extW {x y : W d} (h : ∀ k i, x k i = y k i) : x = y := by
  apply lp.ext
  funext k
  apply lp.ext
  funext i
  exact h k i

private def pfun (a : ℕ → ℝ) (x : W d) : W d :=
  lp.single 1 0 (block (diff a) (raw 0 x))

private theorem pfun_apply (a : ℕ → ℝ) (x : W d) (k : Mode d) (i : ℕ × ℕ) :
    pfun a x k i = if k = 0 ∧ diff a i = 0 then x k i else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [pfun,lp.single_apply_self,block_apply]
    simp [raw,stripWeight]
  · rw [pfun,lp.single_apply_ne _ _ _ hk]
    simp [hk]

private theorem pfun_norm (a : ℕ → ℝ) (x : W d) : ‖pfun a x‖ ≤ 1*‖x‖ := by
  rw [pfun,lp.norm_single zero_lt_one,one_mul,← raw_size 0 x]
  exact norm_block_le _ (raw_wiener 0 x)

def proj (d : ℕ) (a : ℕ → ℝ) : W d →L[ℂ] W d :=
  LinearMap.mkContinuous
    { toFun := pfun a
      map_add' := by
        intro x y
        apply extW
        intro k i
        simp only [lp.coeFn_add,Pi.add_apply,pfun_apply]
        split <;> simp
      map_smul' := by
        intro c x
        apply extW
        intro k i
        simp only [RingHom.id_apply,lp.coeFn_smul,Pi.smul_apply,pfun_apply]
        split <;> simp }
    1 (pfun_norm a)

theorem proj_apply (a : ℕ → ℝ) (x : W d) (k : Mode d) (i : ℕ × ℕ) :
    proj d a x k i = if k = 0 ∧ diff a i = 0 then x k i else 0 :=
  pfun_apply a x k i

theorem proj_eq (a : ℕ → ℝ) (x : W d) (ρ : ℝ) :
    proj d a x = lp.single 1 0 (block (diff a) (raw ρ x)) := by
  have hz : raw ρ x 0 = raw 0 x 0 := by simp [raw,stripWeight,length₁]
  have he : block (diff a) (raw ρ x) = block (diff a) (raw 0 x) := by
    apply lp.ext
    funext i
    rw [block_apply,block_apply,hz]
  rw [he]
  rfl

theorem proj_norm (d : ℕ) (a : ℕ → ℝ) : ‖proj d a‖ ≤ 1 :=
  (proj d a).opNorm_le_bound zero_le_one (pfun_norm a)

theorem proj_skew (a : ℕ → ℝ) {x : W d} (hx : dagger x = -x) :
    dagger (proj d a x) = -(proj d a x) := by
  rw [proj_eq a x 0]
  exact (anti_raw 0 hx).block_skew a

theorem proj_idem (a : ℕ → ℝ) (x : W d) : proj d a (proj d a x) = proj d a x := by
  apply extW
  intro k i
  rw [proj_apply,proj_apply]
  split <;> rfl

theorem proj_same {a' : ℕ → ℝ} (d : ℕ)
    (he : ∀ i j, a i = a j ↔ a' i = a' j) : proj d a = proj d a' := by
  ext x : 1
  apply extW
  intro k i
  simp only [proj_apply,diff,sub_eq_zero,he]

namespace Active

variable (h : Active g ω a b)

theorem alternative (h : Active g ω a b) {k : Mode d} (hk : b k) (i : ℕ × ℕ) :
    mode k ω + diff a i = 0 ∨ g ≤ |mode k ω + diff a i| := by
  by_cases he : k ≠ 0 ∨ a i.1 ≠ a i.2
  · exact .inr (h.gap k hk _ _ he)
  push Not at he
  left
  simp [diff,he.1,he.2,mode]

open scoped Classical in
private def mval (ω : Frequency d) (a : ℕ → ℝ) (b : Mode d → Prop)
    (x : W d) (k : Mode d) (i : ℕ × ℕ) : ℂ :=
  if b k then solve (mode k ω + diff a i) (x k i) else 0

private theorem mval_le (h : Active g ω a b) (x : W d) (k : Mode d) (i : ℕ × ℕ) :
    ‖mval ω a b x k i‖ ≤ g⁻¹*‖x k i‖ := by
  unfold mval
  have hn := mul_nonneg (inv_nonneg.mpr h.pos.le) (norm_nonneg (x k i))
  split
  · rename_i hk
    rcases h.alternative hk i with e|e
    · simpa only [e,solve,symbol,Complex.ofReal_zero,mul_zero,div_zero,norm_zero] using hn
    rw [inv_mul_eq_div]
    exact norm_solve h.pos e _
  · rwa [norm_zero]

private def rowVal (h : Active g ω a b) (x : W d) (k : Mode d) : HS :=
  ⟨mval ω a b x k,mem_bound (inv_nonneg.mpr h.pos.le) (mval_le h x k)⟩

private def invFun (h : Active g ω a b) (x : W d) : W d :=
  ⟨rowVal h x, by
    apply (lp.memℓp (g⁻¹ • x)).mono'
    intro k
    change ‖rowVal h x k‖ ≤ ‖g⁻¹ • x k‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.pos.le)]
    exact norm_bound (inv_nonneg.mpr h.pos.le) (mval_le h x k)⟩

private theorem invFun_apply (h : Active g ω a b) (x : W d) (k : Mode d)
    (i : ℕ × ℕ) [DecidablePred b] :
    invFun h x k i = if b k then solve (mode k ω + diff a i) (x k i) else 0 := by
  change mval ω a b x k i = _
  unfold mval
  split <;> simp_all

private theorem invFun_le (h : Active g ω a b) (x : W d) : ‖invFun h x‖ ≤ g⁻¹ * ‖x‖ :=
  entry_bound (inv_nonneg.mpr h.pos.le) (mval_le h x)

def inv (h : Active g ω a b) : W d →L[ℂ] W d :=
  LinearMap.mkContinuous
    { toFun := invFun h
      map_add' := by
        classical
        intro x y
        apply extW
        intro k i
        simp only [lp.coeFn_add,Pi.add_apply,invFun_apply]
        split <;> simp [solve,add_div]
      map_smul' := by
        classical
        intro c x
        apply extW
        intro k i
        simp only [RingHom.id_apply,lp.coeFn_smul,Pi.smul_apply,invFun_apply,smul_eq_mul]
        split <;> simp [solve,mul_div_assoc] }
    g⁻¹ (invFun_le h)

theorem inv_apply (h : Active g ω a b) (x : W d) (k : Mode d) (i : ℕ × ℕ)
    [DecidablePred b] :
    h.inv x k i = if b k then solve (mode k ω + diff a i) (x k i) else 0 :=
  invFun_apply h x k i

theorem inv_norm (h : Active g ω a b) : ‖h.inv‖ ≤ g⁻¹ :=
  h.inv.opNorm_le_bound (inv_nonneg.mpr h.pos.le) (invFun_le h)

theorem inv_skew (h : Active g ω a b) {x : W d} (hx : dagger x = -x) :
    dagger (h.inv x) = -(h.inv x) := by
  classical
  apply extW
  rintro k ⟨i,j⟩
  have he := dagger_entry x k i j
  simp only [hx,lp.coeFn_neg,Pi.neg_apply] at he
  have hm : mode (-k) ω = - mode k ω := by simp [mode, Finset.sum_neg_distrib]
  have hd : mode (-k) ω + diff a (j,i) = -(mode k ω + diff a (i,j)) := by
    rw [hm]
    simp only [diff]
    ring
  have hs (z : ℝ) : star (symbol (-z)) = symbol z := by simp [symbol]
  rw [dagger_entry,inv_apply,lp.coeFn_neg,Pi.neg_apply,lp.coeFn_neg,Pi.neg_apply,inv_apply]
  by_cases hb : b k
  · rw [if_pos ((h.even k).mpr hb),if_pos hb,solve,solve,star_div₀,hd,hs,← he,neg_div]
  · rw [if_neg (mt (h.even k).mp hb),if_neg hb,star_zero,neg_zero]

theorem recover (h : Active g ω a b) (x : W d) (ρ : ℝ) (k : Mode d) (i : ℕ × ℕ)
    [DecidablePred b] :
    symbol (mode k ω + diff a i) * raw ρ (h.inv x) k i =
      (if b k then raw ρ x k i else 0) - (if k = 0 then block (diff a) (raw ρ x) i else 0) := by
  have he : raw ρ (h.inv x) k i =
      if b k then solve (mode k ω + diff a i) (raw ρ x k i) else 0 := by
    simp only [raw,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,inv_apply]
    split <;> simp [solve,mul_div_assoc]
  rw [he]
  by_cases hk : k = 0
  · subst k
    simp only [if_pos h.zero,if_true,block_apply]
    split
    · rename_i e
      simp [e,symbol,mode]
    · rename_i e
      rw [sub_zero]
      exact symbol_solve h.pos (h.gap 0 h.zero _ _ (.inr (sub_ne_zero.mp e))) _
  · rw [if_neg hk,sub_zero]
    by_cases hb : b k
    · simp only [if_pos hb]
      exact symbol_solve h.pos (h.gap k hb _ _ (.inl hk)) _
    · simp [hb]

end Active
end KAMDrift.MatrixNF

end
end

/- KAMBlocks.InverseLip -/
section

/-! Stability does not require a common zero set for the two reduced inverses.
The projection itself can be taken identical when the root partitions agree. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω ν : Frequency d} {g : ℝ} {a a' : ℕ → ℝ} {b : Mode d → Prop}

theorem Active.inv_lip (h : Active g ω a b) (h' : Active g ν a' b)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ k, b k → ∀ i : ℕ × ℕ, |(mode k ω + diff a i) - (mode k ν + diff a' i)| ≤ D) :
    ‖h.inv - h'.inv‖ ≤ (g⁻¹)^2*D := by
  classical
  have hc := mul_nonneg (sq_nonneg g⁻¹) hD
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply entry_bound hc
  intro k i
  rw [sub_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,
    h.inv_apply,h'.inv_apply]
  by_cases hk : b k
  · rw [if_pos hk,if_pos hk]
    apply (reduced_divisor_sub h.pos (h.alternative hk i) (h'.alternative hk i) (x k i)).trans
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hd k hk i)
      (norm_nonneg _)) (sq_nonneg _)).trans_eq ?_
    rw [inv_pow,div_eq_mul_inv]
    ring
  · rw [if_neg hk,if_neg hk,sub_zero,norm_zero]
    exact mul_nonneg hc (norm_nonneg _)

theorem Active.band_lip (h : Active g ω a b) (h' : Active g ν a' b)
    {N D : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hn : ∀ k, b k → length₁ k ≤ N) (ha : ∀ i, |a i - a' i| ≤ D) :
    ‖h.inv - h'.inv‖ ≤ (g⁻¹)^2*(N*‖ω-ν‖ + 2*D) := by
  apply h.inv_lip h' (by positivity)
  intro k hk i
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add ((mode_sub_le k ω ν).trans (mul_le_mul_of_nonneg_right (hn k hk)
    (norm_nonneg _)))
  rw [diff,diff,sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (ha i.1) (ha i.2))

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Core -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open Cay

def center (a : ℕ → ℝ) (ρ : ℝ) (e : W d) : HS := block (diff a) (raw ρ e)
def generator (h : Active g ω a b) (ρ : ℝ) (e : W d) : MatrixData d := raw ρ (h.inv e)
def turn (h : Active g ω a b) (ρ : ℝ) (e : W d) := gauge ρ (generator h ρ e)

structure Transport (h : Active g ω a b) (hρ : 0 ≤ ρ) (hf : Wiener ρ F)
    (M : ℝ) (e : W d) : Prop where
  bound : ‖e‖ ≤ 2*M
  skew : dagger e = -e
  fixed : e = update hρ h.inv (proj d a) (encode hf) e
  convergence : Tendsto (fun n : ℕ => (update hρ h.inv (proj d a) (encode hf))^[n] 0)
    atTop (𝓝 e)
  rate : ∀ n : ℕ, ‖(update hρ h.inv (proj d a) (encode hf))^[n] 0 - e‖ ≤ (1/4:ℝ)^n*(2*M)
  shift : ‖e-encode hf‖ ≤ 9*g⁻¹*M^2

theorem construct (h : Active g ω a b) (hρ : 0 ≤ ρ) (hf : Wiener ρ F) (ha : Anti F)
    (hm : size ρ F ≤ M) (hb : g⁻¹*M ≤ 1/32) : ∃ e, Transport h hρ hf M e := by
  have hp := (norm_encode hf).trans_le hm
  obtain ⟨e,he,hb',hs,ht⟩ := fixed_iterates hρ h.inv_norm (proj_norm d a) hp hb
    (ha.encode_skew hf) (fun _ => h.inv_skew) (fun _ => proj_skew a)
  exact ⟨e,hb',hs,he,ht,fun n => (picard_bound hρ h.inv_norm (proj_norm d a) hp hb hb' he n).2,
    fixed_quadratic hρ h.inv_norm (proj_norm d a) hp hb hb' he⟩

theorem center_dist (a : ℕ → ℝ) (ρ : ℝ) (e f : W d) :
    ‖center a ρ e - center a ρ f‖ ≤ ‖e-f‖ := by
  have hh := ((proj d a).le_opNorm (e-f)).trans
    (mul_le_mul_of_nonneg_right (proj_norm d a) (norm_nonneg _))
  rw [map_sub,proj_eq a e ρ,proj_eq a f ρ,← lp.single_sub,lp.norm_single zero_lt_one,one_mul] at hh
  exact hh

variable {h : Active g ω a b} {hρ : 0 ≤ ρ} {hf : Wiener ρ F} {e : W d}

theorem Transport.gen_size (t : Transport h hρ hf M e) :
    size ρ (generator h ρ e) ≤ 2*(g⁻¹*M) := by
  rw [generator,raw_size]
  apply (h.inv.le_opNorm _).trans
  exact (mul_le_mul h.inv_norm t.bound (norm_nonneg _) (inv_nonneg.mpr h.pos.le)).trans_eq
    (by ring)

theorem Transport.first_order (t : Transport h hρ hf M e) :
    ‖center a ρ e - block (diff a) F‖ ≤ 9*g⁻¹*M^2 := by
  have h1 := (center_dist a ρ e (encode hf)).trans t.shift
  rwa [center,center,raw_encode] at h1

theorem Transport.identity (t : Transport h hρ hf M e) (hz : z ∈ strip d ρ) :
    let y := (2:ℂ)⁻¹ • synth (generator h ρ e) z
    synth (raw ρ e) z = synth F z + action y (center a ρ e) - action (-y) (synth F z) := by
  have ht := congrArg (evalW hz) t.fixed
  rw [update,map_sub,map_add,read_op,read_op,map_neg,map_smul,proj_eq a e ρ,read_block,
    read_encode] at ht
  exact ht

theorem center_off (a : ℕ → ℝ) (ρ : ℝ) (e : W d) {i j : ℕ} (hij : a i ≠ a j) :
    center a ρ e (i,j) = 0 := by
  simp [center,block_apply,diff,sub_eq_zero,hij]

theorem center_skew (a : ℕ → ℝ) (ρ : ℝ) (he : dagger e = -e) (i j : ℕ) :
    star (center a ρ e (j,i)) = -center a ρ e (i,j) := by
  have ht := anti_raw ρ he 0 i j
  rw [neg_zero] at ht
  simp only [center,block_apply,diff,sub_eq_zero]
  by_cases h1 : a i = a j
  · rwa [if_pos h1,if_pos h1.symm]
  · rw [if_neg h1,if_neg (Ne.symm h1),star_zero,neg_zero]

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Residual -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open Cay
variable [DecidablePred b]
variable {h : Active g ω a b} {hρ : 0 ≤ ρ} {hf : Wiener ρ F} {e : W d}

theorem Active.recovered (h : Active g ω a b) (e : W d) (hb : Tail b ρ s q) (hr : r < ρ) :
    Covariant ω a (synth (generator h ρ e))
      (fun z => synth (filterModes b (raw ρ e)) z - center a ρ e) r := by
  have hx := raw_wiener ρ (h.inv e)
  have hc := hb.filt (raw_wiener ρ e)
  have hd : 0 < ρ-r := sub_pos.mpr hr
  have hu (k : Mode d) (i : Pair) :
      symbol (mode k ω + diff a i) * raw ρ (h.inv e) k i =
        filterModes b (raw ρ e) k i - if k = 0 then block (diff a) (filterModes b (raw ρ e)) i else 0 := by
    rw [filter_block h.zero,h.recover]
    unfold filterModes
    split <;> rfl
  constructor
  · intro z hz
    exact (hx.derivative hd (show z ∈ strip d (ρ-(ρ-r)) by rwa [sub_sub_cancel])).differentiableAt.differentiableWithinAt
  intro z hz i
  have H := real_balance hc hx hu hd (show z ∈ strip d (ρ-(ρ-r)) by rwa [sub_sub_cancel])
    (mem_larger hz hr.le) i
  rw [filter_block h.zero] at H
  exact H

/-- The error is computed on the smaller strip. The nonlinear change was
already constructed on the original strip. -/
theorem Transport.residual (t : Transport h hρ hf M e) (hb : Tail b ρ s q)
    (hs : 0 ≤ s) (hsmall : g⁻¹*M ≤ 1/32) :
    ∃ R : MatrixData d, Wiener s R ∧ Anti R ∧ size s R ≤ 4*q*M ∧
      ∀ z ∈ strip d s,
        let y := (2:ℂ)⁻¹ • synth (generator h ρ e) z
        synth R z - action y (synth R z) =
          synth F z - synth (filterModes b (raw ρ e)) z + action y (center a ρ e)
            - action (-y) (synth F z) := by
  have he := raw_wiener ρ e
  have hc := hb.filt he
  have hw := (he.sub hc).restrict hb.le
  have hx : Wiener ρ (generator h ρ e) := raw_wiener ρ (h.inv e)
  have hv := hx.restrict hb.le
  have ha : Anti (generator h ρ e) := anti_raw ρ (h.inv_skew t.skew)
  let y := (2:ℂ)⁻¹ • encode hv
  have hy : dagger y = -y := by
    unfold y
    rw [dagger_half,ha.encode_skew,smul_neg]
  have hy' : ‖y‖ ≤ (1/4:ℝ)/2 := by
    unfold y
    rw [half_bound,norm_encode]
    exact div_le_div_of_nonneg_right
      ((size_restrict_le hx hb.le).trans (t.gen_size.trans (by linarith))) (by norm_num)
  have hwt := (skew_tail h.even (anti_raw ρ t.skew)).encode_skew hw
  obtain ⟨u,hu,hu',hu''⟩ := tail_solution hs hwt hy hy'
  refine ⟨raw s u,raw_wiener _ _,anti_raw _ hu',?_,?_⟩
  · rw [raw_size]
    have hh := hb.small he
    rw [raw_size] at hh
    rw [norm_encode] at hu''
    linarith [mul_le_mul_of_nonneg_left t.bound hb.nonneg]
  intro z hz
  have hz' := mem_larger hz hb.le
  have id := t.identity hz'
  have hw' : evalW hz (encode hw) =
      synth (raw ρ e) z - synth (filterModes b (raw ρ e)) z := by
    rw [read_encode,(he.restrict hb.le).synth_sub (hc.restrict hb.le) hz]
  have hr := congrArg (evalW hz) hu
  dsimp only [y] at hr
  rw [map_sub,read_op,map_smul,read_encode,hw',evalW_apply] at hr
  dsimp only at id ⊢
  rw [hr,id]
  abel

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Admission -/
section

/-! Ways to supply the uniform reduced divisor bound. A Diophantine
estimate on a finite band suffices. The full mask is available for any
autonomous separated spectrum, and for sufficiently fast periodic forcing
of a spectrum of bounded diameter. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {γ τ N D : ℝ} {a : ℕ → ℝ}

theorem active_band {ω : Frequency d} (h : UpTo γ τ N ω a)
    (hp : Separated γ (diff a)) (hg : 0 < γ) (ht : 0 ≤ τ) (hn : 0 ≤ N) :
    Active (γ / (1+N)^τ) ω a (fun k => length₁ k ≤ N) := by
  have hd : 0 < (1+N)^τ := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨div_pos hg hd,by simp [length₁,hn],fun k => by simp [length₁],?_⟩
  intro k hk i j he
  by_cases hz : k = 0
  · subst k
    have hc := hp (i,j) (sub_ne_zero.mpr (he.resolve_left (not_not.mpr rfl)))
    have hu : 1 ≤ (1+N)^τ := Real.one_le_rpow (by linarith) ht
    simpa [mode] using (div_le_self hg.le hu).trans hc
  have hl : 0 ≤ length₁ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [div_le_iff₀ hd]
  refine (h k hz hk i j).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact Real.rpow_le_rpow hl (hk.trans (by linarith)) ht

private theorem active_full {ω : Frequency d} (hp : Separated γ (diff a)) (hg : 0 < γ)
    (h : ∀ k : Mode d, k ≠ 0 → ∀ i j, γ ≤ |mode k ω + diff a (i,j)|) :
    Active γ ω a (fun _ => True) := by
  refine ⟨hg,trivial,fun _ => Iff.rfl,?_⟩
  intro k _ i j he
  by_cases hz : k = 0
  · subst k
    simpa [mode] using hp (i,j) (sub_ne_zero.mpr (he.resolve_left (not_not.mpr rfl)))
  exact h k hz i j

theorem active_zero {ω : Frequency 0} (hp : Separated γ (diff a)) (hg : 0 < γ) :
    Active γ ω a (fun _ => True) := by
  apply active_full hp hg
  intro k hk
  exact (hk (Subsingleton.elim _ _)).elim

theorem active_one {ω : Frequency 1} (hp : Separated γ (diff a)) (hg : 0 < γ)
    (ha : ∀ i j, |a i - a j| ≤ D) (hw : D + γ ≤ |ω 0|) :
    Active γ ω a (fun _ => True) := by
  apply active_full hp hg
  intro k hk i j
  have hk0 : k 0 ≠ 0 := by
    intro e
    apply hk
    funext m
    rw [Subsingleton.elim m 0]
    exact e
  have hh : 1 ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hm : |ω 0| ≤ |mode k ω| := by
    rw [mode,Fin.sum_univ_one,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hh
  have hc := abs_sub (mode k ω + (a i - a j)) (a i - a j)
  rw [add_sub_cancel_right] at hc
  rw [diff]
  linarith [ha i j]

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Form -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open Cay

/-- One analytic change, common to all interior strips. B may be a
non-scalar matrix on each eigenspace, including infinite eigenspaces. -/
structure Form (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d) (ρ s M g q : ℝ)
    (B : HS) (H : Point d → HS) (R : MatrixData d) : Prop where
  positive : 0 < s
  width : s ≤ ρ
  input : Wiener ρ F
  anti : Anti F
  sizeBound : size ρ F ≤ M
  off : ∀ i j, a i ≠ a j → B (i,j) = 0
  skew : ∀ i j, star (B (j,i)) = -B (i,j)
  bound : ‖B‖ ≤ 2*M
  expansion : ‖B - block (diff a) F‖ ≤ 9*g⁻¹*M^2
  hol : ∀ r : ℝ, 0 < r → r < ρ → DifferentiableOn ℂ H (strip d r)
  close : ∀ z ∈ strip d ρ, ‖H z‖ ≤ 4*(g⁻¹*M)
  unitary : ∀ θ : Frequency d, ∀ v : V, ‖Gauge (H (lift θ)) v‖ = ‖v‖
  residual : Wiener s R
  residualAnti : Anti R
  small : size s R ≤ 4*q*M
  conjugacy : ∀ r : ℝ, 0 < r → r < s →
    Change ω a (synth F) H (fun z => B + synth R z) r (4*(g⁻¹*M))

variable {h : Active g ω a b} {hρ : 0 ≤ ρ} {hf : Wiener ρ F} {e : W d}

theorem Transport.realize [DecidablePred b] (t : Transport h hρ hf M e)
    (ht : Tail b ρ s q) (hs : 0 < s) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : g⁻¹*M ≤ 1/32) :
    ∃ R, Form ω a F ρ s M g q (center a ρ e) (turn h ρ e) R := by
  obtain ⟨R,hR,hA,hB,hi⟩ := t.residual ht hs.le hsmall
  let X := generator h ρ e
  have hx : Wiener ρ X := raw_wiener _ _
  have ax : Anti X := anti_raw ρ (h.inv_skew t.skew)
  have sx : size ρ X ≤ 1/4 := t.gen_size.trans (by linarith)
  have sg := gauge_spec hρ hx sx
  have sz (z) (hz : z ∈ strip d ρ) := (hx.norm_synth hz).trans sx
  have close (z) (hz : z ∈ strip d ρ) : ‖turn h ρ e z‖ ≤ 4*(g⁻¹*M) := by
    apply (gauge_bound (sg.2 z hz) (sz z hz)).trans
    linarith [(hx.norm_synth hz).trans t.gen_size]
  have hzθ (θ : Frequency d) := (real_lift θ).mem (hs.trans_le ht.le)
  refine ⟨R,hs,ht.le,hf,ha,hm,fun i j => center_off a ρ e,
    center_skew a ρ t.skew,(norm_block_le _ (raw_wiener ρ e)).trans
      ((raw_size ρ e).trans_le t.bound),t.first_order,sg.1,close,
    fun θ v => cayley_isometry hx ax θ (hzθ θ) _ (sg.2 _ (hzθ θ)) (sz _ (hzθ θ)) v,
    hR,hA,hB,?_⟩
  intro r hr hsr
  have hr' := hsr.trans_le ht.le
  have hzr := fun {z} (hz : z ∈ strip d r) => mem_larger hz hr'.le
  have hc := h.recovered e ht hr'
  have cont := (wiener_cont (ht.filt (raw_wiener ρ e)) hr').sub
    (continuousOn_const (c := center a ρ e))
  obtain ⟨D,hD,he⟩ := cayley_covariant hc cont (sg.1 r hr hr')
    (fun z hz => sg.2 z (hzr hz)) (fun z hz => sz _ (hzr hz))
  refine ⟨⟨hD.1,?_⟩,gauge_period _ _,fun z hz => close z (hzr hz),
    fun z hz => invert_gauge ((close z (hzr hz)).trans (by linarith))⟩
  intro z hz i
  unfold turn
  rw [hD.2 z hz i, algebra _ _ _ _ _ _ _ (sz z (hzr hz)) (sg.2 z (hzr hz))
    (he z hz) (hi z (mem_larger hz hsr.le))]
  rfl

theorem normal_form [DecidablePred b] (h : Active g ω a b)
    (ht : Tail b ρ s q) (hs : 0 < s) (hf : Wiener ρ F) (ha : Anti F)
    (hm : size ρ F ≤ M) (hsmall : g⁻¹*M ≤ 1/32) :
    ∃ B H R, Form ω a F ρ s M g q B H R := by
  obtain ⟨e,t⟩ := construct h (hs.le.trans ht.le) hf ha hm hsmall
  exact ⟨_,_,t.realize ht hs ha hm hsmall⟩

theorem finite_band (h : UpTo γ τ N ω a) (hp : Separated γ (diff a))
    (hg : 0 < γ) (ht : 0 ≤ τ) (hn : 0 ≤ N) (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : (γ/(1+N)^τ)⁻¹*M ≤ 1/32) :
    ∃ B H R, Form ω a F ρ (ρ/2) M (γ/(1+N)^τ) (Real.exp (-(ρ/2)*N)) B H R := by
  have hh := tail_cut d N ρ (half_pos hr)
  rw [sub_half] at hh
  exact normal_form (active_band h hp hg ht hn) hh (half_pos hr) hf ha hm hsmall

end KAMDrift.MatrixNF

end
end

/- KAMUnit.Propagator -/
section

/-! On real phases a surjective Hilbert isometry identifies the full flow
with a diagonal rotation. The resulting propagator has two time arguments. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {a A : ℕ → ℝ} {P : Point d → HS}
  {G : Point d → V →L[ℂ] V} {r : ℝ}

/-- No upper bound on the diagonal frequencies is needed. -/
def freeUnitary (A : ℕ → ℝ) (t : ℝ) : V ≃ₗᵢ[ℂ] V where
  toFun := rotateR A t
  invFun := rotateR A (-t)
  left_inv x := by rw [← rotateR_add,neg_add_cancel,rotateR_zero]
  right_inv x := by rw [← rotateR_add,add_neg_cancel,rotateR_zero]
  map_add' x y := by
    apply lp.ext
    funext i
    change _ * (x i + y i) = _ * x i + _ * y i
    rw [mul_add]
  map_smul' c x := by
    apply lp.ext
    funext i
    change _ * (c * x i) = c * (_ * x i)
    ring
  norm_map' := norm_rotateR A t

/-- Surjectivity comes from the analytic inverse. Norm preservation alone would
not give surjectivity on an infinite-dimensional Hilbert space. -/
theorem DiagonalFlow.isometryEquivAt (flow : DiagonalFlow ω a A P G r)
    {z : Point d} (hz : z ∈ strip d r) (hi : ∀ v, ‖G z v‖ = ‖v‖) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ x, U x = G z x := by
  obtain ⟨Q,_,hQ⟩ := flow.inverse z hz
  let L : V →ₗᵢ[ℂ] V := ⟨(G z).toLinearMap,hi⟩
  have hs : Function.Surjective L := fun x => ⟨Q x,(hQ x).1⟩
  exact ⟨LinearIsometryEquiv.ofSurjective L hs,fun _ => rfl⟩

/-- The exact two-time unitary propagator on the real orbit through a real phase.
Its law holds for every triple of times, including the backwards direction. -/
theorem DiagonalFlow.unitary_propagator (flow : DiagonalFlow ω a A P G r)
    (hi : ∀ (θ : Frequency d) (v : V), ‖G (lift θ) v‖ = ‖v‖)
    (θ : Frequency d) (hz : lift θ ∈ strip d r) :
    ∃ S : ℝ → ℝ → V ≃ₗᵢ[ℂ] V,
      (∀ s x, S s s x = x) ∧
      (∀ s t u x, S t u (S s t x) = S s u x) ∧
      ∀ s x, IsTrajectory ω a P (path ω (lift θ) s) (fun t => S s (s+t) x) ∧
        ∀ v, IsTrajectory ω a P (path ω (lift θ) s) v → v 0 = x →
          v = fun t => S s (s+t) x := by
  have hU (s : ℝ) : ∃ U : V ≃ₗᵢ[ℂ] V, ∀ x, U x = G (path ω (lift θ) s) x := by
    apply flow.isometryEquivAt (path_mem hz ω s)
    have e : path ω (lift θ) s = lift (θ + s • ω) := by
      funext i
      simp [path,lift,Complex.real_smul]
    rw [e]
    exact hi _
  choose U hu using hU
  let S := fun s t : ℝ => ((U s).symm.trans (freeUnitary A (t-s))).trans (U t)
  have hs (s t : ℝ) (x : V) : S s t x = U t (rotateR A (t-s) ((U s).symm x)) := rfl
  refine ⟨S,?_,?_,?_⟩
  · intro s x
    rw [hs,sub_self,rotateR_zero,LinearIsometryEquiv.apply_symm_apply]
  · intro s t u x
    rw [hs,hs,hs,LinearIsometryEquiv.symm_apply_apply,← rotateR_add,sub_add_sub_cancel]
  · intro s x
    obtain ⟨w,_,hw0,htr,_,huniq⟩ := flow.dynamics _ (path_mem hz ω s) x
    have hw : (U s).symm x = w := by
      apply (U s).injective
      rw [LinearIsometryEquiv.apply_symm_apply,hu]
      simpa only [limitingWave,path_zero,rotateR_zero] using hw0.symm
    have heq : (fun t => S s (s+t) x) = limitingWave ω A G (path ω (lift θ) s) w := by
      funext t
      rw [hs,hu,hw,add_sub_cancel_left,limitingWave,path_add]
    rw [heq]
    exact ⟨htr,huniq⟩

open scoped InnerProductSpace

/-- Conservation for every pair of trajectories, with arbitrary Hilbert initial data. -/
theorem DiagonalFlow.unitary_conservation (flow : DiagonalFlow ω a A P G r)
    (hi : ∀ (θ : Frequency d) (v : V), ‖G (lift θ) v‖ = ‖v‖)
    {θ : Frequency d} (hz : lift θ ∈ strip d r)
    {u v : ℝ → V} (hu : IsTrajectory ω a P (lift θ) u)
    (hv : IsTrajectory ω a P (lift θ) v) (t : ℝ) :
    ‖u t‖ = ‖u 0‖ ∧ ⟪u t,v t⟫_ℂ = ⟪u 0,v 0⟫_ℂ := by
  obtain ⟨S,_,_,h⟩ := flow.unitary_propagator hi θ hz
  have hsol (w : ℝ → V) (hw : IsTrajectory ω a P (lift θ) w) : w t = S 0 t (w 0) := by
    have h0 : IsTrajectory ω a P (path ω (lift θ) 0) w := by rwa [path_zero]
    simpa only [zero_add] using congrFun ((h 0 (w 0)).2 w h0 rfl) t
  rw [hsol u hu,hsol v hv]
  exact ⟨(S 0 t).norm_map _,(S 0 t).inner_map_map _ _⟩

end KAMDrift


end
end

/- KAMBlocks.Stability -/
section

/-! Sharp all-time stability for inhomogeneous coordinate solutions.
The unbounded generator is removed before differentiating the energy. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {ρ C : ℝ} {F : MatrixData d} {ω θ : Frequency d} {a : ℕ → ℝ}
    {u v E : ℝ → V}

private theorem norm_grow (w : ℝ → V) (b : ℝ → ℝ)
    (h : ∀ t, HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * b t) t)
    (hc : 0 ≤ C) (hb : ∀ t, |b t| ≤ ‖w t‖ * C) (s t : ℝ) :
    ‖w t‖ ≤ ‖w s‖ + C * |t-s| := by
  have H (ε : ℝ) (hε : 0 < ε) : ‖w t‖ ≤ ‖w s‖ + C * |t-s| + ε := by
    let f : ℝ → ℝ := fun x => Real.sqrt (‖w x‖^2 + ε^2)
    have hf (x : ℝ) : 0 < f x := by unfold f; positivity
    have hn (x : ℝ) : ‖w x‖ ≤ f x := by
      unfold f
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg ε])
    have hd (x : ℝ) : HasDerivAt f (2 * b x / (2 * f x)) x := by
      exact ((h x).add_const (ε^2)).sqrt (by positivity)
    have bound (x : ℝ) : ‖deriv f x‖ ≤ C := by
      rw [(hd x).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos
        (show (0:ℝ)<2 by norm_num),abs_of_pos (mul_pos zero_lt_two (hf x))]
      apply (div_le_iff₀ (mul_pos zero_lt_two (hf x))).mpr
      linarith only [hb x,mul_le_mul_of_nonneg_right (hn x) hc]
    have hm := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => (hd x).differentiableAt) (fun x _ => bound x) (Set.mem_univ s) (Set.mem_univ t)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hm
    have hu : f s ≤ ‖w s‖ + ε := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
      nlinarith [mul_nonneg (norm_nonneg (w s)) hε.le]
    linarith only [hn t,hu,(le_abs_self _).trans hm]
  by_contra! h'
  linarith only [h',H ((‖w t‖-(‖w s‖+C*|t-s|))/2) (by linarith only [h'])]

private theorem sq_derivative {w : ℝ → V} {t : ℝ} {x y : V}
    (hw : HasDerivAt w (x+y) t)
    (hs : ⟪x,w t⟫_ℂ = -⟪w t,x⟫_ℂ) :
    HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * (⟪w t,y⟫_ℂ).re) t := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have hm := hw.norm_sq
  have hx : (⟪w t,x⟫_ℂ).re = 0 := by
    have hi : (⟪w t,x⟫_ℂ).re = (⟪x,w t⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) (w t) x
    rw [hs,Complex.neg_re] at hi
    linarith
  change HasDerivAt _ (2 * (⟪w t,x+y⟫_ℂ).re) t at hm
  rw [inner_add_right,Complex.add_re,hx,zero_add] at hm
  exact hm

/-- The initial error and the integrated uniform defect add with constant one. -/
theorem forced_distance (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F)
    (hu : IsTrajectory ω a (synth F) (lift θ) u)
    (hv : Forced ω a (synth F) (lift θ) v E) (hE : ∀ s, ‖E s‖ ≤ C) (s t : ℝ) :
    ‖v t-u t‖ ≤ ‖v s-u s‖ + C * |t-s| := by
  have hp : ContinuousOn (synth F) (strip d (ρ-ρ/2)) :=
    fun z hz => (hf.derivative (half_pos hr) hz).continuousAt.continuousWithinAt
  have hz : lift θ ∈ strip d (ρ-ρ/2) := (real_lift θ).mem (by linarith)
  let w := fun x => unperturb a v x - unperturb a u x
  let b := fun x => (⟪w x,unperturb a E x⟫_ℂ).re
  have hw (x : ℝ) : w x = rotateR a (-x) (v x-u x) := (rotateR_sub ..).symm
  have h (x : ℝ) : HasDerivAt (fun y => ‖w y‖ ^ 2) (2 * b x) x := by
    have h1 := (hv.ode hp hz x).sub (hu.ode hp hz x)
    rw [← pulled,← pulled,add_sub_right_comm,← rotateR_sub,← map_sub] at h1
    refine sq_derivative (w:=w) h1 ?_
    have hi (y z : V) : ⟪rotateR a (-x) y,rotateR a (-x) z⟫_ℂ = ⟪y,z⟫_ℂ :=
      (freeUnitary a (-x)).inner_map_map y z
    have hpath : path ω (lift θ) x = lift (θ+x • ω) := by
      funext i; simp [path,lift,Complex.real_smul]
    rw [hw,hi,hi,hpath]
    exact mv_skew_inner (synth_anti_real hf ha _ ((real_lift _).mem hr)) _ _
  have hb (x : ℝ) : |b x| ≤ ‖w x‖ * C :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [unperturb,norm_rotateR]; exact hE x) (norm_nonneg _)))
  have le := norm_grow w b h ((norm_nonneg _).trans (hE 0)) hb s t
  rwa [hw,hw,norm_rotateR,norm_rotateR] at le

theorem forced_stability (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F)
    (hu : IsTrajectory ω a (synth F) (lift θ) u)
    (hv : Forced ω a (synth F) (lift θ) v E) (h0 : v 0 = u 0)
    (hE : ∀ s, ‖E s‖ ≤ C) (t : ℝ) : ‖v t-u t‖ ≤ C * |t| := by
  simpa only [h0,sub_self,norm_zero,zero_add,sub_zero] using
    forced_distance hr hf ha hu hv hE 0 t

end KAMDrift.MatrixNF

end
end
