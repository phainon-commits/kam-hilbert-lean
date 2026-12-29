import KickTriple41

/-! Pullback order agrees with Chain40.physical and Chain40.bundle. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b w : E}
  {T U : E × Pair25 → Pair25} {K L : Pair25 → ℝ}

namespace Chain40
variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ}
  (c : Chain40 Ω δ γ γ₀ h e)

theorem bundle_action41 (μ : ℝ) (b w : Frequency d) (n : ℕ)
    (x : Pair25) (A : Frequency d →L[ℝ] ℝ) :
    (c.bundle μ n (b,x,A)).2.2 w = A w + (c.bundle μ n (b,x,0)).2.2 w := by
  induction n generalizing x A with
  | zero =>
    change A w = A w + (0 : Frequency d →L[ℝ] ℝ) w
    rw [zero_apply,add_zero]
  | succ n ih =>
    let F := scale40 μ (c.G n).p
    let G := scale40 μ (c.G n).q
    let H := scale40 μ (c.G n).t
    let y := tripleMap40 F G H (b,x)
    change (c.bundle μ n (b,y,tripleAction40 F G H b x A)).2.2 w =
      A w + (c.bundle μ n (b,y,tripleAction40 F G H b x 0)).2.2 w
    rw [ih y (tripleAction40 F G H b x A),ih y (tripleAction40 F G H b x 0),
      tripleAction41 F G H b x A,add_assoc]

theorem kick41 (μ : ℝ) (b w : Frequency d) (n : ℕ) :
    Kick41 b w (fun z => c.physical μ z.1 n z.2)
      (fun y => (c.bundle μ n (b,y,0)).2.2 w) := by
  induction n with
  | zero =>
    exact (kick41_id b w).congr fun y => by
      change 0 = (0 : Frequency d →L[ℝ] ℝ) w
      rw [zero_apply]
  | succ n ih =>
    have hd {f : Frequency d → ℝ} (hf : Differentiable ℝ f) :
        DifferentiableAt ℝ (scale40 μ f) b := (hf b).const_mul _
    have ha := c.solve n
    have ht := tripleKick41 (hd ha.da) (hd ha.db) (hd ha.dc) w
    exact (ih.comp ht).congr fun y => (c.bundle_action41 μ b w n _ _).symm

end Chain40
end KAMDrift.MatrixNF
