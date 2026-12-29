import Free41
import Kick41
import Shadow41
import Velocity41

/-! Transport the Hamiltonian velocity through each finite pullback before
passing to the real-time limit along an orbit in the balanced shell. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}

/-- Real lift of the prescribed angular translation. -/
def angle41 (Ω b : Frequency d) (s : ℝ) : Frequency d := b + s • Ω

theorem angle41_deriv (Ω b : Frequency d) (s : ℝ) : HasDerivAt (angle41 Ω b) Ω s := by
  simpa only [angle41,one_smul] using! (((hasDerivAt_id' s).smul_const Ω).const_add b)

/-- The target vector on the shell is the Hamiltonian vector of the original
reduced energy, evaluated at the mass selected by the iteration. -/
theorem target41_hamiltonian (hf : Differentiable ℝ f) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) :
    HasFDerivAt (fun y => seedEnergy40 ε f (b,y)/4)
      (pairing21 ((-Complex.I) • target41 m ε f b x)) x := by
  simpa only [target41,sourceRow40] using (seedEnergy40_model hf m ε).ham41 hz

variable {c : Chain40 Ω δ γ γ₀ h e}

theorem Original40.velocity41 (o : Original40 c μ m ε f) (hf : Differentiable ℝ f)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (n : ℕ) :
    fderiv ℝ (fun z : Point40 d => c.physical m z.1 n z.2) (b,x)
      (Ω,rowField41 δ ((c.corrected n).p b) ((c.corrected n).q b) ((c.corrected n).t b) x) =
      target41 m ε f b (c.physical m b n x) := by
  apply (c.kick41 m b Ω n).velocity
    (W := fun y => c.bare m (seedEnergy40 ε f) n (b,y)/4)
    (H := fun y => seedEnergy40 ε f (b,y)/4)
  · intro y
    simpa only [zero_apply,neg_zero,zero_add] using
      c.bare_energy m (seedEnergy40 ε f) n b y 0
  · exact (o.models n).ham41 hz
  · exact target41_hamiltonian hf (c.physical_shell hz n)

theorem Original40.finite_follow41 (o : Original40 c μ m ε f) (hf : Differentiable ℝ f)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (n : ℕ) (s : ℝ) :
    let a := angle41 Ω b s
    let y := free41 m δ x s
    HasDerivAt (fun t => c.physical m (angle41 Ω b t) n (free41 m δ x t))
      (target41 m ε f a (c.physical m a n y) + c.defect41 m n a y) s := by
  let a := angle41 Ω b s
  let y := free41 m δ x s
  let T := fun z : Point40 d => c.physical m z.1 n z.2
  let F := rowField41 δ 0 0 0 y
  let W := rowField41 δ ((c.corrected n).p a) ((c.corrected n).q a) ((c.corrected n).t a) y
  have hp : HasDerivAt (fun t => (angle41 Ω b t,free41 m δ x t)) (Ω,F) s :=
    (angle41_deriv Ω b s).prodMk (hz.free41_deriv o.pos δ s)
  have hd := ((c.kick41 m a Ω n).joint y).hasFDerivAt.comp_hasDerivAt s hp
  change HasDerivAt (fun t => T (angle41 Ω b t,free41 m δ x t)) (fderiv ℝ T (a,y) (Ω,F)) s at hd
  have hD : fderiv ℝ T (a,y) (0,F-W) = c.defect41 m n a y := by
    change fderiv ℝ T (a,y) (0,F-W) = fderiv ℝ (fun u => T (a,u)) y (F-W)
    exact fibre41_deriv ((c.kick41 m a Ω n).joint y) (F-W)
  have hV : fderiv ℝ T (a,y) (Ω,W) = target41 m ε f a (T (a,y)) :=
    o.velocity41 hf (hz.free41_mem δ s a) n
  have hsplit : ((Ω,F) : Point40 d) = (Ω,W) + (0,F-W) := by
    apply Prod.ext
    · exact (add_zero _).symm
    · change F = W + (F-W)
      abel
  rw [hsplit,map_add,hV,hD] at hd
  exact hd

theorem Original40.orbit41 (o : Original40 c μ m ε f) (hh : 0 < h) (he : 0 ≤ e)
    (hf : Differentiable ℝ f) {B : ℝ} (hB : ∀ b, |f b| ≤ B)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (s : ℝ) :
    HasDerivAt (fun t => c.limit41 m (angle41 Ω b t) (free41 m δ x t))
      (target41 m ε f (angle41 Ω b s) (c.limit41 m (angle41 Ω b s) (free41 m δ x s))) s :=
  c.follow41 hh he hB (fun t => hz.free41_mem δ t (angle41 Ω b t))
    (fun n t => o.finite_follow41 hf hz n t) s

end KAMDrift.MatrixNF
