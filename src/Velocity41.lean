import Dual41
import KickDefs41

/-! Differentiate a true Hamiltonian pullback in the fibre, then
use time-dependent symplecticity to recover the velocity. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
open Filter Topology
open scoped InnerProductSpace ContDiff

theorem Kick41.velocity {T : Point40 d → Pair25} {K W H : Pair25 → ℝ}
    {b : Frequency d} {x u v : Pair25} (ht : Kick41 b Ω T K)
    (he : ∀ y, -K y + H (T (b,y)) = W y)
    (hW : HasFDerivAt W (pairing21 ((-Complex.I) • u)) x)
    (hH : HasFDerivAt H (pairing21 ((-Complex.I) • v)) (T (b,x))) :
    fderiv ℝ T (b,x) (Ω,u) = v := by
  let Y := fun y => T (b,y)
  have hs : H ∘ Y = W + K := by
    funext y
    rw [Pi.add_apply,← he]
    simp only [Function.comp_apply,Y]
    ring
  have hd := hH.comp x (ht.fibre x).hasFDerivAt
  change HasFDerivAt (H ∘ Y)
    ((pairing21 ((-Complex.I) • v)).comp (fderiv ℝ Y x)) x at hd
  rw [hs] at hd
  have ha := hd.unique (hW.add (ht.action x).hasFDerivAt)
  apply symp41_ext
  intro y
  obtain ⟨w,rfl⟩ := ht.surj x y
  rw [ht.eq]
  exact (congrArg (fun L : Pair25 →L[ℝ] ℝ => L w) ha).symm
