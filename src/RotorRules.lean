import RotorCore
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! Algebra and directional calculus on the real analytic strips. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
namespace KAMRotor

variable {d : ℕ}

variable {r s M N : ℝ} {f g : Fn d} {z v e : Point d}

theorem reg_diff (hf : Regular r f) (hz : z ∈ strip d r) :
    DifferentiableAt ℂ f z :=
  hf.hol.differentiableAt ((open_strip d r).mem_nhds hz)

theorem RF.diff (hf : RF r f) (hz : z ∈ strip d r) :
    DifferentiableAt ℂ f z := reg_diff hf.reg hz

theorem RF.shrink (hf : RF r f) (hs : s ≤ r) : RF s f :=
  ⟨hf.reg.shrink hs, hf.real⟩

theorem RF.const {a : ℂ} (ha : star a = a) : RF r (fun _ : Point d => a) :=
  ⟨⟨fun _ _ => rfl, differentiableOn_const _⟩, fun _ _ => ha⟩

theorem RF.zero : RF r (0 : Fn d) := RF.const (a := 0) (by simp)

theorem RF.one : RF r (1 : Fn d) := RF.const (a := 1) (by simp)

theorem RF.add (hf : RF r f) (hg : RF r g) : RF r (f + g) := by
  refine ⟨⟨?_, hf.reg.hol.add hg.reg.hol⟩, ?_⟩
  · intro x m
    simp only [Pi.add_apply, hf.reg.periodic x m, hg.reg.periodic x m]
  · intro x hx
    rw [Pi.add_apply, star_add, hf.real x hx, hg.real x hx]

theorem RF.sub (hf : RF r f) (hg : RF r g) : RF r (f - g) := by
  refine ⟨⟨?_, hf.reg.hol.sub hg.reg.hol⟩, ?_⟩
  · intro x m
    simp only [Pi.sub_apply, hf.reg.periodic x m, hg.reg.periodic x m]
  · intro x hx
    rw [Pi.sub_apply, star_sub, hf.real x hx, hg.real x hx]

theorem RF.mul (hf : RF r f) (hg : RF r g) : RF r (f * g) := by
  refine ⟨⟨?_, hf.reg.hol.mul hg.reg.hol⟩, ?_⟩
  · intro x m
    simp only [Pi.mul_apply, hf.reg.periodic x m, hg.reg.periodic x m]
  · intro x hx
    rw [Pi.mul_apply, star_mul, hf.real x hx, hg.real x hx, mul_comm]

theorem RF.inv (hf : RF r f) (hne : ∀ x ∈ strip d r, f x ≠ 0) :
    RF r f⁻¹ := by
  refine ⟨⟨?_, hf.reg.hol.inv hne⟩, ?_⟩
  · intro x m
    simp only [Pi.inv_apply, hf.reg.periodic x m]
  · intro x hx
    rw [Pi.inv_apply, star_inv₀, hf.real x hx]

theorem Bnd.shrink (hf : Bnd r f M) (hs : s ≤ r) : Bnd s f M :=
  fun _ hz => hf _ (mem_larger hz hs)

theorem DBnd.shrink (hf : DBnd r f M) (hs : s ≤ r) : DBnd s f M :=
  fun _ hz => hf _ (mem_larger hz hs)

theorem Bnd.mono (hf : Bnd r f M) (h : M ≤ N) : Bnd r f N :=
  fun x hx => (hf x hx).trans h

theorem DBnd.mono (hf : DBnd r f M) (h : M ≤ N) : DBnd r f N :=
  fun x hx => (hf x hx).trans h

theorem Bnd.add (hf : Bnd r f M) (hg : Bnd r g N) : Bnd r (f + g) (M + N) :=
  fun x hx => (norm_add_le (f x) (g x)).trans (add_le_add (hf x hx) (hg x hx))

theorem DBnd.add (df : DBnd r f M) (dg : DBnd r g N) (hf : Regular r f)
    (hg : Regular r g) : DBnd r (f + g) (M + N) := by
  intro x hx
  rw [fderiv_add (reg_diff hf hx) (reg_diff hg hx)]
  exact (norm_add_le _ _).trans (add_le_add (df x hx) (dg x hx))

theorem Bnd.mul (hf : Bnd r f M) (hg : Bnd r g N) : Bnd r (f * g) (M * N) := by
  intro x hx
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hf x hx) (hg x hx) (norm_nonneg _) ((norm_nonneg _).trans (hf x hx))

theorem DBnd.direction (hf : DBnd r f M) (hv : ‖v‖ ≤ 1) : Bnd r (dir v f) M := by
  intro x hx
  exact ((fderiv ℂ f x).le_of_opNorm_le (hf x hx) v).trans
    ((mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans (hf x hx))).trans_eq (mul_one M))

theorem dir_add (v : Point d) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) :
    dir v (f + g) z = dir v f z + dir v g z := by
  unfold dir
  rw [fderiv_add hf hg, ContinuousLinearMap.add_apply]

theorem dir_sub (v : Point d) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) :
    dir v (f - g) z = dir v f z - dir v g z := by
  unfold dir
  rw [fderiv_sub hf hg, ContinuousLinearMap.sub_apply]

theorem dir_mul (v : Point d) (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) :
    dir v (f * g) z = f z * dir v g z + g z * dir v f z := by
  unfold dir
  rw [fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]
  rfl

theorem dir_const (v : Point d) (a : ℂ) (x : Point d) :
    dir v (fun _ => a) x = 0 := by
  simp [dir]

theorem dir_one (v x : Point d) : dir v 1 x = 0 := dir_const v 1 x

theorem dir_congr (v : Point d) (heq : Set.EqOn f g (strip d r))
    (hz : z ∈ strip d r) : dir v f z = dir v g z := by
  have he : f =ᶠ[𝓝 z] g :=
    Filter.eventually_of_mem ((open_strip d r).mem_nhds hz) (fun _ h => heq h)
  exact congrArg (fun P : Point d →L[ℂ] ℂ => P v) (he.fderiv_eq (𝕜 := ℂ))

theorem pull_mem (he : ‖e‖ ≤ 1) (hr : r ≤ 1) (hb : Bnd r f (1/8))
    (hz : z ∈ strip d r) : z + f z • e ∈ strip d 2 := by
  have hz' : z ∈ strip d (2 - 1/8) := mem_larger hz (by linarith)
  apply strip_shift hz'
  rw [norm_smul]
  exact (mul_le_mul (hb z hz) he (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)

theorem reg_pull (he : ‖e‖ ≤ 1) (hr : r ≤ 1) (hu : Regular r f)
    (hb : Bnd r f (1/8)) (hF : Regular 2 g) : Regular r (pull e f g) := by
  refine ⟨?_, hF.hol.comp (differentiableOn_id.add (hu.hol.smul_const e))
    (fun _ hz => pull_mem he hr hb hz)⟩
  intro x m
  unfold pull
  rw [hu.periodic x m, add_right_comm]
  exact hF.periodic _ m

theorem rf_pull (he : ‖e‖ ≤ 1) (hre : RealPoint e) (hr : r ≤ 1)
    (hu : RF r f) (hb : Bnd r f (1/8)) (hF : RF 2 g) : RF r (pull e f g) := by
  refine ⟨reg_pull he hr hu.reg hb hF.reg, ?_⟩
  intro x hx
  apply hF.real
  refine hx.add ?_
  intro i
  rw [Pi.smul_apply, smul_eq_mul, star_mul, hu.real x hx, hre i, mul_comm]

theorem dir_pull {u F : Fn d} (e : Point d) (hu : DifferentiableAt ℂ u z)
    (hF : DifferentiableAt ℂ F (z + u z • e)) :
    dir e (pull e u F) z = frame e u z * pull e u (dir e F) z := by
  have hd := ((hasFDerivAt_id (𝕜 := ℂ) z).add (hu.hasFDerivAt.smul_const e))
  have hcomp := hF.hasFDerivAt.comp z hd
  change fderiv ℂ (F ∘ (id + fun x => u x • e)) z e = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, pull, frame, Pi.add_apply, Pi.one_apply, dir]
  ring

end KAMRotor

