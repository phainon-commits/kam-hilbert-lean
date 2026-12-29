import AxisUniform40
import ChainDefs40
import Pull40

/-! Physical pullbacks of the actual fixed-gap chain, in the order
dictated by the Hamiltonian recursion. The majorant comes from the
generator estimates and is independent of the lifted angle. -/
noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

def physical (μ : ℝ) (b : Frequency d) : ℕ → Pair25 → Pair25
  | 0 => id
  | n+1 => physical μ b n ∘ tripleFlow40 (scale40 μ (c.G n).p b)
      (scale40 μ (c.G n).q b) (scale40 μ (c.G n).t b)

theorem physical_total (μ : ℝ) (b : Frequency d) (n : ℕ) (x : Pair25) :
    total37 (c.physical μ b n x) = total37 x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [physical,Function.comp_apply,ih,tripleFlow40_total]

theorem physical_shell {μ : ℝ} {b : Frequency d} {x : Pair25} (hx : Shell40 μ (b,x))
    (n : ℕ) : Shell40 μ (b,c.physical μ b n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (hx.move (c.G n))

theorem physical_common {μ : ℝ} {b : Frequency d} {x u : Pair25}
    {L : Lin25 d} (hL : Common39 L) (hu : Rep37 L b x u) (n : ℕ) :
    ∃ v, Rep37 L b (c.physical μ b n x) v ∧
      pairing21 ((-Complex.I) • v) (c.physical μ b n x) = pairing21 ((-Complex.I) • u) x := by
  induction n generalizing x u with
  | zero => exact ⟨u,hu,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := hL.triple hu (scale40 μ (c.G n).p b)
      (scale40 μ (c.G n).q b) (scale40 μ (c.G n).t b)
    obtain ⟨v,hv,hv'⟩ := ih hy
    exact ⟨v,hv,hv'.trans he⟩

private theorem along40 {Y : Type} [MetricSpace Y] {f : ℕ → Pair25 → Y}
    {g : Pair25 → Y} {S : Set Pair25} (hf : TendstoUniformlyOn f g atTop S) :
    TendstoUniformlyOn (fun n => f (3*n)) g atTop S :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
    subseq40.eventually (Metric.tendstoUniformlyOn_iff.mp hf ε he)

theorem physical_limit (hh : 0 < h) (μ : ℝ) (b : Frequency d) :
    ∃ F U : Pair25 → Pair25, ContDiff ℝ 1 F ∧ ContDiff ℝ 1 U ∧
      Function.LeftInverse F U ∧ Function.RightInverse F U ∧
      (∀ x, total37 (F x) = total37 x) ∧
      (∀ x u v, pairing21 ((-Complex.I) • fderiv ℝ F x u) (fderiv ℝ F x v) =
        pairing21 ((-Complex.I) • u) v) ∧
      ∀ R, TendstoUniformlyOn (c.physical μ b) F atTop {y | total37 y ≤ R} ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (c.physical μ b n)) (fderiv ℝ F)
          atTop {y | total37 y ≤ R} := by
  let r (n : ℕ) := scale40 μ (c.G n).p b
  let s (n : ℕ) := scale40 μ (c.G n).q b
  let t (n : ℕ) := scale40 μ (c.G n).t b
  let B (n : ℕ) := |(4*μ)⁻¹| * (toll40 γ γ₀ (h/2)*e/(128:ℝ)^n)
  have hB : Summable B := (majorant40_sum (toll40 γ γ₀ (h/2)*e)).mul_left _
  have ha (n : ℕ) {f : Frequency d → ℝ}
      (hf : Wiener40 (width40 h (n+1)) f (toll40 γ γ₀ (h/2)*e/(128:ℝ)^n)) :
      |scale40 μ f b| ≤ B n := by
    rw [scale40,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bound (hh.trans (width40_lt hh _)) b) (abs_nonneg _)
  have hr : ∀ n, |r n| ≤ B n := fun n => ha n (c.g n).p
  have hs : ∀ n, |s n| ≤ B n := fun n => ha n (c.g n).q
  have ht : ∀ n, |t n| ≤ B n := fun n => ha n (c.g n).t
  let T := tripleSequence40 r s t B hr hs ht hB
  have hp : c.physical μ b = fun n => T.back (3*n) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [physical,ih]
      exact funext fun x => (tripleSequence40_back r s t B hr hs ht hB n x).symm
  refine ⟨T.inverse,T.limit,T.inverse_c1,T.limit_c1,T.inverse_limit,T.limit_inverse,
    T.inverse_mass,T.inverse_symp,fun R => ?_⟩
  rw [hp]
  exact ⟨along40 (T.back_uniform R),along40 (T.back_derivative_uniform R)⟩

end KAMDrift.MatrixNF.Chain40
