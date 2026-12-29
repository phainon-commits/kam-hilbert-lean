import Isotropic39
import Products39

/-! The actual sequence of signed Fourier factors admits a C¹ symplectic
limit provided its costs satisfy the stated recursion. No assertion that
normal39 generates that recursion is built into this theorem. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem Data39.quadratic_limit {d : ℕ} (P : Data39 d) {A L : ℝ}
    (ha : 0 ≤ A) (hl : 2 ≤ L) (h0 : A * L * P.cost 0 ≤ 1)
    (hs : ∀ n, P.cost (n+1) ≤ A * L^n * P.cost n ^ 2) :
    ∃ h : Summable P.cost, ∀ b : Frequency d, let T := P.seq h b
      ContDiff ℝ 1 T.limit ∧ ContDiff ℝ 1 T.inverse ∧
      Function.LeftInverse T.inverse T.limit ∧ Function.RightInverse T.inverse T.limit ∧
      (∀ x, total37 (T.limit x) = total37 x) ∧
      (∀ x u v, pairing21 ((-Complex.I) • fderiv ℝ T.limit x u) (fderiv ℝ T.limit x v) =
        pairing21 ((-Complex.I) • u) v) ∧
      ∀ R, TendstoUniformlyOn T.front T.limit atTop {y | total37 y ≤ R} ∧
        TendstoUniformlyOn T.tangent (fderiv ℝ T.limit) atTop {y | total37 y ≤ R} :=
  ⟨P.summable_of_quadratic ha hl h0 hs,fun _ => Sequence39.infinite_product _⟩

end KAMDrift.MatrixNF
