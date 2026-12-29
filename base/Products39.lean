import Diffeo39
import Cost39

/-! Conditional infinite products for actual Fourier data. The cost
hypothesis is expressed before solving any of the scalar equations. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

structure Data39 (d : ℕ) where
  Ω : Frequency d
  δ : ℕ → ℝ
  γ : ℕ → ℝ
  ρ : ℕ → ℝ
  σ : ℕ → ℝ
  S : ℕ → Signal32 d
  amplitude : ℕ → ℝ
  pos : ∀ n, 0 < γ n
  narrow : ∀ n, 0 < σ n
  lt : ∀ n, σ n < ρ n
  good : ∀ n, (S n).Good (ρ n)
  safe : ∀ n, Safe38 Ω (δ n) (γ n)

namespace Data39
variable {d : ℕ} (P : Data39 d)

def cost (n : ℕ) : ℝ :=
  |P.amplitude n| * (loss38 (P.γ n) (P.ρ n - P.σ n) 1 * (P.S n).cost (P.ρ n))

def left (b : Frequency d) (n : ℕ) :=
  P.amplitude n * alpha39 (P.S n) P.Ω (P.δ n) b

def right (b : Frequency d) (n : ℕ) :=
  P.amplitude n * beta39 (P.S n) P.Ω (P.δ n) b

theorem bounds (b : Frequency d) (n : ℕ) :
    |P.left b n| ≤ P.cost n ∧ |P.right b n| ≤ P.cost n := by
  obtain ⟨ha,hb⟩ := coeff39_bound (P.good n) (P.narrow n) (P.lt n) (P.safe n) (P.pos n) b
  rw [left,right,abs_mul,abs_mul,cost]
  exact ⟨mul_le_mul_of_nonneg_left ha (abs_nonneg _),mul_le_mul_of_nonneg_left hb (abs_nonneg _)⟩

theorem nn (n : ℕ) : 0 ≤ P.cost n := (abs_nonneg _).trans (P.bounds 0 n).1

/-- A sufficient test on the sequence with geometric losses. -/
theorem summable_of_quadratic {A L : ℝ} (ha : 0 ≤ A) (hl : 2 ≤ L)
    (h0 : A * L * P.cost 0 ≤ 1)
    (hs : ∀ n, P.cost (n+1) ≤ A * L^n * P.cost n ^ 2) : Summable P.cost := by
  have hp : 0 < L := by linarith
  have hh (n : ℕ) : A * L^(n+1) * P.cost n ≤ 1 := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hc := P.nn n
      calc
        _ ≤ A * L^(n+1+1) * (A * L^n * P.cost n ^ 2) := by gcongr; exact hs n
        _ = (A * L^(n+1) * P.cost n)^2 := by rw [pow_succ,pow_succ]; ring
        _ ≤ 1 := by nlinarith [show 0 ≤ A * L^(n+1) * P.cost n by positivity]
  have hr (n : ℕ) : P.cost n ≤ P.cost 0 * (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc := P.nn n
      have hb : 2*(A * L^n * P.cost n) ≤ 1 := by
        refine le_trans ?_ (hh n)
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right hl (show 0 ≤ A*L^n*P.cost n by positivity)).trans_eq
          (by ring)
      refine (hs n).trans ?_
      rw [pow_succ (1/2:ℝ) n]
      nlinarith only [mul_le_mul_of_nonneg_right hb hc,ih]
  exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (P.cost 0)).of_nonneg_of_le P.nn hr

def seq (h : Summable P.cost) (b : Frequency d) : Sequence39 where
  r := P.left b
  s := P.right b
  c := P.cost
  hr n := (P.bounds b n).1
  hs n := (P.bounds b n).2
  summable := h

theorem tail_state (h : Summable P.cost) (b : Frequency d) {R : ℝ} {x : Pair25}
    (hx : total37 x ≤ R) (n : ℕ) :
    dist ((P.seq h b).limit x) ((P.seq h b).front n x) ≤
      20 * (Real.sqrt R)^3 * ∑' i, P.cost (n+i) :=
  (P.seq h b).state_error hx n

end Data39
end KAMDrift.MatrixNF
