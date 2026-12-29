import Jet38
import Common38
import Torus38

/-! A homological identity on all states of a closed flow. The
right-hand side starts with the signed quartic from the two banks. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {Φ : Time25 d} {δ γ ρ σ : ℝ} {S : Signal32 d}

theorem Closes38.total (H : Closes38 ω Φ) (t : ℝ) (p : State25 d) :
    total37 (Φ t p).2 = total37 p.2 := by
  have e := merge21_mass (Φ t p).2
  rw [H.mass,merge21_mass] at e
  unfold total37
  linarith only [e]

def source38 (S : Signal32 d) (p : Ang25 d) (x : Pair25) :=
  S.val p * contrastEnergy38 x

def generator38 (S : Signal32 d) (ω : Frequency d) (δ : ℝ) (n : ℕ)
    (p : Ang25 d) (x : Pair25) :=
  total37 x * S.pair38 ω δ (gap38 x) n p (beat38 x)

def residual38 (S : Signal32 d) (ω : Frequency d) (δ : ℝ) (n : ℕ)
    (p : Ang25 d) (x : Pair25) :=
  total37 x * S.error38 ω δ (gap38 x) n p (beat38 x)

theorem Closes38.solve (H : Closes38 ω Φ)
    (hS : S.Good ρ) (hr : 0 < ρ) (h : Safe38 ω δ γ) (hg : 0 < γ)
    (n : ℕ) (p : State25 d) (t : ℝ) :
    HasDerivAt (fun s => generator38 S ω δ n (Φ s p).1 (Φ s p).2)
      (source38 S (Φ t p).1 (Φ t p).2 - residual38 S ω δ n (Φ t p).1 (Φ t p).2) t := by
  rcases p with ⟨a,x⟩
  obtain ⟨b,rfl⟩ := baseCircle19_surj d a
  have hb (s : ℝ) : (Φ s (baseCircle19 b,x)).1 = base25 (b+s • ω) :=
    (H.base _ _).trans (rotate_base20 _ _ _)
  have he := (Signal32.pair38_deriv (W:=fun s => beat38 (Φ s (baseCircle19 b,x)).2)
    hS h hg hr b t (H.deriv _ _) n).const_mul (total37 x)
  simp only [generator38,source38,contrastEnergy38,residual38,hb,H.total,H.gap]
  convert! he using 1
  ring

theorem Signal32.tail38_bound {j : ℝ} (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 ω δ γ) (hg : 0 < γ) (hj : j^2 = 1) (n : ℕ) (g : ℝ)
    (p : Ang25 d) (w : ℂ) :
    |S.tail38 ω δ j g n p w| ≤
      |g-δ|^n * ((loss38 γ (ρ-σ) n * S.cost ρ) * (|w.re|+|w.im|)) := by
  have ha : |j| = 1 := by rcases sq_eq_one_iff.mp hj with rfl|rfl <;> norm_num
  have hd := hS.div38 h hg hj ht n
  rw [tail38,abs_mul,abs_pow,abs_mul,abs_neg,ha,one_mul]
  exact mul_le_mul_of_nonneg_left ((probe38_bound hd.1 hs ha p w).trans
    (mul_le_mul_of_nonneg_right hd.2 (by positivity))) (by positivity)

theorem residual38_bound (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 ω δ γ) (hg : 0 < γ) (n : ℕ) (p : Ang25 d) (x : Pair25) :
    |residual38 S ω δ n p x| ≤ (|gap38 x-δ|^n * loss38 γ (ρ-σ) n) *
      (total37 x * S.cost ρ * (|(beat38 x).re|+|(beat38 x).im|)) := by
  rw [residual38,Signal32.error38,abs_mul,abs_of_nonneg (total37_nn x),
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hb := add_le_add (Signal32.tail38_bound (j:=1) hS hs ht h hg (by norm_num)
    n (gap38 x) p (beat38 x)) (Signal32.tail38_bound (j:=-1) hS hs ht h hg
    (by norm_num) n (gap38 x) p (beat38 x))
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((abs_add_le _ _).trans hb)
    (by norm_num : (0:ℝ) ≤ 2)) (total37_nn x)).trans_eq (by ring)

end KAMDrift.MatrixNF
