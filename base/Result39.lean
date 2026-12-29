import Budget39
import Cancel39
import Derivative39

/-! Uniform normal form on the parameter set from version 38. No new
discard is required for the signed first step. The tori in Block38
are the tori of the input flow, prior to the signed perturbation. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem Regular28.common39 {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {Ω : Frequency d}
    (ht : Regular28 T a Ω) (P : Point d → HS) (l : ℝ) :
    Common39 (T.generator Ω a P 0 l) := by
  refine ⟨ht.1.some.linear _ _,?_⟩
  intro b v k
  have he (y : Space25) : source25 a P (blocks25 0 l) b 0 y =
      source25 a P (blocks25 0 l) b 1 y := by
    funext n
    simp [source25,blocks25]
  simp only [Train26.generator,Train26.change,he]

variable {d : ℕ} {S : Signal32 d} {Ω : Frequency d} {ρ σ γ δ : ℝ}

def Small39 (S : Signal32 d) (Ω : Frequency d) (δ C ε : ℝ) (b : Frequency d)
    (x : Pair25) : Prop :=
  |defect39 S Ω δ ε b x| ≤ C * ε^2 ∧
  ‖fderiv ℝ (fun p : Frequency d × Pair25 => defect39 S Ω δ ε p.1 p.2) (b,x)‖ ≤ C * ε^2

theorem uniform39_shell (hS : S.Good ρ) (hr : 0 < ρ) (hg : 0 < γ) (D R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Frequency d) (δ : ℝ), Safe38 Ω δ γ → |δ| ≤ D →
      ∀ (ε : ℝ) (b : Frequency d) (x : Pair25), |ε| ≤ 1 → ‖x‖ ≤ R →
        gap38 x = δ → beat38 x = 0 → Small39 S Ω δ C ε b x := by
  obtain ⟨C,hC,hb⟩ := uniform39 hS hr hg D R
  refine ⟨C,hC,fun ω δ h hd ε b x he hx hz hw => ?_⟩
  obtain ⟨hv,hu⟩ := cancelled39 hS hr h hg ε b hz hw
  rw [Small39,hv,hu]
  exact hb ω δ h hd ε b x he hx

theorem near39 (hS : S.Good ρ) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (ε : ℝ) (b : Frequency d) (x : Pair25) :
    let y := step39 (ε * alpha39 S Ω δ b) (ε * beta39 S Ω δ b)
    let B := |ε| * (loss38 γ (ρ-σ) 1 * S.cost ρ)
    ‖y x - x‖ ≤ 20 * B * ‖x‖^3 ∧
    ‖fderiv ℝ y x - ContinuousLinearMap.id ℝ Pair25‖ ≤
      12 * B * ‖x‖^2 + 48 * B * ‖x‖^2 * (1 + 12 * B * ‖x‖^2) := by
  obtain ⟨ha,hb⟩ := coeff39_bound hS hs ht h hg b
  have hn := (abs_nonneg _).trans ha
  constructor
  · refine (step39_near _ _ _).trans ?_
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg ε),
      mul_le_mul_of_nonneg_left hb (abs_nonneg ε)]
  refine (step39_derivative_bound _ _ _).trans ?_
  rw [abs_mul,abs_mul]
  gcongr

namespace TwoAngles

theorem split_example39 {η : ℝ} (hp : 0 < η) (he : η < 99/100) :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ J K L a, Region21 S (1/100) J K ∧ L ⊆ K ∧ Region21 S (1/100+η) J L ∧
      0 < a ∧ (∀ Ω ∈ S, ∃ u, (Ω,u) ∈ L) ∧
      (∀ p ∈ L, Block38 p.1 p.2 a) ∧
      ∀ (P : Signal32 2) (r : ℝ), P.Good r → 0 < r →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ L, ∀ (l ε : ℝ), |l| ≤ 1/64 → |ε| ≤ 1 →
          ∀ (b : Frequency 2) (x : Pair25), Profile38 x (same21 p.2,0,l) →
            Small39 P p.1 (gap21 (same21 p.2)) C ε b x := by
  obtain ⟨S,hS,J,K,L,a,hK,hsub,hR,ha,hn,hB⟩ := gram_example38 hp he
  refine ⟨S,hS,J,K,L,a,hK,hsub,hR,ha,hn,hB,fun P r hP hr => ?_⟩
  obtain ⟨C,hC,h⟩ := uniform39_shell hP hr ha 4 2
  refine ⟨C,hC,fun p hu l ε hl he b x hx => ?_⟩
  have hs := (hB p hu).1
  have hi := (hR.line hu).2
  have hz : (same21 p.2,(0:ℝ),l) ∈ plate24 :=
    ⟨⟨fun _ => hi.1,fun _ => hi.2⟩,by norm_num,hl⟩
  have hd : |gap21 (same21 p.2)| ≤ 4 := by
    have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hb : Real.sqrt 2 ≤ 2 := by nlinarith
    rw [gap21_eq]
    simp only [same21]
    rw [show (1+Real.sqrt 2)*p.2-p.2 = Real.sqrt 2 * p.2 by ring,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (show 0 < p.2 from lt_of_lt_of_le zero_lt_one hi.1)]
    exact (mul_le_mul hb hi.2 (zero_le_one.trans hi.1) (by norm_num)).trans_eq (by norm_num)
  have hm : ‖x‖^2 ≤ 9/4 :=
    (norm37_sq x).trans (hx.mass.le.trans (shellMass37_bounds hz).2)
  exact h p.1 _ hs hd ε b x he (by nlinarith) (hx.gap_zero rfl) hx.beat

end TwoAngles
end KAMDrift.MatrixNF
