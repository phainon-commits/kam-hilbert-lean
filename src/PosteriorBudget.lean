import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical bootstrap for the a posteriori single-exponential iteration.
The analytic inputs are one-step norm estimates. The cumulative exponential
and simultaneous offset and defect bounds are conclusions. -/
noncomputable section
open scoped BigOperators

namespace KAMPosterior

structure Budget where
  p : ℝ
  L₀ : ℝ
  B₀ : ℝ
  g₀ : ℝ
  p_nonneg : 0 ≤ p
  L₀_pos : 0 < L₀
  B₀_nonneg : 0 ≤ B₀
  g₀_pos : 0 < g₀

namespace Budget

def z (C : Budget) : ℝ := C.g₀/10
def a (C : Budget) : ℝ := C.g₀-C.z
def B (C : Budget) : ℝ := C.B₀+C.z
def M (C : Budget) : ℝ := 1+C.B/C.a
def H (C : Budget) : ℝ := 2*C.M*C.L₀*C.p
def rate (C : Budget) : ℝ := C.M^2*C.L₀*C.p/(2*(1-C.H))
def L (C : Budget) (n : ℕ) : ℝ := C.L₀*2^n

section
variable (C : Budget)

theorem z_nonneg : 0 ≤ C.z := div_nonneg C.g₀_pos.le (by norm_num)

theorem a_pos : 0 < C.a := by
  unfold a z
  linarith only [C.g₀_pos]

theorem B_nonneg : 0 ≤ C.B := add_nonneg C.B₀_nonneg C.z_nonneg

theorem M_nonneg : 0 ≤ C.M := add_nonneg zero_le_one (div_nonneg C.B_nonneg C.a_pos.le)

theorem H_nonneg : 0 ≤ C.H :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) C.M_nonneg) C.L₀_pos.le) C.p_nonneg

theorem L_nonneg (n : ℕ) : 0 ≤ C.L n := mul_nonneg C.L₀_pos.le (pow_nonneg (by norm_num) n)

theorem L_zero : C.L 0 = C.L₀ := by simp [L]

theorem L_succ (n : ℕ) : C.L (n+1) = 2*C.L n := by
  unfold L
  rw [pow_succ]
  ring

end

/-- The remaining inequalities on the finite input in (11). -/
structure Certified (C : Budget) : Prop where
  H_lt : C.H < 1
  offset : C.B₀*C.H/(1-C.H) ≤ C.z
  rate_le : C.rate ≤ 1/4

variable {C : Budget}

theorem rate_nonneg (hC : C.Certified) : 0 ≤ C.rate :=
  div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) C.L₀_pos.le) C.p_nonneg)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hC.H_lt.le))

theorem rate_lt_one (hC : C.Certified) : C.rate < 1 := hC.rate_le.trans_lt (by norm_num)

/-- The rounded rational bounds in the displayed certificate imply (11). -/
theorem certify_table (C : Budget) (hL : C.L₀ ≤ 70) (hp : C.p ≤ 1475/10000000000)
    (hB : C.B₀ ≤ 4076/1000) (hg : 4188/10000 ≤ C.g₀) : C.Certified := by
  have hM : C.M ≤ 12 := by
    unfold M
    have h : C.B/C.a ≤ 11 := (div_le_iff₀ C.a_pos).2 (by
      unfold a B z
      linarith only [hB,hg])
    linarith only [h]
  have hMp : C.M*C.L₀*C.p ≤ 12*70*(1475/10000000000:ℝ) :=
    mul_le_mul (mul_le_mul hM hL C.L₀_pos.le (by norm_num)) hp C.p_nonneg (by norm_num)
  have hH : C.H ≤ 1/4000 := by
    unfold H
    linarith only [hMp]
  have hH₁ : C.H < 1 := hH.trans_lt (by norm_num)
  have hd : 0 < 1-C.H := sub_pos.mpr hH₁
  have hdHalf : (1/2:ℝ) ≤ 1-C.H := by linarith only [hH]
  have hz : (4188/100000:ℝ) ≤ C.z := by unfold z; linarith only [hg]
  refine ⟨hH₁, (div_le_iff₀ hd).2 ?_, ?_⟩
  · calc
      C.B₀*C.H ≤ (4076/1000:ℝ)*(1/4000) :=
        mul_le_mul hB hH C.H_nonneg (by norm_num)
      _ ≤ (4188/100000:ℝ)*(1/2) := by norm_num
      _ ≤ C.z*(1-C.H) := mul_le_mul hz hdHalf (by norm_num) C.z_nonneg
  · unfold rate
    apply (div_le_iff₀ (mul_pos (by norm_num) hd)).2
    calc
      C.M^2*C.L₀*C.p ≤ (12:ℝ)^2*70*(1475/10000000000) :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ C.M_nonneg hM 2) hL C.L₀_pos.le
          (sq_nonneg _)) hp C.p_nonneg (by norm_num)
      _ ≤ (1/4:ℝ)*(2*(1/2)) := by norm_num
      _ ≤ (1/4:ℝ)*(2*(1-C.H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdHalf (by norm_num)) (by norm_num)

end Budget

def «prefix» (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

/-- Norm interface for actual analytic steps. The mean error bounds the
deviation of the axis average from one. The inverse estimate is required
only when that deviation is smaller than one. -/
structure Steps (C : Budget) {A : Type*} [NormedAddCommGroup A] (ζ : ℕ → A) where
  defect : ℕ → ℝ
  offset : ℕ → ℝ
  meanError : ℕ → ℝ
  corrected : ℕ → ℝ
  generator : ℕ → ℝ
  defect_nonneg : ∀ n, 0 ≤ defect n
  corrected_nonneg : ∀ n, 0 ≤ corrected n
  generator_nonneg : ∀ n, 0 ≤ generator n
  initial_defect : defect 0 ≤ C.p
  initial_offset : offset 0 = 0
  mean_bound : ∀ n, meanError n ≤ 1-C.g₀+offset n
  scalar_bound : ∀ n, meanError n < 1 → ‖ζ n‖ ≤ defect n/(1-meanError n)
  corrected_bound : ∀ n, corrected n ≤ defect n+(C.B₀+offset n)*‖ζ n‖
  generator_bound : ∀ n, generator n ≤ C.L n*corrected n
  defect_step : ∀ n, defect (n+1) ≤ (1/2)*Real.exp (generator n)*generator n*corrected n
  offset_step : ∀ n, offset (n+1) ≤ offset n+(Real.exp (generator n)-1)*(C.B₀+offset n)

namespace Steps
variable {C : Budget} {A : Type*} [NormedAddCommGroup A] {ζ : ℕ → A} (S : Steps C ζ)

theorem local_bounds (n : ℕ) (hq : S.offset n ≤ C.z) :
    C.a ≤ 1-S.meanError n ∧
      ‖ζ n‖ ≤ S.defect n/C.a ∧
      S.corrected n ≤ C.M*S.defect n ∧
      S.generator n ≤ C.M*(C.L n*S.defect n) := by
  have hd : C.a ≤ 1-S.meanError n := by
    unfold Budget.a
    linarith only [S.mean_bound n,hq]
  have hg : S.meanError n < 1 := by linarith only [hd,C.a_pos]
  have hζ := (S.scalar_bound n hg).trans (div_le_div_of_nonneg_left (S.defect_nonneg n) C.a_pos hd)
  have hq' : C.B₀+S.offset n ≤ C.B := add_le_add le_rfl hq
  have hX : S.corrected n ≤ C.M*S.defect n := by
    calc
      _ ≤ S.defect n+(C.B₀+S.offset n)*‖ζ n‖ := S.corrected_bound n
      _ ≤ S.defect n+C.B*(S.defect n/C.a) := add_le_add le_rfl
        (mul_le_mul hq' hζ (norm_nonneg _) C.B_nonneg)
      _ = _ := by unfold Budget.M; ring
  refine ⟨hd,hζ,hX,?_⟩
  calc
    _ ≤ C.L n*S.corrected n := S.generator_bound n
    _ ≤ C.L n*(C.M*S.defect n) := mul_le_mul_of_nonneg_left hX (C.L_nonneg n)
    _ = _ := by ring

/-- Accumulate the offset estimates already obtained at the individual steps. -/
theorem offset_exp (n : ℕ) : C.B₀+S.offset n ≤ C.B₀*Real.exp («prefix» S.generator n) := by
  induction n with
  | zero => simp [«prefix»,S.initial_offset]
  | succ n ih =>
    calc
      _ ≤ C.B₀+(S.offset n+(Real.exp (S.generator n)-1)*(C.B₀+S.offset n)) :=
        add_le_add le_rfl (S.offset_step n)
      _ = Real.exp (S.generator n)*(C.B₀+S.offset n) := by ring
      _ ≤ Real.exp (S.generator n)*(C.B₀*Real.exp («prefix» S.generator n)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by simp only [«prefix»,Finset.sum_range_succ,Real.exp_add]; ring

theorem prefix_cap (n : ℕ)
    (hq : ∀ i < n, S.offset i ≤ C.z)
    (hp : ∀ i < n, C.L i*S.defect i ≤ (1/2:ℝ)^i*(C.L₀*C.p)) :
    «prefix» S.generator n ≤ C.H := by
  unfold «prefix»
  calc
    _ ≤ ∑ i ∈ Finset.range n, (C.M*(C.L₀*C.p))*(1/2:ℝ)^i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      calc
        _ ≤ C.M*(C.L i*S.defect i) := (S.local_bounds i (hq i hi')).2.2.2
        _ ≤ C.M*((1/2:ℝ)^i*(C.L₀*C.p)) :=
          mul_le_mul_of_nonneg_left (hp i hi') C.M_nonneg
        _ = _ := by ring
    _ = (C.M*(C.L₀*C.p))*(∑ i ∈ Finset.range n, (1/2:ℝ)^i) := by rw [Finset.mul_sum]
    _ ≤ (C.M*(C.L₀*C.p))*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n)
      (mul_nonneg C.M_nonneg (mul_nonneg C.L₀_pos.le C.p_nonneg))
    _ = _ := by unfold Budget.H; ring

theorem offset_of_prefix (hC : C.Certified) (n : ℕ) (hp : «prefix» S.generator n ≤ C.H) :
    S.offset n ≤ C.z := by
  have he := (Real.exp_le_exp.mpr hp).trans
    (Real.exp_bound_div_one_sub_of_interval C.H_nonneg hC.H_lt)
  calc
    S.offset n ≤ C.B₀*Real.exp («prefix» S.generator n)-C.B₀ := by linarith only [S.offset_exp n]
    _ ≤ C.B₀*(1/(1-C.H))-C.B₀ :=
      sub_le_sub (mul_le_mul_of_nonneg_left he C.B₀_nonneg) le_rfl
    _ = C.B₀*C.H/(1-C.H) := by
      field_simp [(sub_pos.mpr hC.H_lt).ne']
      all_goals ring
    _ ≤ C.z := hC.offset

theorem contract (hC : C.Certified) (n : ℕ) (hq : S.offset n ≤ C.z)
    (hp : C.L n*S.defect n ≤ (1/2:ℝ)^n*(C.L₀*C.p))
    (hprefix : «prefix» S.generator (n+1) ≤ C.H) :
    S.defect (n+1) ≤ C.rate*(1/2:ℝ)^n*S.defect n := by
  obtain ⟨_,_,hX,hG⟩ := S.local_bounds n hq
  have hG' := hG.trans (mul_le_mul_of_nonneg_left hp C.M_nonneg)
  have hGC : S.generator n ≤ C.H := by
    apply le_trans _ hprefix
    unfold «prefix»
    exact Finset.single_le_sum (fun i _ => S.generator_nonneg i)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have he := (Real.exp_le_exp.mpr hGC).trans
    (Real.exp_bound_div_one_sub_of_interval C.H_nonneg hC.H_lt)
  have hGX : S.generator n*S.corrected n ≤
      (C.M*((1/2:ℝ)^n*(C.L₀*C.p)))*(C.M*S.defect n) :=
    mul_le_mul hG' hX (S.corrected_nonneg n) (mul_nonneg C.M_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg C.L₀_pos.le C.p_nonneg)))
  have hcoef : 0 ≤ (1/2:ℝ)*(1/(1-C.H)) := mul_nonneg (by norm_num)
    (div_nonneg zero_le_one (sub_nonneg.mpr hC.H_lt.le))
  calc
    _ ≤ (1/2)*Real.exp (S.generator n)*S.generator n*S.corrected n := S.defect_step n
    _ = ((1/2)*Real.exp (S.generator n))*(S.generator n*S.corrected n) := by ring
    _ ≤ ((1/2)*(1/(1-C.H)))*((C.M*((1/2:ℝ)^n*(C.L₀*C.p)))*(C.M*S.defect n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hGX
        (mul_nonneg (S.generator_nonneg n) (S.corrected_nonneg n)) hcoef
    _ = _ := by
      unfold Budget.rate
      field_simp [(sub_pos.mpr hC.H_lt).ne']
      all_goals ring

private theorem half_pow_le_one (n : ℕ) : (1/2:ℝ)^n ≤ 1 := by
  simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1) n)

theorem contract_quarter (hC : C.Certified) {n : ℕ}
    (hp : S.defect (n+1) ≤ C.rate*(1/2:ℝ)^n*S.defect n) :
    S.defect (n+1) ≤ S.defect n/4 := by
  have hh : C.rate*(1/2:ℝ)^n ≤ C.rate := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (half_pow_le_one n) (Budget.rate_nonneg hC)
  exact hp.trans ((mul_le_mul_of_nonneg_right (hh.trans hC.rate_le)
    (S.defect_nonneg n)).trans_eq (by ring))

/-- Both estimates at the next index use only data already bounded at the
current index. The current generator is counted before updating the offset. -/
theorem simultaneous (hC : C.Certified) :
    ∀ n, S.offset n ≤ C.z ∧ C.L n*S.defect n ≤ (1/2:ℝ)^n*(C.L₀*C.p) ∧
      S.defect n ≤ C.p*C.rate^n := by
  have hall : ∀ n i : ℕ, i ≤ n → S.offset i ≤ C.z ∧
      C.L i*S.defect i ≤ (1/2:ℝ)^i*(C.L₀*C.p) ∧ S.defect i ≤ C.p*C.rate^i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have heq : i = 0 := by omega
      subst i
      refine ⟨?_, ?_, ?_⟩
      · rw [S.initial_offset]
        exact C.z_nonneg
      · simpa only [Budget.L_zero,pow_zero,one_mul] using
          mul_le_mul_of_nonneg_left S.initial_defect C.L₀_pos.le
      · simpa only [pow_zero,mul_one] using S.initial_defect
    | succ n ih =>
      intro i hi
      by_cases his : i = n+1
      · subst i
        have hn := ih n le_rfl
        have hprefix := S.prefix_cap (n+1) (fun j hj => (ih j (Nat.le_of_lt_succ hj)).1)
          (fun j hj => (ih j (Nat.le_of_lt_succ hj)).2.1)
        have hnext := S.contract hC n hn.1 hn.2.1 hprefix
        have hquarter := S.contract_quarter hC hnext
        refine ⟨S.offset_of_prefix hC (n+1) hprefix, ?_, ?_⟩
        · calc
            C.L (n+1)*S.defect (n+1) ≤ C.L (n+1)*(S.defect n/4) :=
              mul_le_mul_of_nonneg_left hquarter (C.L_nonneg (n+1))
            _ = (1/2)*(C.L n*S.defect n) := by rw [C.L_succ]; ring
            _ ≤ (1/2)*((1/2:ℝ)^n*(C.L₀*C.p)) := mul_le_mul_of_nonneg_left hn.2.1 (by norm_num)
            _ = _ := by rw [pow_succ]; ring
        · calc
            S.defect (n+1) ≤ C.rate*(1/2:ℝ)^n*S.defect n := hnext
            _ ≤ C.rate*S.defect n := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (half_pow_le_one n) (Budget.rate_nonneg hC))
                (S.defect_nonneg n)
            _ ≤ C.rate*(C.p*C.rate^n) := mul_le_mul_of_nonneg_left hn.2.2 (Budget.rate_nonneg hC)
            _ = _ := by rw [pow_succ]; ring
      · exact ih i (by omega)
  exact fun n => hall n n le_rfl

theorem counterterm_majorant (hC : C.Certified) (n : ℕ) :
    ‖ζ n‖ ≤ (C.p/C.a)*C.rate^n := by
  have hn := S.simultaneous hC n
  calc
    _ ≤ S.defect n/C.a := (S.local_bounds n hn.1).2.1
    _ ≤ (C.p*C.rate^n)/C.a := div_le_div_of_nonneg_right hn.2.2 C.a_pos.le
    _ = _ := by ring

theorem generator_majorant (hC : C.Certified) (n : ℕ) :
    S.generator n ≤ (C.M*(C.L₀*C.p))*(1/2:ℝ)^n := by
  have hn := S.simultaneous hC n
  calc
    _ ≤ C.M*(C.L n*S.defect n) := (S.local_bounds n hn.1).2.2.2
    _ ≤ C.M*((1/2:ℝ)^n*(C.L₀*C.p)) := mul_le_mul_of_nonneg_left hn.2.1 C.M_nonneg
    _ = _ := by ring

theorem denominator_lower (hC : C.Certified) (n : ℕ) :
    0 < C.a ∧ C.a ≤ 1-S.meanError n :=
  ⟨C.a_pos,(S.local_bounds n (S.simultaneous hC n).1).1⟩

theorem defect_decay_step (hC : C.Certified) (n : ℕ) :
    S.defect (n+1) ≤ C.rate*(1/2:ℝ)^n*S.defect n :=
  S.contract hC n (S.simultaneous hC n).1 (S.simultaneous hC n).2.1
    (S.prefix_cap (n+1) (fun j _ => (S.simultaneous hC j).1)
      (fun j _ => (S.simultaneous hC j).2.1))

end Steps
end KAMPosterior
