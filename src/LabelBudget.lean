import WindingFamily

/-! Uniform smallness and the cutoff for the physical label measure estimate. -/

noncomputable section
namespace KAMDrift.MatrixNF

def labelCost (h γ : ℝ) : ℝ := toll40 γ (1/6) (h/2)

def labelError (ε B : ℝ) : ℝ := 64 * |ε| * (1+B)

def labelShift (h γ ε B : ℝ) : ℝ := 512 * (labelCost h γ * labelError ε B)^2

def LabelSmall (h γ ε B : ℝ) : Prop := 1048576 * labelCost h γ ^ 2 * labelError ε B ≤ 1

theorem label_bounds {h γ ε B x : ℝ} (hh : 0 < h) (hg : 0 < γ) (hB : 0 ≤ B)
    (hx : x ∈ Set.Icc (1/2 : ℝ) 1) (he : LabelSmall h γ ε B) :
    8192*64*(1+|x|)*toll40 γ (1/6) (h/2)^2*windingScale x ε B ≤ 1 ∧
    windingScale x ε B ≤ 2*x ∧
    toll40 γ (1/6) (h/2)*windingScale x ε B ≤ 1/4096 ∧
    4*|ε| * B ≤ 1 ∧
    256*(1+|x|)*(toll40 γ (1/6) (h/2)*windingScale x ε B)^2 ≤ labelShift h γ ε B := by
  let t := labelCost h γ
  let E := labelError ε B
  let W := windingScale x ε B
  have hbudget : 1048576 * t^2 * E ≤ 1 := he
  have ht : 1 ≤ t := toll40_one hg (by norm_num) (by positivity)
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hE : 0 ≤ E := by unfold E labelError; positivity
  have hW : 0 ≤ W := by unfold W windingScale; positivity
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨hμ, hμ₁, _⟩ := windingCenter_bounds hx
  have hWE : W ≤ E := by
    unfold W E windingScale labelError
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * windingCenter x)]
    calc
      _ ≤ 16 * (4 * 1 * |ε| * (1+B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ₁ (by norm_num))
            (abs_nonneg ε)) (by linarith) hB (by positivity)) (by norm_num)
      _ = _ := by ring
  have hEt : E ≤ t*E := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hE
  have htt : t ≤ t^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right ht ht₀
  have htEt : t*E ≤ t^2*E := mul_le_mul_of_nonneg_right htt hE
  have hsmall : t^2*E ≤ 1/1048576 := (le_div_iff₀ (by norm_num)).mpr (by
    calc
      (t^2*E)*1048576 = 1048576*t^2*E := by ring
      _ ≤ 1 := hbudget)
  have hEsmall : E ≤ 1/1048576 := hEt.trans (htEt.trans hsmall)
  have htW : t*W ≤ t*E := mul_le_mul_of_nonneg_left hWE ht₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 8192*64*(1+|x|)*t^2*W ≤ 1
    have hx₁ : 8192*64*(1+|x|) ≤ (1048576 : ℝ) := by
      rw [abs_of_pos hx₀]
      linarith only [hx.2]
    calc
      _ ≤ 1048576 * t^2 * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx₁ (sq_nonneg t)) hW
      _ ≤ 1048576 * t^2 * E := mul_le_mul_of_nonneg_left hWE (by positivity)
      _ ≤ 1 := hbudget
  · have hb := hWE.trans hEsmall
    change W ≤ 2*x
    linarith only [hb, hx.1]
  · have hb := htW.trans (htEt.trans hsmall)
    change t*W ≤ 1/4096
    linarith only [hb]
  · calc
      4*|ε| * B ≤ 64*|ε| * B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg ε)) hB
      _ ≤ E := mul_le_mul_of_nonneg_left (by linarith : B ≤ 1+B) (by positivity)
      _ ≤ 1 := hEsmall.trans (by norm_num)
  · change 256*(1+|x|)*(t*W)^2 ≤ 512*(t*E)^2
    have hx₁ : 256*(1+|x|) ≤ (512 : ℝ) := by
      rw [abs_of_pos hx₀]
      linarith only [hx.2]
    calc
      _ ≤ 512*(t*W)^2 := mul_le_mul_of_nonneg_right hx₁ (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg ht₀ hW) htW 2) (by norm_num)

private theorem labelCost_div_le {h γ : ℝ} (hh : 0 < h) (hg : 0 < γ) (hg₁ : γ ≤ 1) :
    labelCost h (γ/4096) ≤ labelCost h (1/4096) / γ := by
  let a : ℝ := 1 + 720/(h/2)^6/(3*(1/6))
  let b : ℝ := 8192 * (Real.exp (h/2) * (Nat.factorial 6 : ℝ) / (h/2)^6) / 3
  have hs (u : ℝ) (hu : 0 < u) : labelCost h (u/4096) = a + b/u := by
    simp only [labelCost, toll40, loss38, Nat.mul_one, pow_one, a, b]
    field_simp [hu.ne', hh.ne', (show h/2 ≠ 0 by positivity)] <;> ring
  have ha : 0 ≤ a := by unfold a; positivity
  have haγ : a ≤ a/γ := (le_div_iff₀ hg).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hg₁ ha)
  rw [hs γ hg, hs 1 zero_lt_one, div_one, add_div]
  exact add_le_add haγ le_rfl

theorem label_asymptotic {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| ≤ η → ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
        LabelSmall h (γ/4096) ε B ∧
        2*labelShift h (γ/4096) ε B + 600*γ ≤ C * Real.sqrt |ε| := by
  let Q := labelCost h (1/4096)
  let E₀ : ℝ := 64*(1+B)
  let P : ℝ := 1048576 * Q^2 * E₀
  let A := 1+P
  let D := Q/A * E₀
  let C := 1024*D^2 + 600*A
  let η : ℝ := (1/A)^2
  have hQ : 0 < Q := zero_lt_one.trans_le
    (toll40_one (by norm_num) (by norm_num) (by positivity))
  have hE₀ : 0 < E₀ := by unfold E₀; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hA₁ : 1 ≤ A := by unfold A; linarith only [hP]
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hInv : 0 < 1/A := by positivity
  have hP_A : P ≤ A^2 := by
    unfold A
    nlinarith only [sq_nonneg P, hP]
  refine ⟨C, η, ?_, ?_, ?_⟩
  · unfold C
    positivity
  · unfold η
    positivity
  · intro ε hε hη
    let s := Real.sqrt |ε|
    let γ := A*s
    let L := labelCost h (γ/4096)
    let E := labelError ε B
    have hs : 0 < s := Real.sqrt_pos.2 hε
    have hsη : s ≤ 1/A := by
      simpa only [η, Real.sqrt_sq hInv.le] using Real.sqrt_le_sqrt hη
    have hγ : 0 < γ := mul_pos hA hs
    have hγ₁ : γ ≤ 1 := by
      change A*s ≤ 1
      calc
        _ ≤ A*(1/A) := mul_le_mul_of_nonneg_left hsη hA.le
        _ = 1 := by field_simp [hA.ne']
    have hs₁ : s ≤ 1 := (show s ≤ γ by
      simpa only [γ, one_mul] using mul_le_mul_of_nonneg_right hA₁ hs.le).trans hγ₁
    have hs₂ : s^2 ≤ s := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hs₁ hs.le
    have hE : 0 ≤ E := by unfold E labelError; positivity
    have hEeq : E = E₀*s^2 := by
      unfold E labelError E₀ s
      rw [Real.sq_sqrt (abs_nonneg ε)]
      ring
    have hL : 0 ≤ L := zero_le_one.trans
      (toll40_one (by positivity) (by norm_num) (by positivity))
    have hLbound : L ≤ Q/γ := labelCost_div_le hh hγ hγ₁
    have hLE : L*E ≤ D*s := by
      calc
        _ ≤ (Q/γ)*E := mul_le_mul_of_nonneg_right hLbound hE
        _ = D*s := by
          rw [hEeq]
          dsimp only [D, γ]
          field_simp [hA.ne', hs.ne'] <;> ring
    refine ⟨γ, hγ, hγ₁, ?_, ?_⟩
    · change 1048576 * L^2 * E ≤ 1
      calc
        _ ≤ 1048576 * (Q/γ)^2 * E := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLbound 2) (by norm_num)) hE
        _ = P/A^2 := by
          rw [hEeq]
          dsimp only [P, γ]
          field_simp [hA.ne', hs.ne'] <;> ring
        _ ≤ 1 := (div_le_iff₀ (pow_pos hA 2)).mpr (by simpa only [one_mul] using hP_A)
    · change 2*(512*(L*E)^2) + 600*(A*s) ≤ (1024*D^2 + 600*A)*s
      have hsq : (L*E)^2 ≤ (D*s)^2 := pow_le_pow_left₀ (mul_nonneg hL hE) hLE 2
      calc
        _ ≤ 2*(512*(D*s)^2) + 600*(A*s) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by norm_num)) le_rfl
        _ = 1024*D^2*s^2 + 600*(A*s) := by ring
        _ ≤ 1024*D^2*s + 600*(A*s) := add_le_add
          (mul_le_mul_of_nonneg_left hs₂ (by positivity)) le_rfl
        _ = _ := by ring

end KAMDrift.MatrixNF
