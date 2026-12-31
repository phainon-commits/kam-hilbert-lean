import WindingLabels
import WindingNear
import WindingTorus

/-! A single perturbation, infinitely many different positive masses,
and one torus rotation after the integer change of angular coordinates.
The smallness threshold is independent of the winding index. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite KAMWinding

def windingCost (h : ℝ) := toll40 (1/1000) (1/6) (h/2)

def windingRadius (h B : ℝ) := 1 / (67108864 * windingCost h ^ 2 * (1+B))

theorem windingCost_one {h : ℝ} (hh : 0 < h) : 1 ≤ windingCost h :=
  toll40_one (by norm_num) (by norm_num) (by positivity)

theorem windingRadius_pos {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) :
    0 < windingRadius h B := by
  have hl := zero_lt_one.trans_le (windingCost_one hh)
  unfold windingRadius
  positivity

def windingCenter (τ : ℝ) := τ / Real.sqrt 2

def windingScale (τ ε B : ℝ) := 16 * (|4 * windingCenter τ * ε| * B)

variable {B h τ ε m : ℝ} {f : Frequency 2 → ℝ}

private theorem windingCenter_bounds (ht : τ ∈ Set.Icc (1/2 : ℝ) 1) :
    0 < windingCenter τ ∧ windingCenter τ ≤ 1 ∧ speed39 (windingCenter τ) 0 = τ := by
  have hp : 0 < τ := lt_of_lt_of_le (by norm_num) ht.1
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hsp : 0 < Real.sqrt 2 := zero_lt_one.trans_le hs
  unfold windingCenter
  refine ⟨by positivity, (div_le_iff₀ hsp).2 (by rw [one_mul]; exact ht.2.trans hs),?_⟩
  rw [speed39,mul_zero,sub_zero]
  field_simp

private theorem winding_small (hh : 0 < h) (hB : 0 ≤ B)
    (ht : τ ∈ Set.Icc (1/2 : ℝ) 1) (hε : |ε| ≤ windingRadius h B) :
    8192*64*(1+|τ|)*windingCost h^2*windingScale τ ε B ≤ 1 ∧
    windingScale τ ε B ≤ 2*τ ∧
    windingCost h * windingScale τ ε B ≤ 1/1024 := by
  have hl := windingCost_one hh
  have hlp : 0 < windingCost h := by linarith
  have hp : 0 < τ := lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨hμ,hμ',_⟩ := windingCenter_bounds ht
  have he : windingScale τ ε B ≤ 64 * |ε| * (1+B) := by
    unfold windingScale
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*windingCenter τ)]
    calc
      _ ≤ 16 * (4 * 1 * |ε| * (1+B)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hμ' (by norm_num)) (abs_nonneg _))
            (by linarith only) hB (by positivity)) (by norm_num)
      _ = _ := by ring
  have he0 : 0 ≤ windingScale τ ε B := by unfold windingScale; positivity
  have he1 : 1048576 * windingCost h ^ 2 * windingScale τ ε B ≤ 1 := by
    calc
      _ ≤ 1048576 * windingCost h ^ 2 * (64 * |ε| * (1+B)) := by gcongr
      _ = |ε| * (67108864 * windingCost h ^ 2 * (1+B)) := by ring
      _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < 67108864 * windingCost h ^ 2 * (1+B))).mp hε
  have he2 := mul_le_mul_of_nonneg_right (show windingCost h ≤ windingCost h ^ 2 by
    nlinarith only [hl]) he0
  have he3 := mul_le_mul_of_nonneg_right hl he0
  refine ⟨?_,by linarith only [he1,he2,he3,ht.1],by linarith only [he1,he2]⟩
  rw [abs_of_pos hp]
  apply le_trans _ he1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [ht.2]) (sq_nonneg _)) he0

/-- One actual reduction and the resulting tori with fixed angle label.
The same chain witnesses the assertions about the original flow. -/
def WindingReturn41 (hh : 0 < h) (B ε : ℝ) (f : Frequency 2 → ℝ) (n : ℕ) (m : ℝ) : Prop :=
  ∃ c : Chain40 silver40 (pellLabel n) (1/1000) (1/6) h (windingScale (pellLabel n) ε B),
    Return41 c hh (windingCenter (pellLabel n)) m ε f ∧
    WoundTori41 c hh m (1/2) ∧
    windingCost h * windingScale (pellLabel n) ε B ≤ 1/1024

theorem Wiener40.winding_member (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hε : |ε| ≤ windingRadius h B) (n : ℕ) :
    ∃ m : ℝ, 0 < m ∧ WindingReturn41 hh B ε f n m := by
  obtain ⟨hμ,_,hc⟩ := windingCenter_bounds (pellLabel_mem_Icc n)
  obtain ⟨h₁,h₂,h₃⟩ := winding_small hh hf.nn (pellLabel_mem_Icc n) hε
  obtain ⟨c,m,H⟩ := hf.kam41 hμ hc hh (pellLabel_safe n) (by norm_num)
    silver40_free (by norm_num) h₁ h₂
  obtain ⟨k,hk⟩ := pellLabel_winding n
  exact ⟨m,H.original.pos,c,H,H.woundTori41 k hk,h₃⟩

theorem WindingReturn41.index_unique {hh : 0 < h} {i j : ℕ}
    (hi : WindingReturn41 hh B ε f i m) (hj : WindingReturn41 hh B ε f j m) :
    i = j := by
  obtain ⟨c,H,_,ha⟩ := hi
  obtain ⟨c',H',_,hb⟩ := hj
  exact pellLabel_injective (H.same_mass_same_label H' ha hb)

/-- The quantifier over the integer comes after fixing the whole waveform,
the perturbation and the width. All shells are genuinely distinct. -/
theorem Wiener40.winding_family (hf : Wiener40 (2*h) f B) (hh : 0 < h)
    (hε : |ε| ≤ windingRadius h B) :
    ∃ m : ℕ → ℝ, Function.Injective m ∧
      ∀ n, 0 < m n ∧ WindingReturn41 hh B ε f n (m n) := by
  choose m hm using hf.winding_member hh hε
  refine ⟨m,?_,hm⟩
  intro i j hij
  have hi := (hm i).2
  rw [hij] at hi
  exact hi.index_unique (hm j).2

/-- A positive radius for the original example, with no hypothesis other
than a positive strip width and the explicit perturbation bound. -/
theorem double40_winding (hh : 0 < h)
    (hε : |ε| ≤ windingRadius h (Real.exp (4*h))) :
    ∃ m : ℕ → ℝ, Function.Injective m ∧
      ∀ n, 0 < m n ∧ WindingReturn41 hh (Real.exp (4*h)) ε double40_wave n (m n) :=
  (double40_wiener hh).winding_family hh hε

end KAMDrift.MatrixNF

