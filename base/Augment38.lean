import Drive38

/-! Separate the two lanes before forming the Gram matrix. No truncation
of any component is involved. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def slice38Linear (j : Fin 2) : V →ₗ[ℂ] V where
  toFun x := ⟨fun n => x (slot23 j n),
    memℓp_gen (((lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective
      (slot_inj23 j))⟩
  map_add' _ _ := by apply lp.ext; rfl
  map_smul' _ _ := by apply lp.ext; rfl

def slice38 (j : Fin 2) : V →L[ℂ] V :=
  (slice38Linear j).mkContinuous 1 (by
    intro x
    rw [one_mul,← (lane23 j).norm_map (slice38Linear j x)]
    refine lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0) ?_
    intro i
    revert i
    apply at_slots23
    intro k n
    rw [lane_slot23]
    by_cases h : k = j
    · rw [if_pos h,h]
      exact le_rfl
    rw [if_neg h,norm_zero]
    exact norm_nonneg _)

theorem slice38_apply (j : Fin 2) (x : V) (n : ℕ) :
    slice38 j x n = x (slot23 j n) := rfl

theorem slice38_restore (x : V) :
    lane23 0 (slice38 0 x) + lane23 1 (slice38 1 x) = x := by
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro k n
  fin_cases k <;> simp [slice38_apply]

theorem slice38_inner (x y : V) :
    ⟪slice38 0 x,slice38 0 y⟫_ℂ + ⟪slice38 1 x,slice38 1 y⟫_ℂ = ⟪x,y⟫_ℂ := by
  calc
    _ = ⟪lane23 0 (slice38 0 x) + lane23 1 (slice38 1 x),
         lane23 0 (slice38 0 y) + lane23 1 (slice38 1 y)⟫_ℂ := by
      simp only [inner_add_left,inner_add_right,LinearIsometry.inner_map_map,
        lane_orth23 (by decide : (0:Fin 2) ≠ 1),lane_orth23 (by decide : (1:Fin 2) ≠ 0),
        add_zero,zero_add]
    _ = _ := by rw [slice38_restore,slice38_restore]

theorem slice38_mv (B : HS) (x : V) (j : Fin 2) (n : ℕ) :
    mv (twin23 B) x (slot23 j n) = mv B (slice38 j x) n := by
  calc
    _ = mv (twin23 B) (lane23 0 (slice38 0 x) + lane23 1 (slice38 1 x)) (slot23 j n) :=
      by rw [slice38_restore]
    _ = _ := by
      rw [map_add,mv_lane23,mv_lane23]
      fin_cases j <;> simp

abbrev Label38 := Fin 2 × Fin 2
abbrev Matrix38 := Label38 → Label38 → ℂ

def cell38 (x : Pair25) (j : Label38) := slice38 j.2 (x j.1)

def array38 (x : Pair25) : Matrix38 := fun i j => ⟪cell38 x i,cell38 x j⟫_ℂ

def table38 (x : Pair25) : Matrix38 := array38 (merge21 x)

def trace38 (A : Matrix38) (i j : Fin 2) : ℂ := A (i,0) (j,0) + A (i,1) (j,1)

def diag38 (A : Matrix38) : Frequency 2 := fun i => (trace38 A i i).re

theorem trace38_array (x : Pair25) (i j : Fin 2) :
    trace38 (array38 x) i j = ⟪x i,x j⟫_ℂ := slice38_inner _ _

theorem diag38_array (x : Pair25) : diag38 (array38 x) = mass21 x := by
  funext i
  rw [diag38,trace38_array,mass21,@norm_sq_eq_re_inner ℂ]
  rfl

theorem trace38_beat (x : Pair25) : trace38 (table38 x) 0 1 = beat38 x :=
  trace38_array _ _ _

theorem diag38_table (x : Pair25) : diag38 (table38 x) = mass21 (merge21 x) :=
  diag38_array _

end KAMDrift.MatrixNF
