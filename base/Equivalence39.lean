import Canonical39
import State39

/-! Explicit two-sided inverse on lifted angles, Hilbert state and actions.
The inverse first recovers the intermediate point of the ordered factors. -/
noncomputable section
namespace KAMDrift.MatrixNF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem shadow39_mix (s : ℝ) (x : Pair25) : shadow39 (mix39 s x) = shadow39 x := by
  rw [shadow39,mix39,basis39_inv,twist39_energy]
  rfl

def undoAction39 (F G : E → ℝ) (b : E) (y : Pair25) (A : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  A - shadow39 y • fderiv ℝ G b - contrastEnergy38 (mix39 (-G b) y) • fderiv ℝ F b

theorem undoAction39_action (F G : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) :
    undoAction39 F G b (map39 F G (b,x)) (action39 F G b x A) = A := by
  change undoAction39 F G b (mix39 (G b) (twist39 (F b) x)) (action39 F G b x A) = _
  rw [undoAction39,action39,shadow39_mix,mix39_pair,neg_add_cancel,mix39_zero,
    twist39_energy,add_sub_cancel_right,add_sub_cancel_right]

theorem action39_undoAction (F G : E → ℝ) (b : E) (y : Pair25) (A : E →L[ℝ] ℝ) :
    action39 F G b (undo39 (F b) (G b) y) (undoAction39 F G b y A) = A := by
  rw [action39,undoAction39,undo39,twist39_energy,twist39_pair,add_neg_cancel,
    twist39_zero,shadow39_mix,sub_add_cancel,sub_add_cancel]

/-- The lifted coordinate change is globally invertible for every pair of
coefficient functions. Its Liouville identity requires their differentiability. -/
def lifted39 (F G : E → ℝ) :
    (E × Pair25 × (E →L[ℝ] ℝ)) ≃ (E × Pair25 × (E →L[ℝ] ℝ)) where
  toFun p := (p.1, map39 F G (p.1,p.2.1), action39 F G p.1 p.2.1 p.2.2)
  invFun p := (p.1, undo39 (F p.1) (G p.1) p.2.1, undoAction39 F G p.1 p.2.1 p.2.2)
  left_inv := by
    rintro ⟨b,x,A⟩
    change (b, undo39 (F b) (G b) (step39 (F b) (G b) x),
      undoAction39 F G b (map39 F G (b,x)) (action39 F G b x A)) = _
    rw [undo39_step,undoAction39_action]
  right_inv := by
    rintro ⟨b,y,A⟩
    change (b, step39 (F b) (G b) (undo39 (F b) (G b) y),
      action39 F G b (undo39 (F b) (G b) y) (undoAction39 F G b y A)) = _
    rw [step39_undo,action39_undoAction]

end KAMDrift.MatrixNF
