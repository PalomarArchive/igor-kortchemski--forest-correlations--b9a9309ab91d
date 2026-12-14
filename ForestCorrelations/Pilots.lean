module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two independent checks for the V4 roadmap

The first is the rank-one interpolation used in Section 2, valid even at
a singular base matrix. The second is the scalar identity for a finite
change of one spoke weight in Section 3. Neither uses the graph model.
-/

public section

namespace ForestCorrelations

open Matrix

/-- Add one row and column, then use linearity in the last row. -/
theorem det_rank_one_affine {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (u v : ι → R) (s : R) :
    (M + s • vecMulVec u v).det =
      M.det + s * ((M + vecMulVec u v).det - M.det) := by
  let B := fromBlocks M (replicateCol Unit u) (0 : Matrix Unit ι R) 1
  let i : ι ⊕ Unit := Sum.inr ()
  let r : ι ⊕ Unit → R := Sum.elim (fun j => -v j) (fun _ => 0)
  have h (t : R) :
      (M + t • vecMulVec u v).det = M.det + t * (B.updateRow i r).det := by
    have rows : B.updateRow i (B i + t • r) =
        fromBlocks M (replicateCol Unit u) (replicateRow Unit (t • -v)) 1 := by
      ext a b
      cases a <;> cases b <;> simp [updateRow_apply, B, i, r]
    have prod : M - replicateCol Unit u * replicateRow Unit (t • -v) =
        M + t • vecMulVec u v := by
      ext a b
      simp [mul_apply, vecMulVec_apply]
      ring
    rw [← prod, ← det_fromBlocks_one₂₂, ← rows, det_updateRow_add,
        updateRow_eq_self, det_updateRow_smul]
    simp [B]
  have h₁ := h 1
  simp only [one_smul, one_mul] at h₁
  rw [h, h₁, add_sub_cancel_left]

/-- Here d and e are the separated masses for deletion and contraction.
The two pairs have masses x, y after deletion and X, Y after contraction. -/
theorem product_over_affine (d e t x y X Y : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hs : d + t * e ≠ 0) :
    (x + t * X) * (y + t * Y) / (d + t * e) =
      x * y / d + t * (X * Y / e) -
      t * d * e / (d + t * e) * (X / e - x / d) * (Y / e - y / d) := by
  field_simp
  ring

end ForestCorrelations
