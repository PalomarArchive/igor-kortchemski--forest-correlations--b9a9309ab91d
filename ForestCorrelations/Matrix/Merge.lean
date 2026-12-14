module

public import ForestCorrelations.Pilots
import Mathlib.Tactic.Ring

/-!
# The two-block determinant merger

This file isolates the matrix computation used in Lemma 2.1.  The two
distinguished indices are the two `Unit` summands; all remaining indices form
`κ`.  Adding the first distinguished row and column to the second turns the
rank-one direction into a single diagonal entry.  Laplace expansion in that
entry gives the merged determinant.  A second expansion at the merged diagonal
produces the principal minor on `κ`, with no invertibility hypothesis.
-/

public section

namespace ForestCorrelations

open Matrix

namespace Merge

/-- The first of the two distinguished blocks. -/
@[expose] def left {κ : Type*} : Unit ⊕ (Unit ⊕ κ) := Sum.inl ()

/-- The second of the two distinguished blocks. -/
@[expose] def right {κ : Type*} : Unit ⊕ (Unit ⊕ κ) := Sum.inr (Sum.inl ())

/-- A residual block. -/
@[expose] def residualIndex {κ : Type*} (k : κ) : Unit ⊕ (Unit ⊕ κ) := Sum.inr (Sum.inr k)

/-- The rank-one direction supported on the two distinguished blocks. -/
@[expose] def direction {κ R : Type*} [CommRing R] : Unit ⊕ (Unit ⊕ κ) → R :=
  Sum.elim (fun _ => -1) (Sum.elim (fun _ => 1) (fun _ => 0))

/-- The residual square matrix. -/
@[expose] def residualBlocks {κ R : Type*} (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    Matrix κ κ R :=
  M.submatrix residualIndex residualIndex

private def scalar {R : Type*} (a : R) : Matrix Unit Unit R := fun _ _ => a

/-- Merge the two distinguished rows and columns.  The residual block is left
unchanged, including its off-diagonal and non-symmetric entries. -/
def mergedBlocks {κ R : Type*} [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    Matrix (Unit ⊕ κ) (Unit ⊕ κ) R :=
  fromBlocks
    (scalar (M left left + M left right + M right left + M right right))
    (fun _ k => M left (residualIndex k) + M right (residualIndex k))
    (fun k _ => M (residualIndex k) left + M (residualIndex k) right)
    (residualBlocks M)

@[simp] theorem mergedBlocks_apply_inl_inl {κ R : Type*} [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    mergedBlocks M (Sum.inl ()) (Sum.inl ()) =
      M left left + M left right + M right left + M right right := by
  simp [mergedBlocks, Matrix.fromBlocks, scalar]

@[simp] theorem mergedBlocks_apply_inl_inr {κ R : Type*} [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) (j : κ) :
    mergedBlocks M (Sum.inl ()) (Sum.inr j) = M left (residualIndex j) + M right (residualIndex j) := by
  simp [mergedBlocks, Matrix.fromBlocks]

@[simp] theorem mergedBlocks_apply_inr_inl {κ R : Type*} [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) (i : κ) :
    mergedBlocks M (Sum.inr i) (Sum.inl ()) = M (residualIndex i) left + M (residualIndex i) right := by
  simp [mergedBlocks, Matrix.fromBlocks]

@[simp] theorem mergedBlocks_apply_inr_inr {κ R : Type*} [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) (i j : κ) :
    mergedBlocks M (Sum.inr i) (Sum.inr j) = M (residualIndex i) (residualIndex j) := by
  simp [mergedBlocks, Matrix.fromBlocks, residualBlocks]

/-- The standard vector at the merged distinguished index. -/
@[expose] def mergedUnit {κ R : Type*} [CommRing R] : Unit ⊕ κ → R :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private def transformedDirection {κ R : Type*} [CommRing R] : Unit ⊕ (Unit ⊕ κ) → R :=
  Sum.elim (fun _ => -1) (fun _ => 0)

private def leftBasis {κ R : Type*} [CommRing R] : Unit ⊕ (Unit ⊕ κ) → R :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private def sumLeftBasis {τ R : Type*} [CommRing R] : Unit ⊕ τ → R :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private def lowerIndex {κ : Type*} : Unit ⊕ κ → Unit ⊕ (Unit ⊕ κ)
  | Sum.inl _ => right
  | Sum.inr k => residualIndex k

private def addFirstColumn {κ R : Type*} [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R :=
  M.updateCol right (fun i => M i right + M i left)

private def addFirstRow {κ R : Type*} [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R :=
  M.updateRow right (M right + M left)

private def transformed {κ R : Type*} [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R :=
  addFirstRow (addFirstColumn M)

private lemma right_ne_left {κ : Type*} :
    (right : Unit ⊕ (Unit ⊕ κ)) ≠ left := by
  simp [right, left]

private lemma transform_add_direction {κ R : Type*} [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    addFirstRow (addFirstColumn (M + vecMulVec direction direction)) =
      transformed M + vecMulVec transformedDirection transformedDirection := by
  ext i j
  rcases i with (⟨⟩ | ⟨⟩ | i) <;> rcases j with (⟨⟩ | ⟨⟩ | j) <;>
    simp [addFirstRow, addFirstColumn, transformed, direction, transformedDirection,
      left, right, Matrix.updateRow_apply, vecMulVec_apply] <;> ring

private lemma det_addFirstColumn {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (addFirstColumn M).det = M.det := by
  exact det_updateCol_add_self M right_ne_left

private lemma det_addFirstRow {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (addFirstRow M).det = M.det := by
  exact det_updateRow_add_self M right_ne_left

private lemma det_transformed {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (transformed M).det = M.det := by
  rw [transformed, det_addFirstRow, det_addFirstColumn]

private lemma det_add_direction_eq_transformed {κ R : Type*}
    [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (M + vecMulVec direction direction).det =
      (transformed M + vecMulVec transformedDirection transformedDirection).det := by
  calc
    (M + vecMulVec direction direction).det =
        (addFirstColumn (M + vecMulVec direction direction)).det :=
      (det_addFirstColumn _).symm
    _ = (addFirstRow (addFirstColumn (M + vecMulVec direction direction))).det :=
      (det_addFirstRow _).symm
    _ = (transformed M + vecMulVec transformedDirection transformedDirection).det := by
      rw [transform_add_direction]

private lemma transformed_lower {κ R : Type*} [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (transformed M).submatrix lowerIndex lowerIndex = mergedBlocks M := by
  ext i j
  rcases i with (⟨⟩ | i) <;> rcases j with (⟨⟩ | j) <;>
    simp [transformed, addFirstRow, addFirstColumn, lowerIndex, mergedBlocks,
      residualBlocks, left, right, residualIndex, Matrix.updateRow_apply, scalar,
      Matrix.fromBlocks] <;> ring

private lemma det_transformed_add_direction {κ R : Type*}
    [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (transformed M + vecMulVec transformedDirection transformedDirection).det =
      (transformed M).det + (mergedBlocks M).det := by
  have hrow : transformed M + vecMulVec transformedDirection transformedDirection =
      (transformed M).updateRow left ((transformed M) left + leftBasis) := by
    ext i j
    rcases i with (⟨⟩ | ⟨⟩ | i) <;> rcases j with (⟨⟩ | ⟨⟩ | j) <;>
      simp [transformedDirection, leftBasis, left, Matrix.updateRow_apply, vecMulVec_apply]
  have hblock : (transformed M).updateRow left leftBasis =
      fromBlocks 1 0 ((transformed M).submatrix lowerIndex (fun _ => left))
        ((transformed M).submatrix lowerIndex lowerIndex) := by
    ext i j
    rcases i with (⟨⟩ | ⟨⟩ | i) <;> rcases j with (⟨⟩ | ⟨⟩ | j) <;>
      simp [leftBasis, left, right, residualIndex, lowerIndex, Matrix.updateRow_apply]
  rw [hrow, det_updateRow_add, updateRow_eq_self, hblock, det_fromBlocks_one₁₁]
  simp only [Matrix.mul_zero, sub_zero]
  rw [transformed_lower]

/-- The coefficient of the two-block rank-one direction is exactly the
determinant with those two blocks merged. -/
theorem det_add_direction_sub {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (M + vecMulVec direction direction).det - M.det = (mergedBlocks M).det := by
  rw [det_add_direction_eq_transformed, det_transformed_add_direction, det_transformed]
  ring

private lemma det_fromBlocks_add_one {τ R : Type*} [Fintype τ] [DecidableEq τ] [CommRing R]
    (a : R) (B : Matrix Unit τ R) (C : Matrix τ Unit R) (D : Matrix τ τ R) :
    (fromBlocks (scalar (a + 1)) B C D).det = (fromBlocks (scalar a) B C D).det + D.det := by
  let N := fromBlocks (scalar a) B C D
  have hrow : fromBlocks (scalar (a + 1)) B C D =
      N.updateRow (Sum.inl ()) (N (Sum.inl ()) + sumLeftBasis) := by
    ext i j
    rcases i with (⟨⟩ | i) <;> rcases j with (⟨⟩ | j) <;>
      simp [N, scalar, sumLeftBasis, Matrix.updateRow_apply]
  have hblock : N.updateRow (Sum.inl ()) sumLeftBasis = fromBlocks 1 0 C D := by
    ext i j
    rcases i with (⟨⟩ | i) <;> rcases j with (⟨⟩ | j) <;>
      simp [N, sumLeftBasis, Matrix.updateRow_apply]
  rw [hrow, det_updateRow_add, updateRow_eq_self, hblock, det_fromBlocks_one₁₁]
  simp [N]

/-- Expanding the merged diagonal entry gives the merged determinant with that
entry lowered by one, plus the original residual principal minor. -/
theorem det_mergedBlocks {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    (mergedBlocks M).det =
      (mergedBlocks M - vecMulVec mergedUnit mergedUnit).det + (residualBlocks M).det := by
  let a := M left left + M left right + M right left + M right right
  let B : Matrix Unit κ R := fun _ k => M left (residualIndex k) + M right (residualIndex k)
  let C : Matrix κ Unit R := fun k _ => M (residualIndex k) left + M (residualIndex k) right
  have h := det_fromBlocks_add_one (a - 1) B C (residualBlocks M)
  rw [sub_add_cancel] at h
  have hsub : mergedBlocks M - vecMulVec mergedUnit mergedUnit =
      fromBlocks (scalar (a - 1)) B C (residualBlocks M) := by
    ext i j
    rcases i with (⟨⟩ | i) <;> rcases j with (⟨⟩ | j) <;>
      simp [mergedBlocks, a, B, C, scalar, mergedUnit, residualBlocks,
        Matrix.fromBlocks, vecMulVec_apply]
  change (fromBlocks (scalar a) B C (residualBlocks M)).det =
    (mergedBlocks M - vecMulVec mergedUnit mergedUnit).det + (residualBlocks M).det
  rw [hsub]
  exact h

/-- Fully graph-independent form of the merger identity supplying Lemma 2.1:
the affine rank-one coefficient is the contracted determinant plus one
residual principal minor. -/
theorem det_add_smul_direction {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) (s : R) :
    (M + s • vecMulVec direction direction).det =
      M.det + s * ((mergedBlocks M - vecMulVec mergedUnit mergedUnit).det +
        (residualBlocks M).det) := by
  rw [det_rank_one_affine, det_add_direction_sub, det_mergedBlocks]

end Merge

end ForestCorrelations
