module

public import ForestCorrelations.Matrix.ForestMerge
public import ForestCorrelations.Matrix.Merge
import Mathlib.Tactic.Ring

/-! # The matrix determinant on the two distinguished connectivity blocks -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical

namespace ForestCorrelations

universe u v r

variable {V : Type u} {E : Type v} {R : Type r} [CommRing R] [Fintype V]
variable (G : Network V E) (F : Finset E) (e : E)

/-- The two-block row and column sums are the incidence transfer in the
appropriate component index order. -/
theorem mergedBlocks_eq_mergeIndicator (h : ¬ Conn G F (G.src e) (G.dst e))
    (M : Matrix (Component G F) (Component G F) R) :
    Merge.mergedBlocks (M.submatrix (originalBlockEquiv G F e h) (originalBlockEquiv G F e h)) =
      (((mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) R)ᵀ * M) *
        mergeIndicator G F e h).submatrix (survivingBlockEquiv G F e h) (survivingBlockEquiv G F e h) := by
  classical
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · cases i; cases j
    rw [Merge.mergedBlocks_apply_inl_inl]
    simp only [Matrix.submatrix_apply, Merge.left, Merge.right, originalBlockEquiv_inl,
      originalBlockEquiv_inr_inl, survivingBlockEquiv_inl, mul_mergeIndicator_apply,
      mergeIndicator_transpose_mul_apply, mergeSurvivor_val, ite_true]
    ring
  · cases i
    simp [Merge.left, Merge.right, Merge.residualIndex, mul_mergeIndicator_apply,
      mergeIndicator_transpose_mul_apply, j.2, mergeSurvivor_val, add_comm]
  · cases j
    simp [Merge.left, Merge.right, Merge.residualIndex, mul_mergeIndicator_apply,
      mergeIndicator_transpose_mul_apply, i.2, mergeSurvivor_val, add_comm]
  · simp [Merge.residualIndex, mul_mergeIndicator_apply, mergeIndicator_transpose_mul_apply, i.2, j.2]

/-- The determinant of the inverse-indexed corrected merged block matrix is
exactly the partition determinant of the inserted forest. -/
theorem det_mergedBlocks_sub_unit [DecidableEq V]
    (h : ¬ Conn G F (G.src e) (G.dst e)) (A : Matrix V V R) :
    let M := (1 + componentCompression G F A).submatrix
      (originalBlockEquiv G F e h) (originalBlockEquiv G F e h)
    (Merge.mergedBlocks M - Matrix.vecMulVec Merge.mergedUnit Merge.mergedUnit).det =
      partitionDet G (insert e F) A := by
  classical
  dsimp only
  rw [mergedBlocks_eq_mergeIndicator G F e h]
  let J := (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) R)
  let q := survivingBlockEquiv G F e h
  have hGram : Jᵀ * J = 1 + Matrix.single (mergeSurvivor G F e h) (mergeSurvivor G F e h) 1 :=
    mergeIndicator_transpose_mul G F e h
  have hUnit : (Matrix.single (mergeSurvivor G F e h) (mergeSurvivor G F e h) (1 : R)).submatrix q q =
      Matrix.vecMulVec Merge.mergedUnit Merge.mergedUnit := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · cases i; cases j
      simp [q, Matrix.vecMulVec_apply, Merge.mergedUnit]
    · cases i
      simp [q, Matrix.vecMulVec_apply, Merge.mergedUnit, Ne.symm j.2]
    · cases j
      simp [q, Matrix.vecMulVec_apply, Merge.mergedUnit, Ne.symm i.2]
    · simp [q, Matrix.vecMulVec_apply, Merge.mergedUnit, Ne.symm i.2]

  change ((Jᵀ * (1 + componentCompression G F A) * J).submatrix q q - _).det = _
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hGram, Matrix.submatrix_add]
  change (((1 + Matrix.single (mergeSurvivor G F e h) (mergeSurvivor G F e h) 1 :
    Matrix (MergedComponent G F e) (MergedComponent G F e) R).submatrix q q +
      (Jᵀ * componentCompression G F A * J).submatrix q q) - _).det = _
  rw [Matrix.submatrix_add]
  change (((1 : Matrix (MergedComponent G F e) (MergedComponent G F e) R).submatrix q q +
    (Matrix.single (mergeSurvivor G F e h) (mergeSurvivor G F e h) 1).submatrix q q +
    (Jᵀ * componentCompression G F A * J).submatrix q q) - _).det = _
  rw [Matrix.submatrix_one_equiv q, hUnit, add_right_comm, add_sub_cancel_right]
  have hadd : (1 + Jᵀ * componentCompression G F A * J).submatrix q q =
      1 + (Jᵀ * componentCompression G F A * J).submatrix q q := by
    rw [Matrix.submatrix_add]
    change (1 : Matrix (MergedComponent G F e) (MergedComponent G F e) R).submatrix q q + _ = _
    rw [Matrix.submatrix_one_equiv q]
  rw [← hadd, Matrix.det_submatrix_equiv_self q, partitionDet_insert_eq_merge G F e h]

namespace Merge

/-- The diagonal coefficient at a distinguished index is the complementary principal minor. -/
theorem det_add_diagonal_head {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Unit ⊕ κ) (Unit ⊕ κ) R) (s : R) :
    (M + s • Matrix.single (Sum.inl ()) (Sum.inl ()) 1).det =
      M.det + s * (M.submatrix Sum.inr Sum.inr).det := by
  let r : Unit ⊕ κ → R := fun j => if Sum.inl () = j then 1 else 0
  let head : Unit ⊕ κ := Sum.inl ()
  have rows : M + s • Matrix.single head head 1 = M.updateRow head (M head + s • r) := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
      simp [head, r, Matrix.updateRow_apply]
  have block : M.updateRow head r =
      Matrix.fromBlocks 1 0 (M.submatrix Sum.inr (fun _ => head)) (M.submatrix Sum.inr Sum.inr) := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
      simp [head, r, Matrix.updateRow_apply]
  rw [rows, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    block, Matrix.det_fromBlocks_one₁₁]
  simp

/-- The mixed diagonal coefficient at the two distinguished indices is the
principal minor on the remaining indices. -/
theorem det_mixed_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
    let L := Matrix.single left left (1 : R)
    let D := Matrix.single right right (1 : R)
    (M + D + L).det - (M + D).det - (M + L).det + M.det = (residualBlocks M).det := by
  dsimp only
  have hL (A : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) :
      (A + Matrix.single left left (1 : R)).det = A.det + (A.submatrix Sum.inr Sum.inr).det := by
    simpa [left] using det_add_diagonal_head A (1 : R)
  have hD : ((M + Matrix.single right right (1 : R)).submatrix Sum.inr Sum.inr).det =
      (M.submatrix Sum.inr Sum.inr).det + (residualBlocks M).det := by
    have hmat : (M + Matrix.single right right (1 : R)).submatrix Sum.inr Sum.inr =
        M.submatrix Sum.inr Sum.inr + Matrix.single (Sum.inl ()) (Sum.inl ()) 1 := by
      ext i j
      rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
        simp [right]
    rw [hmat]
    have hre : ((M.submatrix Sum.inr Sum.inr).submatrix Sum.inr Sum.inr) = residualBlocks M := by
      ext i j
      rw [residualBlocks]
      simp only [Matrix.submatrix_apply, residualIndex]
    have hhead := det_add_diagonal_head (M.submatrix Sum.inr Sum.inr) (1 : R)
    rw [hre] at hhead
    simpa only [one_smul, one_mul] using hhead
  rw [hL, hL, hD]
  ring

/-- The residual principal minor ignores translations in the merger direction. -/
theorem residualBlocks_smul_direction {κ : Type*}
    (M : Matrix (Unit ⊕ (Unit ⊕ κ)) (Unit ⊕ (Unit ⊕ κ)) R) (s : R) :
    residualBlocks (M + s • Matrix.vecMulVec direction direction) = residualBlocks M := by
  ext i j
  simp [residualBlocks, residualIndex, direction, Matrix.vecMulVec_apply]

end Merge

end ForestCorrelations

end
