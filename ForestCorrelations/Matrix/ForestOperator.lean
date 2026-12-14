module

public import ForestCorrelations.Matrix.ForestMergeDet
import Mathlib.Tactic.Ring

/-! # The single-label difference operator on the forest partition determinant -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical

namespace ForestCorrelations

universe u v r

variable {V : Type u} {E : Type v} {R : Type r} [CommRing R]

/-- The rank-one Laplacian direction of the edge with endpoints `i`, `j`. -/
def edgeLaplacian [DecidableEq V] (i j : V) : Matrix V V R :=
  Matrix.vecMulVec (Pi.single i (1 : R) - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)

/-- The mixed forward diagonal coefficient, with increments of one. -/
def mixedDiag [DecidableEq V] (f : Matrix V V R → R) (i j : V) (A : Matrix V V R) : R :=
  f (A + Matrix.single i i 1 + Matrix.single j j 1) - f (A + Matrix.single i i 1) -
    f (A + Matrix.single j j 1) + f A

variable [Fintype V] [DecidableEq V] (G : Network V E) (F : Finset E)

omit [DecidableEq V] in
private theorem componentCompression_add (A B : Matrix V V R) :
    componentCompression G F (A + B) = componentCompression G F A + componentCompression G F B := by
  simp [componentCompression, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq V] in
private theorem componentCompression_smul (t : R) (A : Matrix V V R) :
    componentCompression G F (t • A) = t • componentCompression G F A := by
  rw [componentCompression, Matrix.mul_smul, Matrix.smul_mul]
  rfl

omit [DecidableEq V] in
private theorem componentCompression_vecMulVec (x y : V → R) :
    componentCompression G F (Matrix.vecMulVec x y) =
      Matrix.vecMulVec (x ᵥ* componentIndicator G F) (y ᵥ* componentIndicator G F) := by
  rw [componentCompression, Matrix.mul_assoc, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
    Matrix.mulVec_transpose]

private theorem single_one_vecMul_componentIndicator (i : V) :
    Pi.single i (1 : R) ᵥ* componentIndicator G F = Pi.single (componentOf G F i) 1 := by
  rw [Matrix.single_one_vecMul]
  ext c
  simp [componentIndicator, Matrix.row, Pi.single_apply, eq_comm]

private theorem componentCompression_single (i : V) :
    componentCompression G F (Matrix.single i i (1 : R)) =
      Matrix.single (componentOf G F i) (componentOf G F i) 1 := by
  rw [Matrix.single_eq_single_vecMulVec_single, componentCompression_vecMulVec,
    single_one_vecMul_componentIndicator, ← Matrix.single_eq_single_vecMulVec_single]

private theorem componentCompression_edgeLaplacian (i j : V) :
    componentCompression G F (edgeLaplacian (R := R) i j) =
      Matrix.vecMulVec (Pi.single (componentOf G F i) 1 - Pi.single (componentOf G F j) 1)
        (Pi.single (componentOf G F i) 1 - Pi.single (componentOf G F j) 1) := by
  simp only [edgeLaplacian, componentCompression_vecMulVec, Matrix.sub_vecMul,
    single_one_vecMul_componentIndicator]

/-- The determinant indexed by the old blocks, in the order target, source,
then the remaining blocks. -/
def orderedCompression (e : E) (h : ¬ Conn G F (G.src e) (G.dst e)) (A : Matrix V V R) :
    Matrix (Unit ⊕ (Unit ⊕ ResidualComponent G F e h)) (Unit ⊕ (Unit ⊕ ResidualComponent G F e h)) R :=
  (1 + componentCompression G F A).submatrix (originalBlockEquiv G F e h) (originalBlockEquiv G F e h)

@[simp] theorem det_orderedCompression (e : E) (h : ¬ Conn G F (G.src e) (G.dst e))
    (A : Matrix V V R) : (orderedCompression G F e h A).det = partitionDet G F A := by
  rw [orderedCompression, Matrix.det_submatrix_equiv_self, partitionDet_eq_component]

private theorem orderedCompression_add_single (e : E) (h : ¬ Conn G F (G.src e) (G.dst e))
    (i : V) (A : Matrix V V R) :
    orderedCompression G F e h (A + Matrix.single i i 1) =
      orderedCompression G F e h A + Matrix.single
        ((originalBlockEquiv G F e h).symm (componentOf G F i))
        ((originalBlockEquiv G F e h).symm (componentOf G F i)) 1 := by
  let q := originalBlockEquiv G F e h
  unfold orderedCompression
  rw [componentCompression_add, componentCompression_single, ← add_assoc, Matrix.submatrix_add]
  change (1 + componentCompression G F A).submatrix q q +
    (Matrix.single (componentOf G F i) (componentOf G F i) 1).submatrix q q = _
  rw [Matrix.submatrix_single_equiv]

omit [Fintype V] [DecidableEq V] in
private theorem originalBlockEquiv_symm_src (e : E) (h : ¬ Conn G F (G.src e) (G.dst e)) :
    (originalBlockEquiv G F e h).symm (componentOf G F (G.src e)) = Merge.right := by
  apply (originalBlockEquiv G F e h).injective
  simp [Merge.right]

omit [Fintype V] [DecidableEq V] in
private theorem originalBlockEquiv_symm_dst (e : E) (h : ¬ Conn G F (G.src e) (G.dst e)) :
    (originalBlockEquiv G F e h).symm (componentOf G F (G.dst e)) = Merge.left := by
  apply (originalBlockEquiv G F e h).injective
  simp [Merge.left]

private theorem orderedCompression_add_edge (e : E) (h : ¬ Conn G F (G.src e) (G.dst e))
    (A : Matrix V V R) (t : R) :
    orderedCompression G F e h (A + t • edgeLaplacian (G.src e) (G.dst e)) =
      orderedCompression G F e h A + t • Matrix.vecMulVec Merge.direction Merge.direction := by
  let q := originalBlockEquiv G F e h
  let v : Component G F → R := Pi.single (componentOf G F (G.src e)) 1 -
    Pi.single (componentOf G F (G.dst e)) 1
  have hsd : componentOf G F (G.src e) ≠ componentOf G F (G.dst e) :=
    fun hj => h ((componentOf_eq_iff G F).mp hj)
  have hv (i : Unit ⊕ (Unit ⊕ ResidualComponent G F e h)) : v (q i) = Merge.direction i := by
    rcases i with i | i
    · cases i
      simp [v, q, Merge.direction, Ne.symm hsd]
    · rcases i with i | i
      · cases i
        simp [v, q, Merge.direction, hsd]
      · have hi : i.1.1 ≠ componentOf G F (G.src e) :=
          fun hEq => i.2 (Subtype.ext hEq)
        have hd : i.1.1 ≠ componentOf G F (G.dst e) := i.1.2
        simp [v, q, Merge.direction, hi, hd]
  unfold orderedCompression
  rw [componentCompression_add, componentCompression_smul, componentCompression_edgeLaplacian,
    ← add_assoc, Matrix.submatrix_add]
  change (1 + componentCompression G F A).submatrix q q + (t • Matrix.vecMulVec v v).submatrix q q = _
  have hmat : (Matrix.vecMulVec v v).submatrix q q = Matrix.vecMulVec Merge.direction Merge.direction := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.vecMulVec_apply, hv]
  rw [Matrix.submatrix_smul]
  change (1 + componentCompression G F A).submatrix q q + t • (Matrix.vecMulVec v v).submatrix q q = _
  rw [hmat]

/-- The mixed diagonal coefficient for distinct endpoint blocks is independent
of the merger translation, because it is the unchanged residual minor. -/
theorem mixedDiag_partitionDet_of_disconnected (e : E) (h : ¬ Conn G F (G.src e) (G.dst e))
    (A : Matrix V V R) :
    mixedDiag (partitionDet G F) (G.src e) (G.dst e) A =
      (Merge.residualBlocks (orderedCompression G F e h A)).det := by
  unfold mixedDiag
  simp only [← det_orderedCompression G F e h, orderedCompression_add_single,
    originalBlockEquiv_symm_src, originalBlockEquiv_symm_dst]
  exact Merge.det_mixed_diagonal _

private theorem partitionDet_add_edge_of_connected (e : E) (h : Conn G F (G.src e) (G.dst e))
    (A : Matrix V V R) (t : R) :
    partitionDet G F (A + t • edgeLaplacian (G.src e) (G.dst e)) = partitionDet G F A := by
  have hq := (componentOf_eq_iff G F).mpr h
  simp only [partitionDet_eq_component, componentCompression_add, componentCompression_smul,
    componentCompression_edgeLaplacian, hq, sub_self]
  simp [Matrix.vecMulVec_zero]

private theorem mixedDiag_partitionDet_of_connected (e : E) (h : Conn G F (G.src e) (G.dst e))
    (A : Matrix V V R) : mixedDiag (partitionDet G F) (G.src e) (G.dst e) A = 0 := by
  let c := componentOf G F (G.dst e)
  let M := (1 + componentCompression G F A : Matrix (Component G F) (Component G F) R)
  let D := Matrix.single c c (1 : R)
  have hq := (componentOf_eq_iff G F).mpr h
  have ht := det_rank_one_affine M (Pi.single c (1 : R)) (Pi.single c 1) (2 : R)
  rw [← Matrix.single_eq_single_vecMulVec_single] at ht
  change (M + (2 : R) • D).det = M.det + 2 * ((M + D).det - M.det) at ht
  unfold mixedDiag
  simp only [partitionDet_eq_component, componentCompression_add, componentCompression_single, hq,
    ← add_assoc]
  change (M + D + D).det - (M + D).det - (M + D).det + M.det = 0
  rw [add_assoc, ← two_smul R D, ht]
  ring

/-- The per-partition operator either leaves the contribution unchanged or
adds the weight times the contribution of the merged partition. -/
theorem partitionDet_insert_operator (e : E) (A : Matrix V V R) (t : R) :
    let Ae := A + t • edgeLaplacian (G.src e) (G.dst e)
    partitionDet G F Ae - t * mixedDiag (partitionDet G F) (G.src e) (G.dst e) Ae =
      partitionDet G F A + if Conn G F (G.src e) (G.dst e) then 0 else
        t * partitionDet G (insert e F) A := by
  by_cases h : Conn G F (G.src e) (G.dst e)
  · simp [h, partitionDet_add_edge_of_connected G F e h, mixedDiag_partitionDet_of_connected G F e h]
  · have hdet := Merge.det_add_smul_direction (orderedCompression G F e h A) t
    unfold orderedCompression at hdet
    rw [det_mergedBlocks_sub_unit G F e h] at hdet
    change ((orderedCompression G F e h A) + t • Matrix.vecMulVec Merge.direction Merge.direction).det =
      (orderedCompression G F e h A).det + t * (partitionDet G (insert e F) A +
        (Merge.residualBlocks (orderedCompression G F e h A)).det) at hdet
    dsimp only
    rw [mixedDiag_partitionDet_of_disconnected G F e h, orderedCompression_add_edge,
      Merge.residualBlocks_smul_direction, ← det_orderedCompression G F e h,
      orderedCompression_add_edge, hdet, ite_eq_right h, det_orderedCompression]
    ring

end ForestCorrelations

end
