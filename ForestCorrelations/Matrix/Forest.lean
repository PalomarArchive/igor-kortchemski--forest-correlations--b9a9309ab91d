module

public import ForestCorrelations.Forest.Insertion
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Fixed-size matrices for the forest polynomial

The columns of the component incidence matrix are indexed by the quotient by
connectivity. The forest polynomial can be evaluated on the fixed vertex type,
using the matrix of connectivity indicators in place of varying component types.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Matrix

namespace ForestCorrelations

universe u v r

variable {V : Type u} {E : Type v} (G : Network V E) (F : Finset E)

/-- The equivalence relation induced by the selected labels. -/
def connSetoid : Setoid V where
  r := Conn G F
  iseqv := conn_equivalence G F

/-- The connected components of the selected labels, including isolated vertices. -/
def Component := Quotient (connSetoid G F)

/-- The component containing a vertex. -/
def componentOf (i : V) : Component G F := Quotient.mk _ i

@[simp] theorem componentOf_eq_iff {i j : V} :
    componentOf G F i = componentOf G F j ↔ Conn G F i j :=
  Quotient.eq_iff_equiv

instance [Finite V] : Finite (Component G F) := by
  unfold Component
  infer_instance

instance [Finite V] : Fintype (Component G F) := Fintype.ofFinite _

/-- Every component contains a vertex. -/
theorem componentOf_surjective : Function.Surjective (componentOf G F) :=
  Quotient.mk_surjective

variable {R : Type r}

section Indicators

variable [Zero R] [One R]

/-- The component incidence matrix has one unit entry in each row. -/
def componentIndicator : Matrix V (Component G F) R :=
  Matrix.of fun i B => if componentOf G F i = B then 1 else 0

/-- The matrix of connectivity indicators on the fixed vertex type. -/
def connMatrix : Matrix V V R := Matrix.of fun i j => if Conn G F i j then 1 else 0

end Indicators

/-- Two vertices are connected exactly when their component rows have the same unit entry. -/
theorem componentIndicator_mul_transpose [Finite V] [NonAssocSemiring R] :
    (componentIndicator G F : Matrix V (Component G F) R) * (componentIndicator G F)ᵀ =
      connMatrix G F := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (componentOf G F i)]
  · simp [componentIndicator, connMatrix, eq_comm]
  · intro B hB
    simp [componentIndicator, Ne.symm hB]

section Polynomial

variable [Fintype V] [DecidableEq V] [CommRing R]

/-- The contribution of a single partition, expressed using vertex indices. -/
def partitionDet (A : Matrix V V R) : R := (1 + A * connMatrix G F).det

/-- Compress a vertex-indexed matrix to the connectivity blocks. -/
def componentCompression (A : Matrix V V R) : Matrix (Component G F) (Component G F) R :=
  (componentIndicator G F : Matrix V (Component G F) R)ᵀ * A * componentIndicator G F

/-- The fixed-size determinant equals the determinant on the component quotient. -/
theorem partitionDet_eq_component (A : Matrix V V R) :
    partitionDet G F A =
      (1 + componentCompression G F A).det := by
  classical
  rw [partitionDet, componentCompression, ← componentIndicator_mul_transpose G F,
    ← Matrix.mul_assoc,
    Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]

/-- Matrix forest polynomial on the subsets of a specified set of available labels. -/
def forestPolynomial (L : Finset E) (w : E → R) (A : Matrix V V R) : R :=
  ∑ F ∈ L.powerset.filter (IsForest G), (∏ e ∈ F, w e) * partitionDet G F A

/-- Expanding the fixed-size forest polynomial into its component-indexed form. -/
theorem forestPolynomial_eq_components (L : Finset E) (w : E → R) (A : Matrix V V R) :
    forestPolynomial G L w A =
      ∑ F ∈ L.powerset.filter (IsForest G),
        (∏ e ∈ F, w e) * (1 + componentCompression G F A).det := by
  simp only [forestPolynomial, partitionDet_eq_component]

@[simp] theorem partitionDet_zero : partitionDet G F (0 : Matrix V V R) = 1 := by
  simp [partitionDet]

@[simp] theorem forestPolynomial_zero (L : Finset E) (w : E → R) :
    forestPolynomial G L w (0 : Matrix V V R) =
      ∑ F ∈ L.powerset.filter (IsForest G), ∏ e ∈ F, w e := by
  simp [forestPolynomial]

end Polynomial

end ForestCorrelations

end
