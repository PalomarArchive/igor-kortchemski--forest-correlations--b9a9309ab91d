module

public import ForestCorrelations.Matrix.Forest
public import ForestCorrelations.Forest.MassInsertion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite-difference operators and the forest insertion recurrence

The operator in this file is the finite-difference form of the operator in
Lemma 2.1.  The recurrence is conditional only on its action on each fixed
partition determinant; no differentiability or polynomial structure is needed.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Matrix

namespace ForestCorrelations.MatrixFold

universe u v r

variable {V : Type u} {E : Type v} {R : Type r}

section Operators

variable [DecidableEq V] [CommRing R]

/-- The rank-one diagonal direction at a vertex. -/
def diagonalDirection (i : V) : Matrix V V R := Matrix.single i i 1

/-- The rank-one Laplacian direction associated with an ordered pair of ends. -/
def edgeLaplacian (i j : V) : Matrix V V R :=
  Matrix.vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)

/-- Translation of a matrix-valued argument in a fixed direction. -/
def matrixTranslate (X : Matrix V V R) (f : Matrix V V R → R) : Matrix V V R → R :=
  fun A => f (A + X)

/-- The four-term finite difference in the two diagonal directions. -/
def mixedDiagonalDifference (i j : V) (f : Matrix V V R → R) (A : Matrix V V R) : R :=
  f (A + diagonalDirection i + diagonalDirection j) -
    f (A + diagonalDirection i) - f (A + diagonalDirection j) + f A

/-- Translate in the weighted Laplacian direction, then subtract the weighted
mixed diagonal difference at that translate. -/
def edgeOperator (a : R) (i j : V) (f : Matrix V V R → R) (A : Matrix V V R) : R :=
  matrixTranslate (a • edgeLaplacian i j) f A -
    a * matrixTranslate (a • edgeLaplacian i j) (mixedDiagonalDifference i j f) A

/-- The operator associated with a labelled edge of a network. -/
abbrev graphOperator (G : Network V E) (w : E → R) (e : E) :=
  edgeOperator (w e) (G.src e) (G.dst e) (R := R)

@[simp] theorem edgeLaplacian_self (i : V) : edgeLaplacian i i = (0 : Matrix V V R) := by
  simp [edgeLaplacian]

omit [DecidableEq V] in
/-- Adjacent translations add their directions. -/
theorem matrixTranslate_add (X Y : Matrix V V R) (f : Matrix V V R → R) :
    matrixTranslate (X + Y) f = matrixTranslate X (matrixTranslate Y f) := by
  funext A
  simp [matrixTranslate, add_comm, add_left_comm]

omit [DecidableEq V] in
/-- Matrix translations in fixed directions commute. -/
theorem matrixTranslate_comm (X Y : Matrix V V R) (f : Matrix V V R → R) :
    matrixTranslate X (matrixTranslate Y f) = matrixTranslate Y (matrixTranslate X f) := by
  rw [← matrixTranslate_add, ← matrixTranslate_add, add_comm]

/-- A fixed translation commutes with every mixed diagonal difference. -/
theorem matrixTranslate_mixedDiagonalDifference (X : Matrix V V R) (i j : V)
    (f : Matrix V V R → R) :
    matrixTranslate X (mixedDiagonalDifference i j f) =
      mixedDiagonalDifference i j (matrixTranslate X f) := by
  funext A
  simp [matrixTranslate, mixedDiagonalDifference, add_assoc, add_comm]

/-- The edge operator is linear over arbitrary finite weighted sums. -/
theorem edgeOperator_sum {ι : Type*} (a : R) (i j : V) (s : Finset ι)
    (c : ι → R) (f : ι → Matrix V V R → R) (A : Matrix V V R) :
    edgeOperator a i j (fun B => ∑ x ∈ s, c x * f x B) A =
      ∑ x ∈ s, c x * edgeOperator a i j (f x) A := by
  classical
  simp only [edgeOperator, matrixTranslate, mixedDiagonalDifference,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

end Operators

section Recurrence

variable [Fintype V] [DecidableEq V] [CommRing R]
variable (G : Network V E) (w : E → R)

/-- Sum over all subsets, keeping only the forest terms. -/
theorem forestPolynomial_eq_sum (L : Finset E) (A : Matrix V V R) :
    forestPolynomial G L w A =
      ∑ F ∈ L.powerset, if IsForest G F then
        (∏ e ∈ F, w e) * partitionDet G F A else 0 := by
  simp only [forestPolynomial, Finset.sum_filter]

/-- A weighted-sum form convenient for applying a linear operator. -/
theorem forestPolynomial_eq_weighted_sum (L : Finset E) (A : Matrix V V R) :
    forestPolynomial G L w A =
      ∑ F ∈ L.powerset, (if IsForest G F then ∏ e ∈ F, w e else 0) *
        partitionDet G F A := by
  rw [forestPolynomial_eq_sum]
  apply Finset.sum_congr rfl
  intro F hF
  split_ifs <;> simp

/-- The purely combinatorial part of insertion into the forest polynomial. -/
theorem forestPolynomial_insert_expand (L : Finset E) (e : E) (he : e ∉ L)
    (A : Matrix V V R) :
    forestPolynomial G (insert e L) w A = forestPolynomial G L w A + w e *
      ∑ F ∈ L.powerset, if IsForest G F ∧ ¬ Conn G F (G.src e) (G.dst e) then
        (∏ f ∈ F, w f) * partitionDet G (insert e F) A else 0 := by
  classical
  have hnot (F : Finset E) (hF : F ∈ L.powerset) : e ∉ F :=
    fun hm => he ((Finset.mem_powerset.mp hF) hm)
  have disjoint : Disjoint L.powerset (L.powerset.image (insert e)) := by
    refine Finset.disjoint_left.mpr ?_
    intro F hF hFi
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hFi
    exact hnot _ hF (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (insert e : Finset E → Finset E) L.powerset := by
    intro F hF J hJ h
    simpa only [Finset.erase_insert (hnot F hF), Finset.erase_insert (hnot J hJ)] using
      congrArg (fun K : Finset E => K.erase e) h
  simp only [forestPolynomial_eq_sum]
  rw [Finset.powerset_insert, Finset.sum_union disjoint, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro F hF
  simp only [isForest_insert_iff G (hnot F hF)]
  split
  · rw [Finset.prod_insert (hnot F hF)]
    ring
  · simp

/-- The fixed-partition determinant identity implies the exact graph-level
insertion recurrence.  Only old forests not containing the new label occur in
the hypothesis. -/
theorem forestPolynomial_insert (L : Finset E) (e : E) (he : e ∉ L)
    (A : Matrix V V R)
    (hdet : ∀ F ∈ L.powerset, e ∉ F → IsForest G F →
      graphOperator G w e (partitionDet G F) A = partitionDet G F A +
        if ¬ Conn G F (G.src e) (G.dst e) then
          w e * partitionDet G (insert e F) A else 0) :
    forestPolynomial G (insert e L) w A =
      graphOperator G w e (forestPolynomial G L w) A := by
  classical
  have hnot (F : Finset E) (hF : F ∈ L.powerset) : e ∉ F :=
    fun hm => he ((Finset.mem_powerset.mp hF) hm)
  rw [forestPolynomial_insert_expand G w L e he A]
  symm
  calc
    graphOperator G w e (forestPolynomial G L w) A =
        ∑ F ∈ L.powerset, (if IsForest G F then ∏ f ∈ F, w f else 0) *
          graphOperator G w e (partitionDet G F) A := by
      change edgeOperator (w e) (G.src e) (G.dst e) (forestPolynomial G L w) A =
        ∑ F ∈ L.powerset, (if IsForest G F then ∏ f ∈ F, w f else 0) *
          edgeOperator (w e) (G.src e) (G.dst e) (partitionDet G F) A
      have hsum : forestPolynomial G L w = fun B =>
          ∑ F ∈ L.powerset, (if IsForest G F then ∏ f ∈ F, w f else 0) *
            partitionDet G F B := by
        funext B
        exact forestPolynomial_eq_weighted_sum G w L B
      rw [hsum]
      exact edgeOperator_sum (w e) (G.src e) (G.dst e) L.powerset _ _ A
    _ = ∑ F ∈ L.powerset, (if IsForest G F then ∏ f ∈ F, w f else 0) *
          (partitionDet G F A + if ¬ Conn G F (G.src e) (G.dst e) then
            w e * partitionDet G (insert e F) A else 0) := by
      apply Finset.sum_congr rfl
      intro F hF
      by_cases hForest : IsForest G F
      · simp only [hForest, ite_true]
        rw [hdet F hF (hnot F hF) hForest]
      · simp [hForest]
    _ = forestPolynomial G L w A + w e *
          ∑ F ∈ L.powerset, if IsForest G F ∧ ¬ Conn G F (G.src e) (G.dst e) then
            (∏ f ∈ F, w f) * partitionDet G (insert e F) A else 0 := by
      rw [forestPolynomial_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro F hF
      by_cases hForest : IsForest G F <;>
        by_cases hsep : ¬ Conn G F (G.src e) (G.dst e) <;>
        simp [hForest, hsep]; ring

end Recurrence

section OrderedComposition

variable [DecidableEq V] [CommRing R]
variable (G : Network V E) (w : E → R)

/-- Compose edge operators from right to left along an ordered label list. -/
def applyEdgeOperators (labels : List E) (f : Matrix V V R → R) : Matrix V V R → R :=
  labels.foldr (fun e g => graphOperator G w e g) f

@[simp] theorem applyEdgeOperators_nil (f : Matrix V V R → R) :
    applyEdgeOperators G w [] f = f := rfl

@[simp] theorem applyEdgeOperators_cons (e : E) (labels : List E)
    (f : Matrix V V R → R) :
    applyEdgeOperators G w (e :: labels) f =
      graphOperator G w e (applyEdgeOperators G w labels f) := rfl

/-- Global composition over any duplicate-free ordered list.  The determinant
identity is required only for a fresh label and an old forest. -/
theorem applyEdgeOperators_toFinset
    [Fintype V] (hdet : ∀ e F, e ∉ F → IsForest G F → ∀ A : Matrix V V R,
      graphOperator G w e (partitionDet G F) A = partitionDet G F A +
        if ¬ Conn G F (G.src e) (G.dst e) then
          w e * partitionDet G (insert e F) A else 0)
    (labels : List E) (hNodup : labels.Nodup) (A : Matrix V V R) :
    applyEdgeOperators G w labels (partitionDet G ∅) A =
      forestPolynomial G labels.toFinset w A := by
  induction labels generalizing A with
  | nil =>
      change partitionDet G ∅ A = forestPolynomial G ∅ w A
      rw [forestPolynomial_eq_sum]
      simp [isForest_empty]
  | cons e labels ih =>
      have he : e ∉ labels.toFinset := by
        simpa using (List.nodup_cons.mp hNodup).1
      rw [applyEdgeOperators_cons]
      change edgeOperator (w e) (G.src e) (G.dst e)
        (applyEdgeOperators G w labels (partitionDet G ∅)) A =
          forestPolynomial G (e :: labels).toFinset w A
      have hrec : applyEdgeOperators G w labels (partitionDet G ∅) =
          forestPolynomial G labels.toFinset w := by
        funext B
        exact ih (List.nodup_cons.mp hNodup).2 B
      rw [hrec, List.toFinset_cons]
      symm
      apply forestPolynomial_insert G w labels.toFinset e he A
      intro F hF heF hForest
      exact hdet e F heF hForest A

end OrderedComposition

end ForestCorrelations.MatrixFold

end
