module

public import ForestCorrelations.Matrix.Forest
public import Mathlib.Logic.Equiv.Option

/-!
# Connectivity blocks under a labelled insertion

When the two ends of the inserted edge lie in different components, the new
component type is the old component type with one of those two indices removed.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Matrix

namespace ForestCorrelations

universe u v r

variable {V : Type u} {E : Type v} (G : Network V E) (F : Finset E) (e : E)

/-- The component indices left after merging the target's block into the source's block. -/
def MergedComponent := {C : Component G F // C ≠ componentOf G F (G.dst e)}

instance [Finite V] : Finite (MergedComponent G F e) := by
  unfold MergedComponent
  infer_instance

instance [Finite V] : Fintype (MergedComponent G F e) := Fintype.ofFinite _

/-- Send the old target component to the old source component, leaving all others alone. -/
def mergeComponent (h : ¬ Conn G F (G.src e) (G.dst e)) (C : Component G F) :
    MergedComponent G F e :=
  if hC : C = componentOf G F (G.dst e) then
    ⟨componentOf G F (G.src e), fun hEq => h (componentOf_eq_iff G F |>.mp hEq)⟩
  else ⟨C, hC⟩

@[simp] theorem mergeComponent_dst (h : ¬ Conn G F (G.src e) (G.dst e)) :
    (mergeComponent G F e h (componentOf G F (G.dst e))).1 = componentOf G F (G.src e) := by
  simp [mergeComponent]

@[simp] theorem mergeComponent_of_ne (h : ¬ Conn G F (G.src e) (G.dst e))
    {C : Component G F} (hC : C ≠ componentOf G F (G.dst e)) :
    (mergeComponent G F e h C).1 = C := by
  simp [mergeComponent, hC]

/-- Two old blocks have the same merged image exactly in the three possible cases. -/
theorem mergeComponent_eq_iff (h : ¬ Conn G F (G.src e) (G.dst e)) (C D : Component G F) :
    mergeComponent G F e h C = mergeComponent G F e h D ↔
    C = D ∨ (C = componentOf G F (G.src e) ∧ componentOf G F (G.dst e) = D) ∨
      (C = componentOf G F (G.dst e) ∧ componentOf G F (G.src e) = D) := by
  have hsd : componentOf G F (G.src e) ≠ componentOf G F (G.dst e) :=
    fun hEq => h ((componentOf_eq_iff G F).mp hEq)
  have heq : mergeComponent G F e h C = mergeComponent G F e h D ↔
      (mergeComponent G F e h C).1 = (mergeComponent G F e h D).1 :=
    ⟨congrArg (fun B : MergedComponent G F e => B.1), Subtype.ext⟩
  rw [heq]
  by_cases hC : C = componentOf G F (G.dst e) <;>
    by_cases hD : D = componentOf G F (G.dst e)
  · subst C; subst D
    simp
  · subst C
    simp [hD, Ne.symm hD, Ne.symm hsd]
  · subst D
    simp [hC, hsd]
  · simp [hC, Ne.symm hD, hD]

/-- The merged class map has precisely the connectivity relation after insertion as its kernel. -/
theorem mergeComponent_componentOf_eq_iff (h : ¬ Conn G F (G.src e) (G.dst e)) (i j : V) :
    mergeComponent G F e h (componentOf G F i) =
      mergeComponent G F e h (componentOf G F j) ↔ Conn G (insert e F) i j := by
  rw [mergeComponent_eq_iff, conn_insert]
  simp only [componentOf_eq_iff, InsertionConn]

/-- A new component determines a unique surviving old component index. -/
def componentAfterInsert (h : ¬ Conn G F (G.src e) (G.dst e)) :
    Component G (insert e F) → MergedComponent G F e :=
  Quotient.lift (fun i => mergeComponent G F e h (componentOf G F i))
    fun i j hij => (mergeComponent_componentOf_eq_iff G F e h i j).mpr hij

@[simp] theorem componentAfterInsert_componentOf (h : ¬ Conn G F (G.src e) (G.dst e)) (i : V) :
    componentAfterInsert G F e h (componentOf G (insert e F) i) =
      mergeComponent G F e h (componentOf G F i) := rfl

/-- The new component type and the merged old index type are equivalent. -/
def componentAfterInsertEquiv (h : ¬ Conn G F (G.src e) (G.dst e)) :
    Component G (insert e F) ≃ MergedComponent G F e := by
  refine Equiv.ofBijective (componentAfterInsert G F e h) ⟨?_, ?_⟩
  · intro C D
    obtain ⟨i, rfl⟩ := componentOf_surjective G (insert e F) C
    obtain ⟨j, rfl⟩ := componentOf_surjective G (insert e F) D
    simp only [componentAfterInsert_componentOf, mergeComponent_componentOf_eq_iff,
      componentOf_eq_iff, imp_self]
  · intro C
    obtain ⟨i, hi⟩ := componentOf_surjective G F C.1
    refine ⟨componentOf G (insert e F) i, Subtype.ext ?_⟩
    rw [componentAfterInsert_componentOf, mergeComponent_of_ne]
    · exact hi
    · rw [hi]; exact C.2

@[simp] theorem componentAfterInsertEquiv_componentOf
    (h : ¬ Conn G F (G.src e) (G.dst e)) (i : V) :
    componentAfterInsertEquiv G F e h (componentOf G (insert e F) i) =
      mergeComponent G F e h (componentOf G F i) := rfl

variable {R : Type r} [NonAssocSemiring R]

/-- The matrix taking a surviving component to the sum of its old columns. -/
def mergeIndicator (h : ¬ Conn G F (G.src e) (G.dst e)) :
    Matrix (Component G F) (MergedComponent G F e) R :=
  Matrix.of fun C D => if mergeComponent G F e h C = D then 1 else 0

/-- Multiplying the old incidence matrix by the merger matrix gives the reindexed new incidence matrix. -/
theorem componentIndicator_mul_mergeIndicator [Finite V]
    (h : ¬ Conn G F (G.src e) (G.dst e)) :
    (componentIndicator G F : Matrix V (Component G F) R) * mergeIndicator G F e h =
      (componentIndicator G (insert e F) : Matrix V (Component G (insert e F)) R).submatrix
        id (componentAfterInsertEquiv G F e h).symm := by
  classical
  ext i D
  rw [Matrix.mul_apply, Fintype.sum_eq_single (componentOf G F i)]
  · simp only [componentIndicator, mergeIndicator, Matrix.of_apply, ↓reduceIte, one_mul,
      submatrix_apply, id_eq, ← Equiv.apply_eq_iff_eq (componentAfterInsertEquiv G F e h),
      componentAfterInsertEquiv_componentOf, Equiv.apply_symm_apply]
  · intro C hC
    simp [componentIndicator, Ne.symm hC]

section Compression

variable {S : Type r} [CommRing S]

/-- The survivor is the block of the source of the inserted edge. -/
def mergeSurvivor (h : ¬ Conn G F (G.src e) (G.dst e)) : MergedComponent G F e :=
  ⟨componentOf G F (G.src e), fun hEq => h ((componentOf_eq_iff G F).mp hEq)⟩

theorem mergeSurvivor_val (h : ¬ Conn G F (G.src e) (G.dst e)) :
    (mergeSurvivor G F e h).1 = componentOf G F (G.src e) := rfl

@[simp] theorem mergeComponent_dst_eq_survivor (h : ¬ Conn G F (G.src e) (G.dst e)) :
    mergeComponent G F e h (componentOf G F (G.dst e)) = mergeSurvivor G F e h :=
  Subtype.ext (mergeComponent_dst G F e h)

/-- An old component is sent to itself, or from the removed target to the survivor. -/
theorem mergeIndicator_apply
    (h : ¬ Conn G F (G.src e) (G.dst e)) (C : Component G F) (D : MergedComponent G F e) :
    (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) R) C D =
      (if C = D.1 then 1 else 0) +
        if C = componentOf G F (G.dst e) ∧ D = mergeSurvivor G F e h then 1 else 0 := by
  classical
  by_cases hC : C = componentOf G F (G.dst e)
  · subst C
    simp [mergeIndicator, Ne.symm D.2, eq_comm]
  · have heq : mergeComponent G F e h C = D ↔ C = D.1 := by
      have hval := mergeComponent_of_ne G F e h hC
      exact ⟨fun hEq => hval.symm.trans (congrArg (fun B : MergedComponent G F e => B.1) hEq),
        fun hEq => Subtype.ext (hval.trans hEq)⟩
    simp [mergeIndicator, heq, hC]

/-- The component indices other than the two ends of the merge. -/
def ResidualComponent (h : ¬ Conn G F (G.src e) (G.dst e)) :=
  {C : MergedComponent G F e // C ≠ mergeSurvivor G F e h}

instance [Finite V] (h : ¬ Conn G F (G.src e) (G.dst e)) : Finite (ResidualComponent G F e h) := by
  unfold ResidualComponent
  infer_instance

instance [Finite V] (h : ¬ Conn G F (G.src e) (G.dst e)) : Fintype (ResidualComponent G F e h) :=
  Fintype.ofFinite _

/-- Put a distinguished index before the subtype of all other indices. -/
def splitIndex {X : Type u} (a : X) : Unit ⊕ {i : X // i ≠ a} ≃ X :=
  ((Equiv.sumCongr (Equiv.ofUnique Unit PUnit.{1}) (Equiv.refl _)).trans (Equiv.sumComm _ _)).trans
    (Equiv.subtypeNeSumPUnit a)

/-- The surviving blocks, with the merged block distinguished. -/
def survivingBlockEquiv (h : ¬ Conn G F (G.src e) (G.dst e)) :
    Unit ⊕ ResidualComponent G F e h ≃ MergedComponent G F e :=
  splitIndex (mergeSurvivor G F e h)

@[simp] theorem survivingBlockEquiv_inl (h : ¬ Conn G F (G.src e) (G.dst e)) :
    survivingBlockEquiv G F e h (Sum.inl ()) = mergeSurvivor G F e h := rfl

@[simp] theorem survivingBlockEquiv_inr (h : ¬ Conn G F (G.src e) (G.dst e))
    (C : ResidualComponent G F e h) : survivingBlockEquiv G F e h (Sum.inr C) = C.1 := rfl

/-- Old block order compatible with the two-block determinant calculation. The target comes first. -/
def originalBlockEquiv (h : ¬ Conn G F (G.src e) (G.dst e)) :
    Unit ⊕ (Unit ⊕ ResidualComponent G F e h) ≃ Component G F :=
  (Equiv.sumCongr (Equiv.refl _) (survivingBlockEquiv G F e h)).trans
    (splitIndex (componentOf G F (G.dst e)))

@[simp] theorem originalBlockEquiv_inl (h : ¬ Conn G F (G.src e) (G.dst e)) :
    originalBlockEquiv G F e h (Sum.inl ()) = componentOf G F (G.dst e) := rfl

@[simp] theorem originalBlockEquiv_inr_inl (h : ¬ Conn G F (G.src e) (G.dst e)) :
    originalBlockEquiv G F e h (Sum.inr (Sum.inl ())) = componentOf G F (G.src e) := rfl

@[simp] theorem originalBlockEquiv_inr_inr (h : ¬ Conn G F (G.src e) (G.dst e))
    (C : ResidualComponent G F e h) :
    originalBlockEquiv G F e h (Sum.inr (Sum.inr C)) = C.1.1 := rfl

variable [Fintype V]

/-- Right multiplication by the merger matrix retains the unmerged columns and
adds the deleted column to the surviving column. -/
theorem mul_mergeIndicator_apply {I : Type*} (h : ¬ Conn G F (G.src e) (G.dst e))
    (M : Matrix I (Component G F) S) (i : I) (D : MergedComponent G F e) :
    (M * (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S)) i D =
      M i D.1 +
      if D = mergeSurvivor G F e h then M i (componentOf G F (G.dst e)) else 0 := by
  classical
  by_cases hD : D = mergeSurvivor G F e h <;>
    simp [Matrix.mul_apply, mergeIndicator_apply, hD, mul_add, mul_ite, Finset.sum_add_distrib]

/-- Left multiplication by the transpose of the merger matrix combines rows in
the same manner as right multiplication combines columns. -/
theorem mergeIndicator_transpose_mul_apply {I : Type*}
    (h : ¬ Conn G F (G.src e) (G.dst e))
    (M : Matrix (Component G F) I S) (B : MergedComponent G F e) (i : I) :
    ((mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S)ᵀ * M) B i =
      M B.1 i + if B = mergeSurvivor G F e h then M (componentOf G F (G.dst e)) i else 0 := by
  classical
  by_cases hB : B = mergeSurvivor G F e h <;>
    simp [Matrix.mul_apply, mergeIndicator_apply, hB, add_mul, ite_mul, Finset.sum_add_distrib]

/-- The extra diagonal unit comes from the two old components with the same merged image. -/
theorem mergeIndicator_transpose_mul (h : ¬ Conn G F (G.src e) (G.dst e)) :
    let J := (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S)
    Jᵀ * J = 1 + Matrix.single (mergeSurvivor G F e h) (mergeSurvivor G F e h) 1 := by
  classical
  dsimp only
  ext B D
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  simp only [Matrix.transpose_apply]
  by_cases hBD : B = D
  · subst D
    have hs (C) :
        (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S) C B *
          mergeIndicator G F e h C B = mergeIndicator G F e h C B := by
      simp only [mergeIndicator, Matrix.of_apply]
      split_ifs <;> simp
    simp_rw [hs, mergeIndicator_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    by_cases hB : B = mergeSurvivor G F e h
    · simp [hB]
    · simp [hB, Ne.symm hB]
  · have hs (C) :
        (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S) C B *
          mergeIndicator G F e h C D = 0 := by
      simp only [mergeIndicator, Matrix.of_apply]
      split_ifs with hB hD
      · exact (hBD (hB.symm.trans hD)).elim
      all_goals simp
    simp_rw [hs, Finset.sum_const_zero]
    by_cases hB : B = mergeSurvivor G F e h
    · have hD : D ≠ mergeSurvivor G F e h := fun hD => hBD (hB.trans hD.symm)
      have hND : mergeSurvivor G F e h ≠ D := Ne.symm hD
      simp [hB, hND]
    · have hNB : mergeSurvivor G F e h ≠ B := Ne.symm hB
      simp [hBD, hNB]

/-- The new compression, with the surviving old indices, is the old compression
with the two affected rows and columns combined. -/
theorem componentCompression_insert_reindex (h : ¬ Conn G F (G.src e) (G.dst e))
    (A : Matrix V V S) :
    (componentCompression G (insert e F) A).submatrix
        (componentAfterInsertEquiv G F e h).symm (componentAfterInsertEquiv G F e h).symm =
      (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S)ᵀ *
        componentCompression G F A * mergeIndicator G F e h := by
  let k := (componentAfterInsertEquiv G F e h).symm
  let U := (componentIndicator G F : Matrix V (Component G F) S)
  let U' := (componentIndicator G (insert e F) : Matrix V (Component G (insert e F)) S)
  let J := (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S)
  have hU : U * J = U'.submatrix id k := componentIndicator_mul_mergeIndicator G F e h
  change (U'ᵀ * A * U').submatrix k k = Jᵀ * (Uᵀ * A * U) * J
  rw [Matrix.submatrix_mul _ _ k id k Function.bijective_id,
    Matrix.submatrix_mul _ _ k id id Function.bijective_id,
    ← Matrix.transpose_submatrix, ← hU, Matrix.transpose_mul]
  simp only [Matrix.submatrix_id_id, Matrix.mul_assoc]

/-- The partition determinant after insertion, expressed on the surviving old indices. -/
theorem partitionDet_insert_eq_merge [DecidableEq V]
    (h : ¬ Conn G F (G.src e) (G.dst e)) (A : Matrix V V S) :
    partitionDet G (insert e F) A =
      ((1 : Matrix (MergedComponent G F e) (MergedComponent G F e) S) +
        (mergeIndicator G F e h : Matrix (Component G F) (MergedComponent G F e) S)ᵀ *
          componentCompression G F A * mergeIndicator G F e h).det := by
  classical
  let k := (componentAfterInsertEquiv G F e h).symm
  rw [partitionDet_eq_component, ← Matrix.det_submatrix_equiv_self k, Matrix.submatrix_add]
  change ((1 : Matrix (Component G (insert e F)) (Component G (insert e F)) S).submatrix k k +
    (componentCompression G (insert e F) A).submatrix k k).det = _
  rw [Matrix.submatrix_one_equiv k, componentCompression_insert_reindex G F e h]

end Compression

end ForestCorrelations

end
