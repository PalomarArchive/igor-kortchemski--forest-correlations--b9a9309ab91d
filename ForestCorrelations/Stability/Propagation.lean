module

public import ForestCorrelations.Stability.Operators
public import ForestCorrelations.Matrix.Forest
public import ForestCorrelations.Pilots

@[expose] public section

noncomputable section
open scoped Classical
open Matrix

namespace ForestCorrelations.Stability

open Operators

universe u v
variable {V : Type u} {E : Type v}

/-- Apply the diagonal stability operators for a list of labels. -/
def applyEdgeOperators (G : Network V E) (w : E → ℝ) (edges : List E)
    (f : (V → ℂ) → ℂ) : (V → ℂ) → ℂ :=
  edges.foldr (fun e => elementaryOperator (w e) (G.src e) (G.dst e)) f

/-- Applying the label operators preserves separate affineness and
nonvanishing throughout the shifted domain. -/
theorem applyEdgeOperators_stable [Fintype V] (G : Network V E) (w : E → ℝ)
    (edges : List E) {f : (V → ℂ) → ℂ} (h : V → ℝ)
    (hweights : ∀ e ∈ edges, 0 ≤ w e)
    (haffine : SeparatelyAffine f)
    (hstable : ∀ z, (∀ i, h i < (z i).im) → f z ≠ 0) :
    SeparatelyAffine (applyEdgeOperators G w edges f) ∧
      (∀ z, (∀ i, h i < (z i).im) → applyEdgeOperators G w edges f z ≠ 0) := by
  induction edges with
  | nil => exact ⟨haffine, hstable⟩
  | cons e edges ih =>
    obtain ⟨hAffine', hStable'⟩ := ih (fun g hg => hweights g (List.mem_cons_of_mem _ hg))
    refine ⟨separatelyAffine_elementaryOperator hAffine' _ _ _, ?_⟩
    intro z hz
    exact elementaryOperator_nonzero hAffine' hStable' (G.loopless e)
      (hweights e List.mem_cons_self) hz

private theorem diag_update_direction [DecidableEq V]
    (A : Matrix V V ℂ) (z : V → ℂ) (i : V) (t : ℂ) :
    A + Matrix.diagonal (Function.update z i t) =
      (A + Matrix.diagonal (Function.update z i 0)) +
        t • Matrix.vecMulVec (Pi.single i (1 : ℂ)) (Pi.single i 1) := by
  classical
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [Matrix.vecMulVec]
    · simp [Matrix.vecMulVec, Matrix.diagonal, Ne.symm hk, hk]
  · by_cases hjk : j = k
    · subst k
      simp [Matrix.vecMulVec, hj]
    · simp [Matrix.vecMulVec, Matrix.diagonal, hjk, hj]

/-- A determinant whose only variable entries are diagonal is separately affine. -/
theorem det_add_diagonal_separatelyAffine [Fintype V]
    (A : Matrix V V ℂ) : SeparatelyAffine (fun z => (A + Matrix.diagonal z).det) := by
  classical
  intro z i t
  dsimp only
  rw [diag_update_direction A z i t, diag_update_direction A z i 1, one_smul]
  exact det_rank_one_affine (A + Matrix.diagonal (Function.update z i 0))
    (Pi.single i (1 : ℂ)) (Pi.single i 1) t

/-- Once the forest polynomial is expressed by the label operators, its
stability is a consequence of the shifted determinant domain. -/
theorem stable_of_operator_formula [Fintype V]
    (G : Network V E) (w : E → ℝ) (edges : List E) (L : Finset E)
    (A B : Matrix V V ℂ) (h : V → ℝ) (hnegative : ∀ i, h i < 0)
    (hweights : ∀ e ∈ edges, 0 ≤ w e)
    (hbase : ∀ z, (∀ i, h i < (z i).im) → (B + Matrix.diagonal z).det ≠ 0)
    (hoperator : forestPolynomial G L (fun e => (w e : ℂ)) A =
      applyEdgeOperators G w edges (fun z => (B + Matrix.diagonal z).det) (fun _ => 1)) :
    forestPolynomial G L (fun e => (w e : ℂ)) A ≠ 0 := by
  rw [hoperator]
  exact (applyEdgeOperators_stable G w edges h hweights
    (det_add_diagonal_separatelyAffine B) hbase).2 (fun _ => 1) (by simpa using hnegative)

end ForestCorrelations.Stability
