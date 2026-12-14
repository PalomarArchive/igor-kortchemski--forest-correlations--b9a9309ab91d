module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

namespace ForestCorrelations.Terminal.ResponseMatrix

open scoped Classical BigOperators Matrix

open Matrix

variable {V T : Type*}

/-- The matrix whose columns are the terminal source vectors. -/
def sourceVectors (η : T → V → ℝ) : Matrix V T ℝ := fun v i ↦ η i v

/-- The bilinear compression `(ηᵢ)ᵀ K ηⱼ`. -/
def bilinearCompression [Fintype V] (K : Matrix V V ℝ) (η : T → V → ℝ) :
    Matrix T T ℝ := (sourceVectors η)ᴴ * K * sourceVectors η

/-- The nonnegative diagonal correction in the response matrix. -/
@[expose] noncomputable def diagonalCorrection [Fintype V] (K : Matrix V V ℝ) (η : T → V → ℝ) :
    Matrix T T ℝ := fun i j ↦ if i = j then ∑ v, η i v * K v v else 0

/-- The response matrix indexed by the terminals other than the distinguished terminal. -/
@[expose] noncomputable def responseMatrix [Fintype V] (K : Matrix V V ℝ) (η : T → V → ℝ) : Matrix T T ℝ :=
  bilinearCompression K η + diagonalCorrection K η

@[simp] theorem bilinearCompression_apply [Fintype V] (K : Matrix V V ℝ)
    (η : T → V → ℝ) (i j : T) :
    bilinearCompression K η i j = η i ⬝ᵥ K *ᵥ η j := by
  simp only [bilinearCompression, sourceVectors, Matrix.mul_apply, conjTranspose_apply,
    star_trivial, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem bilinearCompression_posSemidef [Fintype V] [Fintype T] {K : Matrix V V ℝ}
    (hK : K.PosSemidef) (η : T → V → ℝ) : (bilinearCompression K η).PosSemidef := by
  exact hK.conjTranspose_mul_mul_same (sourceVectors η)

theorem diagonalCorrection_posSemidef [Fintype V] {K : Matrix V V ℝ}
    (hK : K.PosSemidef) {η : T → V → ℝ} (hη : ∀ i v, 0 ≤ η i v) :
    (diagonalCorrection K η).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hη i v) hK.diag_nonneg

theorem responseMatrix_posSemidef [Fintype V] [Fintype T] {K : Matrix V V ℝ}
    (hK : K.PosSemidef) {η : T → V → ℝ} (hη : ∀ i v, 0 ≤ η i v) :
    (responseMatrix K η).PosSemidef := by
  exact (bilinearCompression_posSemidef hK η).add (diagonalCorrection_posSemidef hK hη)

theorem bilinearCompression_entry_nonneg [Fintype V] {K : Matrix V V ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {η : T → V → ℝ} (hη : ∀ i v, 0 ≤ η i v) (i j : T) :
    0 ≤ bilinearCompression K η i j := by
  rw [bilinearCompression_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη i k) <|
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hK k l) (hη j l)

theorem diagonalCorrection_entry_nonneg [Fintype V] {K : Matrix V V ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {η : T → V → ℝ} (hη : ∀ i v, 0 ≤ η i v) (i j : T) :
    0 ≤ diagonalCorrection K η i j := by
  by_cases hij : i = j
  · subst j
    simp only [diagonalCorrection, ↓reduceIte]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hη i v) (hK v v)
  · simp [diagonalCorrection, hij]

theorem responseMatrix_entry_nonneg [Fintype V] {K : Matrix V V ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {η : T → V → ℝ} (hη : ∀ i v, 0 ≤ η i v) (i j : T) :
    0 ≤ responseMatrix K η i j := by
  exact add_nonneg (bilinearCompression_entry_nonneg hK hη i j)
    (diagonalCorrection_entry_nonneg hK hη i j)

/-- The contribution of all terminals other than `b` and `c` to row `b`. -/
noncomputable def remainingRowSum [Fintype T] (Q : Matrix T T ℝ) (b c : T) : ℝ :=
  ∑ j ∈ Finset.univ.erase b |>.erase c, Q b j

/-- The corrected two-by-two principal block in equation (3.8). -/
noncomputable def augmentedPrincipalBlock [Fintype T] (Q : Matrix T T ℝ) (b c : T) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![Q b b + remainingRowSum Q b c, Q b c;
     Q c b, Q c c + remainingRowSum Q c b]

theorem augmentedPrincipalBlock_eq [Fintype T] (Q : Matrix T T ℝ) (b c : T) :
    augmentedPrincipalBlock Q b c = Q.submatrix ![b, c] ![b, c] +
      Matrix.diagonal ![remainingRowSum Q b c, remainingRowSum Q c b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [augmentedPrincipalBlock, Matrix.submatrix, Matrix.diagonal]

theorem augmentedPrincipalBlock_posSemidef [Fintype T] {Q : Matrix T T ℝ}
    (hQ : Q.PosSemidef) (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (b c : T) :
    (augmentedPrincipalBlock Q b c).PosSemidef := by
  rw [augmentedPrincipalBlock_eq]
  exact (hQ.submatrix _).add <| Matrix.PosSemidef.diagonal <| by
    intro i
    fin_cases i <;> exact Finset.sum_nonneg fun j _ ↦ hQ_nonneg _ _

theorem secondElementary_nonneg [Fintype T] {Q : Matrix T T ℝ}
    (hQ : Q.PosSemidef) (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (b c : T) :
    0 ≤ (Q b b + remainingRowSum Q b c) * (Q c c + remainingRowSum Q c b) -
      Q b c * Q c b := by
  have hdet := (augmentedPrincipalBlock_posSemidef hQ hQ_nonneg b c).det_nonneg
  simpa [augmentedPrincipalBlock, Matrix.det_fin_two_of] using hdet

/-- The second elementary symmetric function of the three derivatives. -/
def secondElementary (x y z : ℝ) : ℝ := x * y + x * z + y * z

theorem rowSum_eq_add_remaining [Fintype T] (Q : Matrix T T ℝ) {b c : T}
    (hbc : b ≠ c) : (∑ j, Q b j) = Q b b + Q b c + remainingRowSum Q b c := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Q b j) (Finset.mem_univ b)]
  rw [← Finset.add_sum_erase (Finset.univ.erase b) (fun j ↦ Q b j)
    (Finset.mem_erase.mpr ⟨Ne.symm hbc, Finset.mem_univ c⟩)]
  simp only [remainingRowSum]
  ring

/-- This is precisely the determinant identity used to obtain equation (3.8). -/
theorem secondElementary_rowSum_eq_det [Fintype T] {Q : Matrix T T ℝ}
    (hQ : Q.PosSemidef) {b c : T} (hbc : b ≠ c) :
    secondElementary (∑ j, Q b j) (∑ j, Q c j) (-Q b c) =
      (Q b b + remainingRowSum Q b c) * (Q c c + remainingRowSum Q c b) -
        Q b c * Q c b := by
  rw [rowSum_eq_add_remaining Q hbc, rowSum_eq_add_remaining Q (Ne.symm hbc)]
  have hsymm : Q c b = Q b c := hQ.isHermitian.isSymm.apply b c
  rw [hsymm]
  simp only [secondElementary]
  ring

theorem secondElementary_rowSum_nonneg [Fintype T] {Q : Matrix T T ℝ}
    (hQ : Q.PosSemidef) (hQ_nonneg : ∀ i j, 0 ≤ Q i j) {b c : T}
    (hbc : b ≠ c) :
    0 ≤ secondElementary (∑ j, Q b j) (∑ j, Q c j) (-Q b c) := by
  rw [secondElementary_rowSum_eq_det hQ hbc]
  exact secondElementary_nonneg hQ hQ_nonneg b c

theorem secondElementary_rowSum_pos [Fintype T] {Q : Matrix T T ℝ}
    (hQ : Q.PosSemidef) (hQ_nonneg : ∀ i j, 0 ≤ Q i j) {b c : T}
    (hbc : b ≠ c) (hprincipal : 0 < Q b b * Q c c - Q b c * Q c b) :
    0 < secondElementary (∑ j, Q b j) (∑ j, Q c j) (-Q b c) := by
  have hr_b : 0 ≤ remainingRowSum Q b c := Finset.sum_nonneg fun j _ ↦ hQ_nonneg b j
  have hr_c : 0 ≤ remainingRowSum Q c b := Finset.sum_nonneg fun j _ ↦ hQ_nonneg c j
  have hbb : 0 ≤ Q b b := hQ_nonneg b b
  have hcc : 0 ≤ Q c c := hQ_nonneg c c
  have h₁ : 0 ≤ remainingRowSum Q b c * Q c c := mul_nonneg hr_b hcc
  have h₂ : 0 ≤ Q b b * remainingRowSum Q c b := mul_nonneg hbb hr_c
  rw [secondElementary_rowSum_eq_det hQ hbc]
  nlinarith [mul_nonneg hr_b hr_c]

/-- Strict diagonal corrections make the selected principal block positive definite. -/
theorem responseMatrix_principal_posDef [Fintype V] [Fintype T] {K : Matrix V V ℝ}
    (hK : K.PosSemidef) {η : T → V → ℝ} {b c : T} (hbc : b ≠ c)
    (hb : 0 < diagonalCorrection K η b b) (hc : 0 < diagonalCorrection K η c c) :
    ((responseMatrix K η).submatrix ![b, c] ![b, c]).PosDef := by
  have hcomp := (bilinearCompression_posSemidef hK η).submatrix ![b, c]
  have hdiag : (Matrix.diagonal
      ![diagonalCorrection K η b b, diagonalCorrection K η c c]).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact hb
    · exact hc
  have hadd := hdiag.add_posSemidef hcomp
  convert hadd using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [responseMatrix, diagonalCorrection, hbc, Ne.symm hbc, Matrix.submatrix,
      Matrix.diagonal, add_comm]

/-- The sign of the product of the two derivatives in the four-terminal estimate. -/
theorem fourTerminal_product_nonpos [Fintype T] {Q : Matrix T T ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (b c d : T) :
    (∑ j, Q b j) * (-Q c d) ≤ 0 := by
  exact mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun j _ ↦ hQ_nonneg b j)
    (neg_nonpos.mpr (hQ_nonneg c d))

/-- Strictness of the four-terminal product from the `b` diagonal and `cd` off-diagonal entry. -/
theorem fourTerminal_product_neg [Fintype T] {Q : Matrix T T ℝ}
    (hQ_nonneg : ∀ i j, 0 ≤ Q i j) (b c d : T)
    (hbb : 0 < Q b b) (hcd : 0 < Q c d) :
    (∑ j, Q b j) * (-Q c d) < 0 := by
  have hrow : 0 < ∑ j, Q b j := Finset.sum_pos'
    (fun i _ ↦ hQ_nonneg b i) ⟨b, Finset.mem_univ b, hbb⟩
  exact mul_neg_of_pos_of_neg hrow (neg_lt_zero.mpr hcd)

/-- Strict diagonal corrections give the two strict diagonal entries needed in the triple estimate. -/
theorem responseMatrix_secondElementary_pos [Fintype V] [Fintype T] {K : Matrix V V ℝ}
    (hK : K.PosSemidef) (hK_nonneg : ∀ i j, 0 ≤ K i j) {η : T → V → ℝ}
    (hη : ∀ i v, 0 ≤ η i v) {b c : T} (hbc : b ≠ c)
    (hb : 0 < diagonalCorrection K η b b) (hc : 0 < diagonalCorrection K η c c) :
    0 < secondElementary (∑ j, responseMatrix K η b j)
      (∑ j, responseMatrix K η c j) (-responseMatrix K η b c) := by
  have hQ_nonneg := responseMatrix_entry_nonneg hK_nonneg hη
  apply secondElementary_rowSum_pos (responseMatrix_posSemidef hK hη) hQ_nonneg hbc
  have hdet := (responseMatrix_principal_posDef hK hbc hb hc).det_pos
  simpa [Matrix.det_fin_two, Matrix.submatrix] using hdet

end ForestCorrelations.Terminal.ResponseMatrix
