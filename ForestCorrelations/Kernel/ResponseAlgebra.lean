module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar response and vertex-removal algebra

This file isolates the real differentiation and positive-semidefinite matrix
algebra used in the response proposition.  All derivatives are at zero, so
these lemmas can be applied after translating a one-coordinate load family.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Matrix

namespace ForestCorrelations.Kernel.ResponseAlgebra

universe u

variable {V : Type u}

/-- The matrix quotient `M = S / ρ` for a scalar denominator family. -/
def responseQuotient (ρ : ℝ → ℝ) (S : ℝ → Matrix V V ℝ) : ℝ → Matrix V V ℝ :=
  fun t i j ↦ S t i j / ρ t

/-- If `S_uv` is constant in the coordinate and `ρ' = ρ * M_uu`, then the
negative derivative of `M_uv` is `M_uu * M_uv`. -/
theorem hasDerivAt_neg_responseQuotient {ρ : ℝ → ℝ} {S : ℝ → Matrix V V ℝ}
    (u v : V) (hρ0 : ρ 0 ≠ 0)
    (hρ : HasDerivAt ρ (ρ 0 * responseQuotient ρ S 0 u u) 0)
    (hS : HasDerivAt (fun t ↦ S t u v) 0 0) :
    HasDerivAt (fun t ↦ -responseQuotient ρ S t u v)
      (responseQuotient ρ S 0 u u * responseQuotient ρ S 0 u v) 0 := by
  have h := hS.fun_div hρ hρ0
  have hdiv : HasDerivAt (fun t ↦ responseQuotient ρ S t u v)
      (-responseQuotient ρ S 0 u u * responseQuotient ρ S 0 u v) 0 := by
    convert h using 1
    · rfl
    · change -(S 0 u u / ρ 0) * (S 0 u v / ρ 0) =
        (0 * ρ 0 - S 0 u v * (ρ 0 * (S 0 u u / ρ 0))) / ρ 0 ^ 2
      field_simp
      ring
  change HasDerivAt (-fun t ↦ responseQuotient ρ S t u v)
    (responseQuotient ρ S 0 u u * responseQuotient ρ S 0 u v) 0
  simpa only [neg_mul, neg_neg] using hdiv.neg

/-- The diagonal specialization of the quotient derivative formula. -/
theorem hasDerivAt_neg_responseQuotient_diagonal {ρ : ℝ → ℝ} {S : ℝ → Matrix V V ℝ}
    (u : V) (hρ0 : ρ 0 ≠ 0)
    (hρ : HasDerivAt ρ (ρ 0 * responseQuotient ρ S 0 u u) 0)
    (hS : HasDerivAt (fun t ↦ S t u u) 0 0) :
    HasDerivAt (fun t ↦ -responseQuotient ρ S t u u)
      (responseQuotient ρ S 0 u u ^ 2) 0 := by
  simpa only [pow_two] using hasDerivAt_neg_responseQuotient u u hρ0 hρ hS

/-- A two-by-two principal minor of a real positive-semidefinite matrix gives
Cauchy--Schwarz for its entries. -/
theorem offDiagonal_sq_le_of_posSemidef {K : Matrix V V ℝ} (hK : K.PosSemidef)
    (u v : V) : K u v ^ 2 ≤ K u u * K v v := by
  have hdet := (hK.submatrix (![u, v] : Fin 2 → V)).det_nonneg
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdet
  have huv : K v u = K u v := hK.isHermitian.isSymm.apply u v
  rw [huv] at hdet
  nlinarith

/-- If `K_uu = a²`, `K_uv = a*b`, and `a > 0`, positive semidefiniteness
implies `K_vv ≥ b²`. -/
theorem diagonal_ge_sq_of_posSemidef {K : Matrix V V ℝ} (hK : K.PosSemidef)
    (u v : V) {a b : ℝ} (ha : 0 < a) (hKuu : K u u = a ^ 2) (hKuv : K u v = a * b) :
    b ^ 2 ≤ K v v := by
  have hdet := offDiagonal_sq_le_of_posSemidef hK u v
  rw [hKuu, hKuv] at hdet
  apply le_of_mul_le_mul_left (a0 := sq_pos_of_pos ha)
  simpa only [mul_pow] using hdet

/-- Differentiation commutes with a finite weighted sum of smaller-graph
entries. -/
theorem hasDerivAt_weightedSum {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (N : ι → ℝ → ℝ) (d : ι → ℝ) (hN : ∀ i, HasDerivAt (N i) (d i) 0) :
    HasDerivAt (fun t ↦ ∑ i, w i * N i t) (∑ i, w i * d i) 0 := by
  exact HasDerivAt.fun_sum fun i _ ↦ (hN i).const_mul (w i)

/-- Nonnegative smaller entries and weights give a nonnegative weighted sum. -/
theorem weightedSum_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} {N : ι → ℝ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hN : ∀ i, 0 ≤ N i 0) : 0 ≤ ∑ i, w i * N i 0 := by
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hN i)

/-- Nonpositive smaller-entry derivatives and nonnegative weights give a
nonpositive derivative of the weighted sum. -/
theorem weightedSum_deriv_nonpos {ι : Type*} [Fintype ι] {w d : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, d i ≤ 0) : (∑ i, w i * d i) ≤ 0 := by
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw i) (hd i)

/-- One strictly negative weighted derivative makes the whole weighted-sum
derivative strictly negative. -/
theorem weightedSum_deriv_neg_of_exists {ι : Type*} [Fintype ι] {w d : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, d i ≤ 0) {i : ι}
    (hwi : 0 < w i) (hdi : d i < 0) : (∑ j, w j * d j) < 0 := by
  have hpos : 0 < ∑ j, -(w j * d j) := by
    apply Finset.sum_pos'
    · intro j _
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw j) (hd j))
    · exact ⟨i, Finset.mem_univ i, neg_pos.mpr (mul_neg_of_pos_of_neg hwi hdi)⟩
  have hneg : 0 < -(∑ j, w j * d j) := by
    simpa only [Finset.sum_neg_distrib] using hpos
  exact neg_pos.mp hneg

/-- Product rule for the vertex-removal recursion `M_vw = M_vv * A`. -/
theorem hasDerivAt_vertexRemoval {D A : ℝ → ℝ} {D' A' : ℝ}
    (hD : HasDerivAt D D' 0) (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun t ↦ D t * A t) (D' * A 0 + D 0 * A') 0 := by
  change HasDerivAt (D * A) (D' * A 0 + D 0 * A') 0
  exact hD.mul hA

/-- Product rule for a positive diagonal factor times a weighted sum of
smaller-graph entries. -/
theorem hasDerivAt_vertexRemoval_weightedSum {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ} {D' : ℝ} (w : ι → ℝ) (N : ι → ℝ → ℝ) (d : ι → ℝ)
    (hD : HasDerivAt D D' 0) (hN : ∀ i, HasDerivAt (N i) (d i) 0) :
    HasDerivAt (fun t ↦ D t * ∑ i, w i * N i t)
      (D' * (∑ i, w i * N i 0) + D 0 * ∑ i, w i * d i) 0 := by
  exact hasDerivAt_vertexRemoval hD (hasDerivAt_weightedSum w N d hN)

/-- The negative derivative of the vertex-removal product is nonnegative. -/
theorem vertexRemoval_response_nonneg {D A : ℝ → ℝ} {D' A' : ℝ}
    (hD0 : 0 < D 0) (hA0 : 0 ≤ A 0) (hD' : D' ≤ 0) (hA' : A' ≤ 0) :
    0 ≤ -(D' * A 0 + D 0 * A') := by
  have h₁ : D' * A 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD' hA0
  have h₂ : D 0 * A' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD0.le hA'
  linarith

/-- Strict positivity of the negative derivative from a decreasing positive
sum factor and a strictly decreasing diagonal factor. -/
theorem vertexRemoval_response_pos {D A : ℝ → ℝ} {D' A' : ℝ}
    (hD0 : 0 < D 0) (hA0 : 0 < A 0) (hD' : D' < 0) (hA' : A' ≤ 0) :
    0 < -(D' * A 0 + D 0 * A') := by
  have h₁ : D' * A 0 < 0 := mul_neg_of_neg_of_pos hD' hA0
  have h₂ : D 0 * A' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD0.le hA'
  linarith

/-- Strict positivity can alternatively come from a strictly decreasing
weighted-sum factor. -/
theorem vertexRemoval_response_pos_of_sum {D A : ℝ → ℝ} {D' A' : ℝ}
    (hD0 : 0 < D 0) (hA0 : 0 ≤ A 0) (hD' : D' ≤ 0) (hA' : A' < 0) :
    0 < -(D' * A 0 + D 0 * A') := by
  have h₁ : D' * A 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD' hA0
  have h₂ : D 0 * A' < 0 := mul_neg_of_pos_of_neg hD0 hA'
  linarith

/-- Weak off-diagonal response sign for the weighted vertex-removal recursion. -/
theorem vertexRemoval_weightedSum_response_nonneg {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ} {D' : ℝ} {w : ι → ℝ} {N : ι → ℝ → ℝ} {d : ι → ℝ}
    (hD0 : 0 < D 0) (hw : ∀ i, 0 ≤ w i) (hN0 : ∀ i, 0 ≤ N i 0)
    (hD' : D' ≤ 0) (hd : ∀ i, d i ≤ 0) :
    0 ≤ -(D' * (∑ i, w i * N i 0) + D 0 * ∑ i, w i * d i) := by
  exact vertexRemoval_response_nonneg (A := fun t ↦ ∑ i, w i * N i t)
    (A' := ∑ i, w i * d i) hD0 (weightedSum_nonneg hw hN0) hD'
    (weightedSum_deriv_nonpos hw hd)

/-- Strict off-diagonal response sign from a positive weighted sum and a
strictly decreasing diagonal factor. -/
theorem vertexRemoval_weightedSum_response_pos {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ} {D' : ℝ} {w : ι → ℝ} {N : ι → ℝ → ℝ} {d : ι → ℝ}
    (hD0 : 0 < D 0) (hw : ∀ i, 0 ≤ w i)
    (hsum : 0 < ∑ i, w i * N i 0) (hD' : D' < 0) (hd : ∀ i, d i ≤ 0) :
    0 < -(D' * (∑ i, w i * N i 0) + D 0 * ∑ i, w i * d i) := by
  exact vertexRemoval_response_pos (A := fun t ↦ ∑ i, w i * N i t)
    (A' := ∑ i, w i * d i) hD0 hsum hD' (weightedSum_deriv_nonpos hw hd)

/-- Strict off-diagonal response sign from one strictly decreasing weighted
smaller-graph entry. -/
theorem vertexRemoval_weightedSum_response_pos_of_entry {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ} {D' : ℝ} {w : ι → ℝ} {N : ι → ℝ → ℝ} {d : ι → ℝ}
    (hD0 : 0 < D 0) (hw : ∀ i, 0 ≤ w i) (hN0 : ∀ i, 0 ≤ N i 0)
    (hD' : D' ≤ 0) (hd : ∀ i, d i ≤ 0) {i : ι}
    (hwi : 0 < w i) (hdi : d i < 0) :
    0 < -(D' * (∑ j, w j * N j 0) + D 0 * ∑ j, w j * d j) := by
  exact vertexRemoval_response_pos_of_sum (A := fun t ↦ ∑ i, w i * N i t)
    (A' := ∑ i, w i * d i) hD0 (weightedSum_nonneg hw hN0) hD'
    (weightedSum_deriv_neg_of_exists hw hd hwi hdi)

end ForestCorrelations.Kernel.ResponseAlgebra

end
