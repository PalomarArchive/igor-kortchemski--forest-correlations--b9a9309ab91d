module

public import ForestCorrelations.Kernel.ResponseRow
public import ForestCorrelations.Terminal.ResponseMatrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped Classical
open Matrix

namespace ForestCorrelations

universe u v k
variable {V : Type u} {E : Type v} {T : Type k} [Fintype V] [DecidableEq V]
variable (G : Network V E)

/-- Bilinear pairing over the finite vertex set. -/
def vertexBilinear (M : V → V → ℝ) (p q : V → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * M x y * q y

omit [Fintype V] in
private theorem hasDerivAt_add_source_coordinate (m q : V → ℝ) (u j : V) :
    HasDerivAt (fun t : ℝ => q j + if j = u then t - m u else 0)
      (if j = u then 1 else 0) (m u) := by
  by_cases hj : j = u
  · subst j
    simpa only [ite_true, one_mul] using
      ((hasDerivAt_id' (m u)).sub_const (m u)).const_add (q u)
  · simpa only [ite_eq_right hj, add_zero] using hasDerivAt_const (m u) (q j)

/-- Derivative of the bilinear source pairing when neither source vector
changes. -/
theorem hasDerivAt_fixed_kernel_pair (L : Finset E) (w : E → ℝ) (m p q : V → ℝ)
    (u : V) (hρ : rho G L w m ≠ 0) :
    HasDerivAt
      (fun t : ℝ => vertexBilinear (forestKernel G L w (Function.update m u t)) p q)
      (-vertexBilinear (kernelResponse G L w m u) p q) (m u) := by
  let K := kernelResponse G L w m u
  have h : HasDerivAt _ (∑ x : V, ∑ y : V, p x * (-K x y) * q y) (m u) :=
    HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      ((hasDerivAt_forestKernel_update G L w m u x y hρ).const_mul (p x)).mul_const (q y)
  exact h.congr_deriv (by
    simp only [vertexBilinear, K, mul_neg, neg_mul, Finset.sum_neg_distrib])

/-- Derivative of the bilinear source pairing when the right source gains
the same coordinate change as the total load. -/
theorem hasDerivAt_varying_kernel_pair (L : Finset E) (w : E → ℝ) (m p q : V → ℝ)
    (u : V) (hρ : rho G L w m ≠ 0) :
    HasDerivAt
      (fun t : ℝ => vertexBilinear (forestKernel G L w (Function.update m u t)) p
        (fun j => q j + if j = u then t - m u else 0))
      ((∑ x, p x * forestKernel G L w m x u) -
        vertexBilinear (kernelResponse G L w m u) p q) (m u) := by
  classical
  let K := kernelResponse G L w m u
  let M := forestKernel G L w m
  have ht (x y : V) : HasDerivAt
      (fun t : ℝ => p x * forestKernel G L w (Function.update m u t) x y *
        (q y + if y = u then t - m u else 0))
      (p x * (-K x y) * q y + if y = u then p x * M x y else 0) (m u) := by
    have h := ((hasDerivAt_forestKernel_update G L w m u x y hρ).const_mul (p x)).mul
      (hasDerivAt_add_source_coordinate m q u y)
    apply h.congr_deriv
    rw [Function.update_eq_self, sub_self]
    by_cases h : y = u <;> simp [h, K, M]
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset V)) fun x _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset V)) fun y _ => ht x y
  apply h.congr_deriv
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_neg, neg_mul, Finset.sum_neg_distrib, vertexBilinear, K, M]
  ring

omit [DecidableEq V] in
/-- Relate the row sum of the terminal response matrix to the remaining
source vectors and the diagonal kernel response. -/
theorem terminal_response_row_erase [Fintype T]
    (K : Matrix V V ℝ) (η : T → V → ℝ) {a i : T} (hia : i ≠ a) :
    ∑ j ∈ (Finset.univ : Finset T).erase a, Terminal.ResponseMatrix.responseMatrix K η i j =
      vertexBilinear K (η i) (fun y => ∑ j ∈ (Finset.univ : Finset T).erase a, η j y) +
        ∑ x, η i x * K x x := by
  classical
  open Terminal.ResponseMatrix in
  simp only [responseMatrix, Matrix.add_apply, bilinearCompression_apply, diagonalCorrection,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true,
    ite_eq_left hia, vertexBilinear, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

/-- For two unchanged distinct source terminals the differentiated pair is
the negative entry of the terminal response matrix. -/
theorem hasDerivAt_spoke_pair_off (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u : V) (η : T → V → ℝ) {i j : T} (hij : i ≠ j) (hρ : rho G L w m ≠ 0) :
    HasDerivAt
      (fun t : ℝ => vertexBilinear (forestKernel G L w (Function.update m u t)) (η i) (η j))
      (-Terminal.ResponseMatrix.responseMatrix (kernelResponse G L w m u) η i j) (m u) := by
  apply (hasDerivAt_fixed_kernel_pair G L w m (η i) (η j) u hρ).congr_deriv
  open Terminal.ResponseMatrix in
  simp only [responseMatrix, Matrix.add_apply, bilinearCompression_apply, diagonalCorrection,
    ite_eq_right hij, add_zero, vertexBilinear, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- For a pair using the changed source, the derivative is the corresponding
row sum over the other terminal sources. -/
theorem hasDerivAt_spoke_pair_row [Fintype T] (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u : V) (η : T → V → ℝ) {a i : T} (hia : i ≠ a)
    (hm : ∀ x, m x = ∑ j, η j x) (hρ : rho G L w m ≠ 0) :
    HasDerivAt
      (fun t : ℝ => vertexBilinear (forestKernel G L w (Function.update m u t)) (η i)
        (fun j => η a j + if j = u then t - m u else 0))
      (∑ j ∈ (Finset.univ : Finset T).erase a,
        Terminal.ResponseMatrix.responseMatrix (kernelResponse G L w m u) η i j) (m u) := by
  classical
  apply (hasDerivAt_varying_kernel_pair G L w m (η i) (η a) u hρ).congr_deriv
  rw [terminal_response_row_erase _ η hia]
  have hm' (y : V) : m y = (∑ j ∈ (Finset.univ : Finset T).erase a, η j y) + η a y := by
    rw [hm, Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  let K : V → V → ℝ := kernelResponse G L w m u
  have hcolumn (x : V) : forestKernel G L w m x u =
      (∑ j, K x j * m j) + K x x :=
    forestKernel_eq_response_mul_add_diag G L w m u x hρ
  have hsum : (∑ x, η i x * forestKernel G L w m x u) =
      vertexBilinear K (η i) m + ∑ x, η i x * K x x := by
    simp_rw [hcolumn, mul_add, Finset.mul_sum, Finset.sum_add_distrib, vertexBilinear, mul_assoc]
  have hbilin : vertexBilinear K (η i) m =
      vertexBilinear K (η i) (fun y => ∑ j ∈ (Finset.univ : Finset T).erase a, η j y) +
        vertexBilinear K (η i) (η a) := by
    simp_rw [vertexBilinear, hm', mul_add, Finset.sum_add_distrib]
  rw [hsum, hbilin]
  change _ - vertexBilinear K (η i) (η a) = _
  ring

end ForestCorrelations
