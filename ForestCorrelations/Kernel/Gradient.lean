module

public import ForestCorrelations.Kernel.Derivatives
public import ForestCorrelations.Kernel.ResponseAlgebra
public import ForestCorrelations.Matrix.PolyStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The matrix gradient of the diagonal forest polynomial -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical

namespace ForestCorrelations

universe u v

private theorem det_diagonal_add_rankOne_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d x : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d + Matrix.vecMulVec x x).det =
      (∏ i, d i) + ∑ i, (x i * x i) * ∏ j ∈ (Finset.univ : Finset ι).erase i, d j := by
  let y := fun i => x i / d i
  have hmat : Matrix.diagonal d * (1 + Matrix.vecMulVec y x) =
      Matrix.diagonal d + Matrix.vecMulVec x x := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    rw [Matrix.diagonal_mul]
    change d i * ((x i / d i) * x j) = x i * x j
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ (x i) (hd i)]
  rw [← hmat, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.vecMulVec_eq (ι := Unit), Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, y, mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  simp only [div_eq_mul_inv]
  calc
    _ = (d i * (d i)⁻¹) * (x i * x i) * ∏ j ∈ (Finset.univ : Finset ι).erase i, d j := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hd i), one_mul]

/-- The diagonal rank-one determinant formula, including vanishing diagonal
entries. The identity on nonzero factor families extends by continuity. -/
theorem det_diagonal_add_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι] (d x : ι → ℝ) :
    (Matrix.diagonal d + Matrix.vecMulVec x x).det =
      (∏ i, d i) + ∑ i, (x i * x i) * ∏ j ∈ (Finset.univ : Finset ι).erase i, d j := by
  let domain := (Set.univ : Set ι).pi (fun _ => ({0}ᶜ : Set ℝ))
  have hdense : Dense domain := dense_pi _ fun _ _ => dense_compl_singleton (0 : ℝ)
  have hl : Continuous (fun d : ι → ℝ => (Matrix.diagonal d + Matrix.vecMulVec x x).det) :=
    (continuous_id.matrix_diagonal.add continuous_const).matrix_det
  have hr : Continuous (fun d : ι → ℝ =>
      (∏ i, d i) + ∑ i, (x i * x i) * ∏ j ∈ (Finset.univ : Finset ι).erase i, d j) :=
    by
      have hp : Continuous (fun d : ι → ℝ => ∏ i : ι, d i) :=
        continuous_finsetProd _ fun i _ => continuous_apply i
      have hs : Continuous (fun d : ι → ℝ =>
          ∑ i : ι, x i * x i * ∏ j ∈ (Finset.univ : Finset ι).erase i, d j) :=
        continuous_finsetSum _ fun i _ =>
          (show Continuous (fun _ : ι → ℝ => x i * x i) from continuous_const).mul
            (continuous_finsetProd _ fun j _ => continuous_apply j)
      exact hp.add hs
  apply congrFun (Continuous.ext_on hdense hl hr ?_) d
  intro d hd
  refine det_diagonal_add_rankOne_of_ne_zero d x fun i => ?_
  simpa using hd i (Set.mem_univ i)

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
variable (G : Network V E) (F : Finset E)

omit [DecidableEq V] in
private theorem componentLoad_eq_vecMul (x : V → ℝ) :
    x ᵥ* componentIndicator G F = componentLoad G F x := by
  funext C
  simp only [Matrix.vecMul, dotProduct, componentIndicator, Matrix.of_apply, componentLoad]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

omit [DecidableEq V] in
private theorem componentCompression_add_rankOne (A : Matrix V V ℝ) (x : V → ℝ) :
    componentCompression G F (A + Matrix.vecMulVec x x) = componentCompression G F A +
      Matrix.vecMulVec (componentLoad G F x) (componentLoad G F x) := by
  simp only [componentCompression, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.mulVec_transpose, componentLoad_eq_vecMul]

private theorem componentQuadratic_eq_pairs (m x : V → ℝ) :
    (∑ C, componentLoad G F x C * componentLoad G F x C *
      ∏ B ∈ (Finset.univ : Finset (Component G F)).erase C, (1 + componentLoad G F m B)) =
      ∑ i : V, ∑ j : V, x i * (if Conn G F i j then componentProductWithout G F m i else 0) * x j := by
  classical
  let w := fun C : Component G F =>
    ∏ B ∈ (Finset.univ : Finset (Component G F)).erase C, (1 + componentLoad G F m B)
  let a := fun (C : Component G F) (i : V) => if componentOf G F i = C then x i else 0
  change (∑ C, componentLoad G F x C * componentLoad G F x C * w C) =
    ∑ i : V, ∑ j : V, x i * (if Conn G F i j then w (componentOf G F i) else 0) * x j
  have hexpand (C : Component G F) : componentLoad G F x C * componentLoad G F x C * w C =
      ∑ i : V, ∑ j : V, a C i * a C j * w C := by
    change (∑ i, a C i) * (∑ j, a C j) * w C = _
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_eq_single (componentOf G F i)]
  · by_cases hij : Conn G F i j
    · have hq := (componentOf_eq_iff G F).mpr hij
      simp only [a, ite_eq_left rfl, ite_eq_left hq.symm, ite_eq_left hij]
      ring
    · have hq : componentOf G F j ≠ componentOf G F i :=
        fun hEq => hij ((componentOf_eq_iff G F).mp hEq.symm)
      simp [a, hq, hij]
  · intro C hC
    simp [a, Ne.symm hC]

/-- At a diagonal load, the first rank-one difference is the quadratic form
of the forest's connectivity indicators with the common component factor omitted. -/
theorem partitionDet_rankOne_difference_diagonal (m x : V → ℝ) :
    partitionDet G F (Matrix.diagonal m + Matrix.vecMulVec x x) -
      partitionDet G F (Matrix.diagonal m) =
      ∑ i : V, ∑ j : V, x i * (if Conn G F i j then componentProductWithout G F m i else 0) * x j := by
  have hadd : (1 + Matrix.diagonal (componentLoad G F m) :
      Matrix (Component G F) (Component G F) ℝ) =
      Matrix.diagonal (fun i => 1 + componentLoad G F m i) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [partitionDet_eq_component, componentCompression_add_rankOne, componentCompression_diagonal,
    ← add_assoc, hadd, det_diagonal_add_rankOne, partitionDet_diagonal]
  change ((∏ C, (1 + componentLoad G F m C)) + ∑ C, componentLoad G F x C * componentLoad G F x C *
    ∏ B ∈ (Finset.univ : Finset (Component G F)).erase C, (1 + componentLoad G F m B)) -
    (∏ C, (1 + componentLoad G F m C)) = _
  rw [add_sub_cancel_left, componentQuadratic_eq_pairs]

/-- The diagonal gradient of the forest polynomial is the quadratic form
of the matrix of forest numerators. The identity holds at all real loads. -/
theorem forestPolynomial_rankOne_difference_diagonal (L : Finset E) (w : E → ℝ) (m x : V → ℝ) :
    forestPolynomial G L w (Matrix.diagonal m + Matrix.vecMulVec x x) - rho G L w m =
      ∑ i : V, ∑ j : V, x i * S G L w m i j * x j := by
  let support := L.powerset.filter (IsForest G)
  let weight := fun F : Finset E => ∏ e ∈ F, w e
  let q := fun (F : Finset E) (i j : V) => if Conn G F i j then componentProductWithout G F m i else 0
  have hS (i j : V) : S G L w m i j = ∑ F ∈ support, weight F * q F i j := by
    unfold S
    apply Finset.sum_congr rfl
    intro F _
    by_cases h : Conn G F i j <;> simp [q, weight, h]
  unfold rho forestPolynomial
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ F ∈ support, weight F * ∑ i : V, ∑ j : V, x i * q F i j * x j := by
      apply Finset.sum_congr rfl
      intro F _
      rw [← mul_sub]
      congr 1
      exact partitionDet_rankOne_difference_diagonal G F m x
    _ = _ := by
      simp only [hS, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro F _
      ring

/-- Derivative form of the rank-one diagonal gradient. -/
theorem forestPolynomial_hasDerivAt_rankOne_diagonal (L : Finset E) (w : E → ℝ) (m x : V → ℝ)
    (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => forestPolynomial G L w (Matrix.diagonal m + s • Matrix.vecMulVec x x))
      (∑ i : V, ∑ j : V, x i * S G L w m i j * x j) s₀ :=
  HasDerivAt.congr_deriv (forestPolynomial_hasDerivAt_rankOne G L w (Matrix.diagonal m) x x s₀)
    (forestPolynomial_rankOne_difference_diagonal G L w m x)

omit [Fintype V] in
private theorem gradient_diagonal_update_one (m : V → ℝ) (u : V) :
    Matrix.diagonal m + Matrix.single u u 1 = Matrix.diagonal (Function.update m u (m u + 1)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = u
    · subst i; simp
    · simp [hi, Ne.symm hi]
  · simp [hij]
    aesop

private theorem gradient_Rayleigh_numerator (L : Finset E) (w : E → ℝ) (m x : V → ℝ)
    (u : V) (hw : ∀ e, 0 ≤ w e) :
    (∑ i : V, ∑ j : V, x i * S G L w m i j * x j) * S G L w m u u ≥
      rho G L w m * ∑ i : V, ∑ j : V, x i * numeratorSlope G L w m u i j * x j := by
  let A := Matrix.diagonal m
  let X := Matrix.vecMulVec x x
  let Y := Matrix.single u u (1 : ℝ)
  let p := forestPolynomial G L w
  let m' := Function.update m u (m u + 1)
  let Q := fun m => ∑ i : V, ∑ j : V, x i * S G L w m i j * x j
  let D := ∑ i : V, ∑ j : V, x i * numeratorSlope G L w m u i j * x j
  have hAY : A + Y = Matrix.diagonal m' := gradient_diagonal_update_one m u
  have hρ : p A = rho G L w m := rfl
  have hx : p (A + X) - p A = Q m := forestPolynomial_rankOne_difference_diagonal G L w m x
  have hy : p (A + Y) - p A = S G L w m u u := by
    rw [hAY]
    change rho G L w m' - rho G L w m = _
    dsimp only [m']
    rw [rho_update G L w m u]
    ring
  have hxy : p (A + X + Y) - p (A + Y) = Q m' := by
    rw [add_right_comm A X Y, hAY]
    exact forestPolynomial_rankOne_difference_diagonal G L w m' x
  have hQD : Q m' = Q m + D := by
    simp only [Q, D, m', S_update_affine, add_sub_cancel_left, one_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
  have hmixed : p (A + X + Y) - p (A + X) - p (A + Y) + p A = D := by
    linarith [hxy, hx, hQD]
  have h := forestPolynomial_Rayleigh G L w (fun e _ => hw e) A (Matrix.isSymm_diagonal m) x
    (Pi.single u 1)
  dsimp only at h
  rw [← Matrix.single_eq_single_vecMulVec_single] at h
  change (p (A + X) - p A) * (p (A + Y) - p A) ≥
    p A * (p (A + X + Y) - p (A + X) - p (A + Y) + p A) at h
  rwa [hx, hy, hmixed, hρ] at h

private theorem gradient_S_symm (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x y : V) :
    S G L w m x y = S G L w m y x := by
  unfold S
  apply Finset.sum_congr rfl
  intro F _
  by_cases hxy : Conn G F x y
  · have hyx := conn_symm G hxy
    have hC := (componentOf_eq_iff G F).mpr hxy
    simp [hxy, hyx, componentProductWithout, hC]
  · have hyx : ¬ Conn G F y x := fun hyx => hxy (conn_symm G hyx)
    simp [hxy, hyx]

omit [DecidableEq V] in
private theorem gradient_numeratorSlope_symm (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u x y : V) : numeratorSlope G L w m u x y = numeratorSlope G L w m u y x := by
  unfold numeratorSlope
  apply Finset.sum_congr rfl
  intro F _
  by_cases hxy : Conn G F x y
  · have hyx := conn_symm G hxy
    have hC := (componentOf_eq_iff G F).mpr hxy
    simp [hxy, hyx, hC]
  · have hyx : ¬ Conn G F y x := fun hyx => hxy (conn_symm G hyx)
    simp [hxy, hyx]

/-- The diagonal load response is positive semidefinite. This is the matrix
inequality part of Proposition 2.6. -/
theorem kernelResponse_posSemidef (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u : V) (hw : ∀ e, 0 ≤ w e) : (kernelResponse G L w m u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    intro i j
    unfold kernelResponse
    rw [gradient_S_symm G L w m j i, gradient_numeratorSlope_symm G L w m u j i]
  · intro x
    have hnum := gradient_Rayleigh_numerator G L w m x u hw
    have hsum : (∑ i : V, ∑ j : V, x i * kernelResponse G L w m u i j * x j) =
        ((∑ i : V, ∑ j : V, x i * S G L w m i j * x j) * S G L w m u u -
          rho G L w m * ∑ i : V, ∑ j : V, x i * numeratorSlope G L w m u i j * x j) /
            rho G L w m ^ 2 := by
      have hentry (i j : V) : x i * kernelResponse G L w m u i j * x j =
          (x i * S G L w m i j * x j) * S G L w m u u / rho G L w m ^ 2 -
            rho G L w m * (x i * numeratorSlope G L w m u i j * x j) / rho G L w m ^ 2 := by
        unfold kernelResponse
        ring
      simp only [hentry, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hn : 0 ≤ ∑ i : V, ∑ j : V, x i * kernelResponse G L w m u i j * x j := by
      rw [hsum]
      exact div_nonneg (sub_nonneg.mpr hnum) (sq_nonneg _)
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hn

/-- The diagonal response has the squared lower bound from its two-by-two principal minor. -/
theorem kernelResponse_diagonal_ge_forestKernel_sq (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u v : V) (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) :
    forestKernel G L w m u v ^ 2 ≤ kernelResponse G L w m u v v := by
  have hρ : rho G L w m ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_rho G L w m hw hm)).ne'
  have hu : 0 < forestKernel G L w m u u :=
    (forestKernel_pos_iff_positive_conn G L hw hm u u).mpr (conn_refl G _ u)
  exact Kernel.ResponseAlgebra.diagonal_ge_sq_of_posSemidef
    (kernelResponse_posSemidef G L w m u hw) u v hu
    ((kernelResponse_row G L w m u u hρ).trans (pow_two _).symm)
    (kernelResponse_row G L w m u v hρ)

/-- The diagonal response is strictly positive exactly as required in the
connected case of the vertex-removal argument. -/
theorem kernelResponse_diagonal_pos_of_positive_conn (L : Finset E) (w : E → ℝ)
    (m : V → ℝ) (u v : V) (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i)
    (huv : Conn G (L.filter (fun e => 0 < w e)) u v) : 0 < kernelResponse G L w m u v v := by
  exact lt_of_lt_of_le (sq_pos_of_pos ((forestKernel_pos_iff_positive_conn G L hw hm u v).mpr huv))
    (kernelResponse_diagonal_ge_forestKernel_sq G L w m u v hw hm)

end ForestCorrelations

end
