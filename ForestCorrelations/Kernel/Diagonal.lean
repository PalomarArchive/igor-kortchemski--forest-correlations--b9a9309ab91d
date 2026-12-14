module

public import ForestCorrelations.Matrix.Forest
public import ForestCorrelations.Forest.Mass
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Diagonal matrices in the forest polynomial

On a diagonal matrix, compression to the components of a forest is again
diagonal.  Its entries are the sums of the vertex loads in each component.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Matrix

namespace ForestCorrelations

universe u v r

variable {V : Type u} {E : Type v} {R : Type r}
variable (G : Network V E) (F : Finset E)

/-- The total load on the vertex fiber of a component. -/
def componentLoad [Fintype V] [AddCommMonoid R] (m : V → R) (C : Component G F) : R :=
  ∑ i : V, if componentOf G F i = C then m i else 0

/-- Compression of a diagonal matrix is the diagonal matrix of component loads. -/
theorem componentIndicator_transpose_mul_diagonal_mul_componentIndicator
    [Fintype V] [DecidableEq V] [CommRing R] (m : V → R) :
    (componentIndicator G F : Matrix V (Component G F) R)ᵀ * diagonal m *
        componentIndicator G F = diagonal (componentLoad G F m) := by
  classical
  ext C D
  by_cases h : C = D
  · subst D
    simp [Matrix.mul_apply, componentIndicator, componentLoad, diagonal]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  · simp [Matrix.mul_apply, componentIndicator, componentLoad, diagonal, h]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hD hC
    · exact (h (hC.symm.trans hD)).elim
    all_goals rfl

/-- The component compression of a diagonal matrix. -/
theorem componentCompression_diagonal [Fintype V] [DecidableEq V] [CommRing R]
    (m : V → R) :
    componentCompression G F (diagonal m) = diagonal (componentLoad G F m) :=
  componentIndicator_transpose_mul_diagonal_mul_componentIndicator G F m

/-- A partition determinant at a diagonal matrix is the product of its loaded
component factors. -/
theorem partitionDet_diagonal [Fintype V] [DecidableEq V] [CommRing R] (m : V → R) :
    partitionDet G F (diagonal m) = ∏ C, (1 + componentLoad G F m C) := by
  rw [partitionDet_eq_component, componentCompression_diagonal]
  have h : (1 + diagonal (componentLoad G F m) :
      Matrix (Component G F) (Component G F) R) =
      diagonal (fun C => 1 + componentLoad G F m C) := by
    ext C D
    by_cases h : C = D <;> simp [diagonal, h]
  rw [h, Matrix.det_diagonal]

/-- The diagonal forest polynomial, as a sum of products of component loads. -/
theorem forestPolynomial_diagonal [Fintype V] [DecidableEq V] [CommRing R]
    (L : Finset E) (w : E → R) (m : V → R) :
    forestPolynomial G L w (diagonal m) =
      ∑ F ∈ L.powerset.filter (IsForest G),
        (∏ e ∈ F, w e) * ∏ C, (1 + componentLoad G F m C) := by
  simp only [forestPolynomial, partitionDet_diagonal]

/-- The denominator in the diagonal component formula. -/
def rho [Fintype V] [DecidableEq V] [CommRing R]
    (L : Finset E) (w : E → R) (m : V → R) : R :=
  forestPolynomial G L w (diagonal m)

/-- The full product with the factor for the component of `u` omitted. -/
def componentProductWithout [Fintype V] [DecidableEq V] [CommRing R]
    (m : V → R) (u : V) : R :=
  ∏ C ∈ (Finset.univ : Finset (Component G F)).erase (componentOf G F u),
    (1 + componentLoad G F m C)

/-- The numerator `S_uv`: connected forests, with the factor of the common
component of `u` and `v` omitted. -/
def S [Fintype V] [DecidableEq V] [CommRing R]
    (L : Finset E) (w : E → R) (m : V → R) (u v : V) : R :=
  ∑ F ∈ L.powerset.filter (IsForest G),
    if Conn G F u v then
      (∏ e ∈ F, w e) * componentProductWithout G F m u
    else 0

private lemma componentLoad_nonneg [Fintype V] (m : V → ℝ) (hm : ∀ i, 0 ≤ m i)
    (C : Component G F) : 0 ≤ componentLoad G F m C := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hm i
  · exact le_rfl

private lemma diagonal_summand_nonneg [Fintype V] [DecidableEq V]
    (w : E → ℝ) (m : V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i)
    (K : Finset E) :
    0 ≤ (∏ e ∈ K, w e) * ∏ C, (1 + componentLoad G K m C) := by
  exact mul_nonneg (Finset.prod_nonneg fun e _ => hw e)
    (Finset.prod_nonneg fun C _ =>
      add_nonneg zero_le_one (componentLoad_nonneg G K m hm C))

/-- With nonnegative weights and loads, the denominator is at least the
contribution of the empty forest, namely one. -/
theorem one_le_rho [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) : 1 ≤ rho G L w m := by
  rw [rho, forestPolynomial_diagonal]
  have hempty : ∅ ∈ L.powerset.filter (IsForest G) := by
    simp [isForest_empty G]
  have hempty_one : 1 ≤ (∏ e ∈ (∅ : Finset E), w e) *
      ∏ C, (1 + componentLoad G (∅ : Finset E) m C) := by
    simp only [Finset.prod_empty, one_mul]
    exact Finset.one_le_prod₀ fun C _ =>
      le_add_of_nonneg_right (componentLoad_nonneg G ∅ m hm C)
  calc
    1 ≤ (∏ e ∈ (∅ : Finset E), w e) *
        ∏ C, (1 + componentLoad G (∅ : Finset E) m C) := hempty_one
    _ ≤ _ := Finset.single_le_sum
      (fun K _ => diagonal_summand_nonneg G w m hw hm K) hempty

/-- The diagonal numerators are nonnegative for nonnegative weights and loads. -/
theorem S_nonneg [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (u v : V) :
    0 ≤ S G L w m u v := by
  apply Finset.sum_nonneg
  intro K _
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun e _ => hw e)
      (Finset.prod_nonneg fun C _ =>
        add_nonneg zero_le_one (componentLoad_nonneg G K m hm C))
  · exact le_rfl

theorem componentLoad_update_same [Fintype V] [DecidableEq V] [CommRing R]
    (m : V → R) (u : V) (t : R) :
    componentLoad G F (Function.update m u t) (componentOf G F u) =
      componentLoad G F m (componentOf G F u) + (t - m u) := by
  classical
  calc
    componentLoad G F (Function.update m u t) (componentOf G F u) =
        componentLoad G F m (componentOf G F u) +
          ∑ i : V, if i = u then t - m u else 0 := by
      simp only [componentLoad]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = u
      · subst i
        simp
      · by_cases hC : componentOf G F i = componentOf G F u
        · simp [hC, hi]
        · simp [hC, hi]
    _ = _ := by simp

theorem componentLoad_update_of_ne [Fintype V] [DecidableEq V] [CommRing R]
    (m : V → R) (u : V) (t : R) {C : Component G F}
    (hC : C ≠ componentOf G F u) :
    componentLoad G F (Function.update m u t) C = componentLoad G F m C := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = u
  · subst i
    simp [Ne.symm hC]
  · simp [Function.update_of_ne hi]

private lemma componentProductWithout_update [Fintype V] [DecidableEq V] [CommRing R]
    (m : V → R) (u : V) (t : R) :
    componentProductWithout G F (Function.update m u t) u =
      componentProductWithout G F m u := by
  apply Finset.prod_congr rfl
  intro C hC
  rw [componentLoad_update_of_ne G F m u t (Finset.mem_erase.mp hC).1]

/-- `S_uv` does not depend on the load at `u`. -/
theorem S_update_u [Fintype V] [DecidableEq V] [CommRing R]
    (L : Finset E) (w : E → R) (m : V → R) (u v : V) (t : R) :
    S G L w (Function.update m u t) u v = S G L w m u v := by
  apply Finset.sum_congr rfl
  intro K _
  by_cases h : Conn G K u v <;> simp [h, componentProductWithout_update]

/-- The denominator is affine in any one load, with slope `S_uu`. -/
theorem rho_update [Fintype V] [DecidableEq V] [CommRing R]
    (L : Finset E) (w : E → R) (m : V → R) (u : V) (t : R) :
    rho G L w (Function.update m u t) =
      rho G L w m + (t - m u) * S G L w m u u := by
  rw [rho, rho, forestPolynomial_diagonal, forestPolynomial_diagonal, S,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro K _
  simp only [conn_refl, ite_true]
  have hsplit (n : V → R) :
      (∏ C, (1 + componentLoad G K n C)) =
        (1 + componentLoad G K n (componentOf G K u)) *
          componentProductWithout G K n u := by
    exact (Finset.mul_prod_erase Finset.univ _
      (Finset.mem_univ (componentOf G K u))).symm
  rw [hsplit, hsplit, componentLoad_update_same, componentProductWithout_update]
  ring

/-- The directional derivative in the `u` load coordinate is `S_uu`. -/
theorem hasDerivAt_rho_update [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (u : V) :
    HasDerivAt (fun t : ℝ => rho G L w (Function.update m u t))
      (S G L w m u u) (m u) := by
  have heq : (fun t : ℝ => rho G L w (Function.update m u t)) =
      fun t => rho G L w m + (t - m u) * S G L w m u u := by
    funext t
    exact rho_update G L w m u t
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ => t - m u) 1 (m u) :=
    (hasDerivAt_id' (m u)).sub_const (m u)
  have h : HasDerivAt
      (fun t : ℝ => rho G L w m + (t - m u) * S G L w m u u)
      (1 * S G L w m u u) (m u) :=
    (hlin.mul_const (S G L w m u u)).const_add (rho G L w m)
  exact h.congr_deriv (one_mul (S G L w m u u))

/-- Derivative form of the diagonal-load formula. -/
theorem deriv_rho_update [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (u : V) :
    deriv (fun t : ℝ => rho G L w (Function.update m u t)) (m u) =
      S G L w m u u :=
  (hasDerivAt_rho_update G L w m u).deriv

end ForestCorrelations

end
