module

public import ForestCorrelations.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E) (w : E → ℝ)

theorem isForest_empty : IsForest G ∅ := by
  simp [IsForest]

variable [Fintype E]

theorem mass_nonneg (hw : ∀ e, 0 ≤ w e) (A : Finset E → Prop) :
    0 ≤ mass G w A := by
  classical
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun e _ => hw e

theorem one_le_mass (hw : ∀ e, 0 ≤ w e) {A : Finset E → Prop} (hA : A ∅) :
    1 ≤ mass G w A := by
  classical
  have hmem : (∅ : Finset E) ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ A F) := by
    simp [isForest_empty, hA]
  unfold mass
  simpa only [Finset.prod_empty] using
    Finset.single_le_sum (f := fun F : Finset E => ∏ e ∈ F, w e)
      (fun _ _ => Finset.prod_nonneg fun e _ => hw e) hmem

theorem total_mass_pos (hw : ∀ e, 0 ≤ w e) : 0 < mass G w (fun _ => True) :=
  lt_of_lt_of_le zero_lt_one (one_le_mass G w hw trivial)

theorem mass_congr (A B : Finset E → Prop)
    (h : ∀ F, IsForest G F → (A F ↔ B F)) : mass G w A = mass G w B := by
  classical
  unfold mass
  congr 1
  ext F
  simp only [Finset.mem_filter]
  by_cases hF : IsForest G F
  · simp [hF, h F hF]
  · simp [hF]

theorem mass_or_disjoint (A B : Finset E → Prop)
    (h : ∀ F, IsForest G F → A F → ¬ B F) :
    mass G w (fun F => A F ∨ B F) = mass G w A + mass G w B := by
  classical
  unfold mass
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hF : IsForest G F
  · by_cases hA : A F
    · simp [hF, hA, h F hF hA]
    · simp [hF, hA]
  · simp [hF]

/-- A positive event mass is witnessed by a forest using only positive labels. -/
theorem mass_pos_iff (hw : ∀ e, 0 ≤ w e) (A : Finset E → Prop) :
    0 < mass G w A ↔ ∃ F, IsForest G F ∧ A F ∧ ∀ e ∈ F, 0 < w e := by
  classical
  unfold mass
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Finset.prod_nonneg fun e _ => hw e)]
  constructor
  · rintro ⟨F, hF, hprod⟩
    rcases (Finset.mem_filter.mp hF).2 with ⟨hforest, hA⟩
    refine ⟨F, hforest, hA, fun e he => lt_of_le_of_ne (hw e) ?_⟩
    intro hzero
    exact hprod.ne' (Finset.prod_eq_zero he hzero.symm)
  · rintro ⟨F, hforest, hA, hpos⟩
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hforest, hA⟩, Finset.prod_pos hpos⟩

theorem mass_mono (hw : ∀ e, 0 ≤ w e) {A B : Finset E → Prop}
    (h : ∀ F, IsForest G F → A F → B F) : mass G w A ≤ mass G w B := by
  classical
  unfold mass
  simp only [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro F _
  by_cases hF : IsForest G F
  · by_cases hA : A F
    · simp [hF, hA, h F hF hA]
    · by_cases hB : B F
      · simpa [hF, hA, hB] using (Finset.prod_nonneg fun e (_ : e ∈ F) => hw e)
      · simp [hF, hA, hB]
  · simp [hF]

theorem prob_mono (hw : ∀ e, 0 ≤ w e) {A B : Finset E → Prop}
    (h : ∀ F, IsForest G F → A F → B F) : prob G w A ≤ prob G w B :=
  div_le_div_of_nonneg_right (mass_mono G w hw h) (total_mass_pos G w hw).le

theorem prob_nonneg (hw : ∀ e, 0 ≤ w e) (A : Finset E → Prop) : 0 ≤ prob G w A :=
  div_nonneg (mass_nonneg G w hw A) (total_mass_pos G w hw).le

theorem prob_le_one (hw : ∀ e, 0 ≤ w e) (A : Finset E → Prop) : prob G w A ≤ 1 := by
  apply (div_le_one (total_mass_pos G w hw)).mpr
  exact mass_mono G w hw (fun _ _ _ => trivial)

end ForestCorrelations
