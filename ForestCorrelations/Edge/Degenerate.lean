module

public import ForestCorrelations.Forest.Mass
import Mathlib.Algebra.Order.Field.Basic

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

/-- An event requiring a label of weight zero has zero mass. -/
theorem mass_zero_of_weight_zero (hw : ∀ g, 0 ≤ w g) {e : E} (he : w e = 0)
    {A : Finset E → Prop} (hA : ∀ F, A F → e ∈ F) : mass G w A = 0 := by
  apply le_antisymm _ (mass_nonneg G w hw A)
  by_contra! hpos
  obtain ⟨F, _, hAF, hF⟩ := (mass_pos_iff G w hw A).mp hpos
  exact (hF e (hA F hAF)).ne' he

omit [Fintype E] in
/-- Distinct labels with the same unordered endpoints cannot both lie in a forest. -/
theorem not_both_of_parallel {e f : E} (hef : e ≠ f)
    (hparallel : Link G f (G.src e) (G.dst e)) {F : Finset E} (hF : IsForest G F) :
    ¬ (e ∈ F ∧ f ∈ F) := by
  rintro ⟨he, hf⟩
  apply hF e he
  exact Relation.EqvGen.rel _ _ ⟨f, Finset.mem_erase.mpr ⟨Ne.symm hef, hf⟩, hparallel⟩

/-- A zero-weight label or a parallel pair gives joint probability zero. -/
theorem edge_joint_eq_zero (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f)
    (h : w e = 0 ∨ w f = 0 ∨ Link G f (G.src e) (G.dst e)) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) = 0 := by
  unfold prob
  suffices hh : mass G w (fun F => e ∈ F ∧ f ∈ F) = 0 by rw [hh, zero_div]
  rcases h with he | hf | hparallel
  · exact mass_zero_of_weight_zero G w hw he (fun _ h => h.1)
  · exact mass_zero_of_weight_zero G w hw hf (fun _ h => h.2)
  · apply le_antisymm _ (mass_nonneg G w hw _)
    by_contra! hpos
    obtain ⟨F, hF, hEF, _⟩ := (mass_pos_iff G w hw _).mp hpos
    exact not_both_of_parallel G hef hparallel hF hEF

/-- The two-edge estimate for zero-weight labels and parallel pairs. -/
theorem edge_bound_degenerate (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f)
    (h : w e = 0 ∨ w f = 0 ∨ Link G f (G.src e) (G.dst e)) {C : ℝ} (hC : 0 ≤ C) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      C * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  rw [edge_joint_eq_zero G w hw hef h]
  exact mul_nonneg (mul_nonneg hC (prob_nonneg G w hw _)) (prob_nonneg G w hw _)

end ForestCorrelations
