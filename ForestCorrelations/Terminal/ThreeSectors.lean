module

public import ForestCorrelations.Forest.Mass
public import ForestCorrelations.Terminal.PartitionAlgebra
import Mathlib.Tactic.Tauto

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

/-- The five possible sectors of three pairwise consistent connection events
partition any conditioning event. -/
theorem triple_masses_for_conditioning
    (K A B C : Finset E → Prop)
    (hAB : ∀ F, A F → B F → C F)
    (hAC : ∀ F, A F → C F → B F)
    (hBC : ∀ F, B F → C F → A F) :
    let d := mass G w (fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ ¬ C F)
    let x := mass G w (fun F => K F ∧ A F ∧ ¬ B F ∧ ¬ C F)
    let y := mass G w (fun F => K F ∧ ¬ A F ∧ B F ∧ ¬ C F)
    let z := mass G w (fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ C F)
    let t := mass G w (fun F => K F ∧ A F ∧ B F ∧ C F)
    mass G w K = d + x + y + z + t ∧
      mass G w (fun F => A F ∧ K F) = x + t ∧
      mass G w (fun F => B F ∧ K F) = y + t ∧
      mass G w (fun F => (A F ∧ B F) ∧ K F) = t := by
  let D := fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ ¬ C F
  let X := fun F => K F ∧ A F ∧ ¬ B F ∧ ¬ C F
  let Y := fun F => K F ∧ ¬ A F ∧ B F ∧ ¬ C F
  let Z := fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ C F
  let T := fun F => K F ∧ A F ∧ B F ∧ C F
  let d := mass G w D
  let x := mass G w X
  let y := mass G w Y
  let z := mass G w Z
  let t := mass G w T
  have htotal : mass G w K = d + x + y + z + t := by
    calc
      _ = mass G w (fun F => (((D F ∨ X F) ∨ Y F) ∨ Z F) ∨ T F) := by
        apply mass_congr
        intro F _
        dsimp only [D, X, Y, Z, T]
        have := hAB F
        have := hAC F
        have := hBC F
        tauto
      _ = d + x + y + z + t := by
        repeat rw [mass_or_disjoint G w]
        all_goals
          intro F _
          dsimp only [D, X, Y, Z, T]
          tauto
  have hmA : mass G w (fun F => A F ∧ K F) = x + t := by
    calc
      _ = mass G w (fun F => X F ∨ T F) := by
        apply mass_congr
        intro F _
        dsimp only [X, T]
        have := hAB F
        have := hAC F
        tauto
      _ = x + t := mass_or_disjoint G w X T (fun _ _ h h' => h.2.2.1 h'.2.2.1)
  have hmB : mass G w (fun F => B F ∧ K F) = y + t := by
    calc
      _ = mass G w (fun F => Y F ∨ T F) := by
        apply mass_congr
        intro F _
        dsimp only [Y, T]
        have := hAB F
        have := hBC F
        tauto
      _ = y + t := mass_or_disjoint G w Y T (fun _ _ h h' => h.2.1 h'.2.1)
  have hmAB : mass G w (fun F => (A F ∧ B F) ∧ K F) = t := by
    apply mass_congr
    intro F _
    dsimp only [T]
    have := hAB F
    tauto
  exact ⟨htotal, hmA, hmB, hmAB⟩

/-- The mass identities for the unconditioned forest law. -/
theorem triple_masses_unconditioned
    (A B C : Finset E → Prop)
    (hAB : ∀ F, A F → B F → C F)
    (hAC : ∀ F, A F → C F → B F)
    (hBC : ∀ F, B F → C F → A F) :
    let d := mass G w (fun F => ¬ A F ∧ ¬ B F ∧ ¬ C F)
    let x := mass G w (fun F => A F ∧ ¬ B F ∧ ¬ C F)
    let y := mass G w (fun F => ¬ A F ∧ B F ∧ ¬ C F)
    let z := mass G w (fun F => ¬ A F ∧ ¬ B F ∧ C F)
    let t := mass G w (fun F => A F ∧ B F ∧ C F)
    mass G w (fun _ => True) = d + x + y + z + t ∧ mass G w A = x + t ∧
      mass G w B = y + t ∧ mass G w (fun F => A F ∧ B F) = t := by
  simpa only [true_and, and_true] using
    triple_masses_for_conditioning G w (fun _ => True) A B C hAB hAC hBC

/-- The probability covariance when three events are pairwise consistent
with being the restrictions of an equivalence relation. -/
theorem triple_probability_of_excess
    (A B C : Finset E → Prop) (hw : ∀ e, 0 ≤ w e)
    (hAB : ∀ F, A F → B F → C F)
    (hAC : ∀ F, A F → C F → B F)
    (hBC : ∀ F, B F → C F → A F)
    (h_empty : ¬ A ∅ ∧ ¬ B ∅ ∧ ¬ C ∅)
    (hN : let d := mass G w (fun F => ¬ A F ∧ ¬ B F ∧ ¬ C F)
      let x := mass G w (fun F => A F ∧ ¬ B F ∧ ¬ C F)
      let y := mass G w (fun F => ¬ A F ∧ B F ∧ ¬ C F)
      let z := mass G w (fun F => ¬ A F ∧ ¬ B F ∧ C F)
      let t := mass G w (fun F => A F ∧ B F ∧ C F)
      0 ≤ d * t - (x * y + x * z + y * z)) :
    prob G w A * prob G w B ≤ prob G w (fun F => A F ∧ B F) := by
  obtain ⟨htotal, hmA, hmB, hmAB⟩ := triple_masses_unconditioned G w A B C hAB hAC hBC
  unfold prob
  rw [htotal, hmA, hmB, hmAB]
  exact triple_covariance_nonneg (lt_of_lt_of_le zero_lt_one (one_le_mass G w hw h_empty))
    (mass_nonneg G w hw _) (mass_nonneg G w hw _) (mass_nonneg G w hw _)
    (mass_nonneg G w hw _) hN

/-- The strict comparison is characterized by two positive sector masses. -/
theorem triple_probability_strict_iff
    (A B C : Finset E → Prop) (hw : ∀ e, 0 ≤ w e)
    (hAB : ∀ F, A F → B F → C F)
    (hAC : ∀ F, A F → C F → B F)
    (hBC : ∀ F, B F → C F → A F)
    (h_empty : ¬ A ∅ ∧ ¬ B ∅ ∧ ¬ C ∅) :
    let d := mass G w (fun F => ¬ A F ∧ ¬ B F ∧ ¬ C F)
    let x := mass G w (fun F => A F ∧ ¬ B F ∧ ¬ C F)
    let y := mass G w (fun F => ¬ A F ∧ B F ∧ ¬ C F)
    let z := mass G w (fun F => ¬ A F ∧ ¬ B F ∧ C F)
    let t := mass G w (fun F => A F ∧ B F ∧ C F)
    0 ≤ d * t - (x * y + x * z + y * z) →
    (z = 0 → d * t - (x * y + x * z + y * z) = 0) →
    (prob G w A * prob G w B < prob G w (fun F => A F ∧ B F) ↔ 0 < t ∧ 0 < z) := by
  dsimp only
  intro hN hzero
  obtain ⟨htotal, hmA, hmB, hmAB⟩ := triple_masses_unconditioned G w A B C hAB hAC hBC
  unfold prob
  rw [htotal, hmA, hmB, hmAB]
  exact triple_covariance_pos_iff (lt_of_lt_of_le zero_lt_one (one_le_mass G w hw h_empty))
    (mass_nonneg G w hw _) (mass_nonneg G w hw _) (mass_nonneg G w hw _)
    (mass_nonneg G w hw _) hN hzero

end ForestCorrelations
