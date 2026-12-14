module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace ForestCorrelations

/-- The triple excess normalized by the square of the discrete mass. -/
@[expose] noncomputable def normalizedTriple (d x y z t : ℝ) : ℝ :=
  (d * t - (x * y + x * z + y * z)) / d^2

/-- The two-pair excess normalized by the square of the discrete mass. -/
@[expose] noncomputable def normalizedTwoPairs (d x y t : ℝ) : ℝ := (x * y - d * t) / d^2

/-- Gluing across terminals adds the normalized triple excess when the
sector masses combine by their exact compatibility rules. -/
theorem normalizedTriple_glue
    {d₁ d₂ x₁ x₂ y₁ y₂ z₁ z₂ t₁ t₂ : ℝ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    normalizedTriple (d₁ * d₂) (x₁ * d₂ + d₁ * x₂) (y₁ * d₂ + d₁ * y₂)
      (z₁ * d₂ + d₁ * z₂)
      (t₁ * d₂ + d₁ * t₂ + x₁ * y₂ + y₁ * x₂ + x₁ * z₂ + z₁ * x₂ +
        y₁ * z₂ + z₁ * y₂) =
      normalizedTriple d₁ x₁ y₁ z₁ t₁ + normalizedTriple d₂ x₂ y₂ z₂ t₂ := by
  unfold normalizedTriple
  field_simp
  ring

/-- Gluing similarly adds the normalized two-pair excess. -/
theorem normalizedTwoPairs_glue {d₁ d₂ x₁ x₂ y₁ y₂ t₁ t₂ : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    normalizedTwoPairs (d₁ * d₂) (x₁ * d₂ + d₁ * x₂) (y₁ * d₂ + d₁ * y₂)
      (t₁ * d₂ + d₁ * t₂ + x₁ * y₂ + y₁ * x₂) =
      normalizedTwoPairs d₁ x₁ y₁ t₁ + normalizedTwoPairs d₂ x₂ y₂ t₂ := by
  unfold normalizedTwoPairs
  field_simp
  ring

end ForestCorrelations
