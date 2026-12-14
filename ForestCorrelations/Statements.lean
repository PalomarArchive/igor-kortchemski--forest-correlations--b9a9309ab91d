module

public import ForestCorrelations.Model
import ForestCorrelations.Main.AssociationProof
import ForestCorrelations.Main.EdgeBoundProof
import ForestCorrelations.Main.ExcessProof
import ForestCorrelations.Main.ConditionalProof
import ForestCorrelations.Main.TerminalBoundsProof

/-! Main results with fixed statement types. -/

public section

namespace ForestCorrelations

universe u v

/-- Theorem 1.1. -/
theorem association : Association.{u, v} := by
  sorry

/-- Theorem 1.2. -/
theorem edgeBound : EdgeBound.{u, v} := by
  sorry

/-- Theorem 1.3. -/
theorem excess : Excess.{u, v} := by
  sorry

/-- Theorem 1.5. -/
theorem conditional : Conditional.{u, v} := by
  sorry

/-- Theorem 3.1. -/
theorem terminalBounds : TerminalBounds.{u, v} := by
  sorry

end ForestCorrelations
