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
  exact association_of_excess (excess_of_terminalBounds terminalBoundsMain)

/-- Theorem 1.2. -/
theorem edgeBound : EdgeBound.{u, v} := by
  exact edgeBound_of_excess (excess_of_terminalBounds terminalBoundsMain)

/-- Theorem 1.3. -/
theorem excess : Excess.{u, v} := by
  exact excess_of_terminalBounds terminalBoundsMain

/-- Theorem 1.5. -/
theorem conditional : Conditional.{u, v} := by
  exact conditional_of_terminalBounds terminalBoundsMain

/-- Theorem 3.1. -/
theorem terminalBounds : TerminalBounds.{u, v} := by
  exact terminalBoundsMain

end ForestCorrelations
