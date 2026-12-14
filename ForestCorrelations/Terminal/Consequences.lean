module

public import ForestCorrelations.Model

public section

namespace ForestCorrelations

open scoped Classical

universe u v

/-- Theorem 1.3 follows from the triple clause of Theorem 3.1. -/
theorem excess_of_terminalBounds (h : TerminalBounds.{u,v}) : Excess.{u,v} := by
  classical
  intro V E _ _ G w hw a b c habc
  exact (h G w hw {a, b, c}).1 a (by simp) b (by simp) c (by simp) habc

end ForestCorrelations
