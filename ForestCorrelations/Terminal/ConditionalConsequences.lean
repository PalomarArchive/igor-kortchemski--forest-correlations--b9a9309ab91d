module

public import ForestCorrelations.Terminal.FourMasses

public section

namespace ForestCorrelations

open scoped Classical

universe u v

/-- Theorem 1.5 follows from the triple and two-pair clauses of Theorem 3.1.
The event masses are positive because both contain the empty forest. -/
theorem conditional_of_terminalBounds (h : TerminalBounds.{u,v}) : Conditional.{u,v} := by
  classical
  intro V E _ _ G w hw a b c d habcd
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using habcd
  obtain ⟨hab, hac, _, hbc, _, _⟩ := hne
  have habc : [a,b,c].Nodup := by simp [hab, hac, hbc]
  have hA := FourMasses.A_covariance_of_excess G w hw habc habcd
    ((h G w hw {a,b,c,d}).1 a (by simp) b (by simp) c (by simp) habc)
  have hB := FourMasses.B_covariance_of_excess G w hw habcd
    ((h G w hw {a,b,c,d}).2 a (by simp) b (by simp) c (by simp) d (by simp) habcd)
  have hpos := FourMasses.conditioning_masses_pos G w hw habcd
  exact ⟨hpos.1, hpos.2, hA.1, hA.2, hB.1, hB.2⟩

end ForestCorrelations
