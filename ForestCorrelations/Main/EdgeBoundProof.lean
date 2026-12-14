module

public import ForestCorrelations.Edge.Degenerate
public import ForestCorrelations.Edge.Disjoint
public import ForestCorrelations.Edge.Incident
import Mathlib.Tactic.Tauto

public section

namespace ForestCorrelations

open Edge.Scalar

universe u v

/-- Theorem 1.2 follows from the three-terminal excess bound. -/
theorem edgeBound_of_excess (hExcess : Excess.{u, v}) : EdgeBound.{u, v} := by
  classical
  obtain ⟨ε, hε, huniq, hlo, hhi, hc₁, hc₂⟩ := edgeBound_real_part
  refine ⟨ε, hε, huniq, hlo, hhi, hc₁, hc₂, ?_⟩
  intro V E _ _ G w hw e f hef
  have hC : 1 ≤ 1 + ε := le_add_of_nonneg_right hε.1.le
  by_cases he : w e = 0
  · exact edge_bound_degenerate G w hw hef (Or.inl he) (zero_le_one.trans hC)
  by_cases hf : w f = 0
  · exact edge_bound_degenerate G w hw hef (Or.inr (Or.inl hf)) (zero_le_one.trans hC)
  by_cases hdisjoint : [G.src e, G.dst e, G.src f, G.dst f].Nodup
  · exact edge_bound_disjoint_of_excess G w hExcess hw hε hdisjoint
      (lt_of_le_of_ne (hw e) (Ne.symm he)) (lt_of_le_of_ne (hw f) (Ne.symm hf))
  · have hcommon : G.src e = G.src f ∨ G.src e = G.dst f ∨
        G.dst e = G.src f ∨ G.dst e = G.dst f := by
      by_contra! h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      exact hdisjoint (by simp [G.loopless e, G.loopless f, h₁, h₂, h₃, h₄])
    have hnegative : prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
        prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
      rcases hcommon with h | h | h | h
      · exact edge_negative_of_incident G hef (Or.inl rfl) (Or.inl h.symm) w hw
      · exact edge_negative_of_incident G hef (Or.inl rfl) (Or.inr h.symm) w hw
      · exact edge_negative_of_incident G hef (Or.inr rfl) (Or.inl h.symm) w hw
      · exact edge_negative_of_incident G hef (Or.inr rfl) (Or.inr h.symm) w hw
    apply hnegative.trans
    have hfirst := mul_le_mul_of_nonneg_right hC (prob_nonneg G w hw (fun F => e ∈ F))
    rw [one_mul] at hfirst
    exact mul_le_mul_of_nonneg_right hfirst (prob_nonneg G w hw _)

end ForestCorrelations
