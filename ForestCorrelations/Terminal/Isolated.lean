module

public import ForestCorrelations.Terminal.ThreeMasses
public import ForestCorrelations.Forest.Positive

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

/-- The empty forest gives a unit contribution to the all-separated mass. -/
theorem separated_mass_one_le (T : Finset V) (hw : ∀ e, 0 ≤ w e) :
    1 ≤ W G w T ∅ ∅ := by
  apply one_le_mass G w hw
  intro i _ j _
  simp [conn_empty_iff]

theorem separated_mass_pos (T : Finset V) (hw : ∀ e, 0 ≤ w e) :
    0 < W G w T ∅ ∅ :=
  lt_of_lt_of_le zero_lt_one (separated_mass_one_le G w T hw)

/-- An exact terminal sector requiring a connection from an isolated
vertex to another vertex has mass zero. -/
theorem W_zero_of_isolated {T A B : Finset V} {a b : V} (hab : a ≠ b)
    (ha : a ∈ T) (hb : b ∈ T) (hblock : (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B))
    (hw : ∀ e, 0 ≤ w e) (hisolated : ∀ e, G.src e = a ∨ G.dst e = a → w e = 0) :
    W G w T A B = 0 := by
  classical
  unfold W
  apply le_antisymm _ (mass_nonneg G w hw _)
  by_contra! hpos
  obtain ⟨F, _, hF, hwF⟩ := (mass_pos_iff G w hw _).mp hpos
  have hconn := (hF a ha b hb).mpr (Or.inr hblock)
  have hsub : F ⊆ positiveLabels G w {a} := by
    intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, hwF e he, ?_, ?_⟩
    · intro he'
      exact (hwF e he).ne' (hisolated e (Or.inl (Finset.mem_singleton.mp he')))
    · intro he'
      exact (hwF e he).ne' (hisolated e (Or.inr (Finset.mem_singleton.mp he')))
  rcases conn_of_positiveLabels_excluded G w (conn_mono G hsub hconn) with eq | h
  · exact hab eq
  · exact h.1 (by simp)

/-- The triple excess vanishes when its first terminal has no positive labels. -/
theorem N_zero_of_isolated {T : Finset V} {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hisolated : ∀ e, G.src e = a ∨ G.dst e = a → w e = 0) :
    N G w T a b c = 0 := by
  have hAB : W G w T {a,b} ∅ = 0 :=
    W_zero_of_isolated G w hab ha hb (Or.inl ⟨by simp, by simp⟩) hw hisolated
  have hAC : W G w T {a,c} ∅ = 0 :=
    W_zero_of_isolated G w hac ha hc (Or.inl ⟨by simp, by simp⟩) hw hisolated
  have hABC : W G w T {a,b,c} ∅ = 0 :=
    W_zero_of_isolated G w hab ha hb (Or.inl ⟨by simp, by simp⟩) hw hisolated
  simp [N, hAB, hAC, hABC]

/-- The two-pair excess vanishes when its first terminal has no positive labels. -/
theorem P_zero_of_isolated {T : Finset V} {a b c d : V} (hab : a ≠ b)
    (ha : a ∈ T) (hb : b ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hisolated : ∀ e, G.src e = a ∨ G.dst e = a → w e = 0) :
    P G w T a b c d = 0 := by
  have hAB : W G w T {a,b} ∅ = 0 :=
    W_zero_of_isolated G w hab ha hb (Or.inl ⟨by simp, by simp⟩) hw hisolated
  have hABCD : W G w T {a,b} {c,d} = 0 :=
    W_zero_of_isolated G w hab ha hb (Or.inl ⟨by simp, by simp⟩) hw hisolated
  simp [P, hAB, hABCD]

end ForestCorrelations
