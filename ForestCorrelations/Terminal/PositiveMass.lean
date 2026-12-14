module

public import ForestCorrelations.Terminal.ThreeMasses
public import ForestCorrelations.Terminal.PositiveWitness

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

/-- The standalone terminal-pair sector has positive mass exactly when the
pair is positively connected outside the third terminal. -/
theorem three_pair_bc_pos_iff_reach {a b c : V} (habc : [a,b,c].Nodup)
    (hw : ∀ e, 0 ≤ w e) : 0 < W G w {a,b,c} {b,c} ∅ ↔ Reach G w {a} b c := by
  classical
  obtain ⟨hab, hac, _⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using habc
  obtain ⟨_, _, _, hz, _⟩ := three_masses G w habc
  rw [hz, mass_pos_iff G w hw]
  constructor
  · rintro ⟨F, _, ⟨hAB, _, hBC⟩, hwF⟩
    refine reach_of_positive_conn_avoiding G w hwF ?_ hBC (conn_refl G F b)
    intro z hz
    have : z = a := Finset.mem_singleton.mp hz
    subst z
    exact fun h => hAB (conn_symm G h)
  · intro hbc
    obtain ⟨F, hF, hwF, hisolated, hconn⟩ := exists_positive_forest_outside G w {a}
    exact ⟨F, hF, ⟨fun h => hab (hisolated a b (by simp) h),
      fun h => hac (hisolated a c (by simp) h), (hconn b c hbc.1 hbc.2.1).mpr hbc⟩, hwF⟩

/-- A positive three-terminal mass means all three vertices lie in a common
positive component of the original network. -/
theorem three_mass_pos_iff_reach {a b c : V} (habc : [a,b,c].Nodup) (hw : ∀ e, 0 ≤ w e) :
    0 < W G w {a,b,c} {a,b,c} ∅ ↔ Reach G w ∅ a b ∧ Reach G w ∅ a c := by
  classical
  obtain ⟨_, _, _, _, ht⟩ := three_masses G w habc
  rw [ht, mass_pos_iff G w hw]
  constructor
  · rintro ⟨F, _, ⟨hab, hac, _⟩, hwF⟩
    have hS : ∀ z ∈ (∅ : Finset V), ¬ Conn G F a z := fun z hz => (Finset.notMem_empty z hz).elim
    exact ⟨reach_of_positive_conn_avoiding G w hwF hS hab (conn_refl G F a),
      reach_of_positive_conn_avoiding G w hwF hS hac (conn_refl G F a)⟩
  · rintro ⟨hab, hac⟩
    obtain ⟨F, hF, hwF, _, hconn⟩ := exists_positive_forest_outside G w ∅
    have hab' := (hconn _ _ hab.1 hab.2.1).mpr hab
    have hac' := (hconn _ _ hac.1 hac.2.1).mpr hac
    exact ⟨F, hF, ⟨hab', hac', conn_trans G (conn_symm G hab') hac'⟩, hwF⟩

/-- Together the positive three-terminal and pair masses express the
strictness witness in Theorem 1.1. -/
theorem association_witness_iff_masses {a b c : V} (habc : [a,b,c].Nodup)
    (hw : ∀ e, 0 ≤ w e) :
    Witness G w {a} {b,c} {a} ↔
      0 < W G w {a,b,c} {a,b,c} ∅ ∧ 0 < W G w {a,b,c} {b,c} ∅ := by
  classical
  rw [three_mass_pos_iff_reach G w habc hw, three_pair_bc_pos_iff_reach G w habc hw]
  have hcrit := witness_pair_adjacent_iff G w (S := ∅) (a := a) (b := b) (c := c) (by simp)
  rw [Finset.insert_empty] at hcrit
  rw [hcrit]
  constructor
  · rintro ⟨hbc, hba⟩
    have hab := reach_symm G w hba
    exact ⟨⟨hab, reach_trans G w hab
      (reach_mono_deleted G w (Finset.empty_subset _) hbc)⟩, hbc⟩
  · rintro ⟨⟨hab, _⟩, hbc⟩
    exact ⟨hbc, reach_symm G w hab⟩

/-- Theorem 1.1 follows from the triple excess and its strictness criterion. -/
theorem association_of_excess (h : Excess.{u, v}) : Association.{u, v} := by
  classical
  apply association_of_distinct
  intro V E _ _ G w hw a b c habc
  obtain ⟨hN, hN_strict⟩ := h G w hw a b c habc
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using habc
  have hzero (hZ : W G w {a,b,c} {b,c} ∅ = 0) : N G w {a,b,c} a b c = 0 := by
    apply le_antisymm _ hN
    apply le_of_not_gt
    intro hpos
    obtain ⟨x, hx, hc, htouch⟩ := hN_strict.mp hpos
    have hwit : Witness G w {a,b,c} ∅ {b,c} := by
      refine ⟨x, hx, hc, fun v hv => htouch v ?_⟩
      exact Finset.mem_insert_of_mem hv
    have hr := reach_from_shared_component G w (S := {a}) (T := {a,b,c})
      (by simp) (by simp [Ne.symm hab]) (by simp [Ne.symm hac]) hwit
    exact ((three_pair_bc_pos_iff_reach G w habc hw).mpr hr).ne' hZ
  refine ⟨association_distinct_of_nonneg_excess G w hw habc hN, ?_⟩
  obtain ⟨hd, hx, hy, hz, ht⟩ := three_masses G w habc
  have hstrict := triple_probability_strict_iff G w
    (fun F => Conn G F a b) (fun F => Conn G F a c) (fun F => Conn G F b c) hw
    (fun _ h₁ h₂ => conn_trans G (conn_symm G h₁) h₂)
    (fun _ h₁ h₂ => conn_trans G h₁ h₂)
    (fun _ h₁ h₂ => conn_trans G h₁ (conn_symm G h₂))
    ⟨fun h => hab ((conn_empty_iff G _ _).mp h), fun h => hac ((conn_empty_iff G _ _).mp h),
      fun h => hbc ((conn_empty_iff G _ _).mp h)⟩
  dsimp only at hstrict
  rw [← hd, ← hx, ← hy, ← hz, ← ht] at hstrict
  exact (hstrict hN hzero).trans (association_witness_iff_masses G w habc hw).symm

end ForestCorrelations
