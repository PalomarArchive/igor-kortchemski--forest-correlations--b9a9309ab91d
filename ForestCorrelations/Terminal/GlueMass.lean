module

public import ForestCorrelations.Terminal.GlueTwoBlocks
import ForestCorrelations.Kernel.Choices
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact forest masses for two pieces glued along terminals -/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations
namespace Glue

universe u v
variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

private theorem forest_subset {F K : Finset E} (hsub : F ⊆ K) (hK : IsForest G K) :
    IsForest G F := by
  intro e he hbad
  apply hK e (hsub he)
  exact conn_mono G (fun f hf => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hf).1, hsub (Finset.mem_erase.mp hf).2⟩) hbad

private def pairMass (L₁ L₂ : Finset E) (R : Finset E → Finset E → Prop) : ℝ :=
  ∑ F₁ ∈ L₁.powerset, ∑ F₂ ∈ L₂.powerset,
    if IsForest G F₁ ∧ IsForest G F₂ ∧ R F₁ F₂ then (∏ e ∈ F₁, w e) * (∏ e ∈ F₂, w e) else 0

private theorem massOn_union_eq_pairMass {L₁ L₂ : Finset E} (hdisj : Disjoint L₁ L₂)
    (A : Finset E → Prop) (R : Finset E → Finset E → Prop)
    (htrace : ∀ F₁ ⊆ L₁, ∀ F₂ ⊆ L₂, IsForest G F₁ → IsForest G F₂ →
      (IsForest G (F₁ ∪ F₂) ∧ A (F₁ ∪ F₂) ↔ R F₁ F₂)) :
    massOn G w (L₁ ∪ L₂) A = pairMass G w L₁ L₂ R := by
  unfold massOn pairMass
  rw [sum_powerset_union_split hdisj]
  apply Finset.sum_congr rfl
  intro F₁ hF₁
  apply Finset.sum_congr rfl
  intro F₂ hF₂
  rw [Finset.prod_union (disjoint_of_subset (Finset.mem_powerset.mp hF₁) (Finset.mem_powerset.mp hF₂) hdisj)]
  congr 1
  apply propext
  constructor
  · intro h
    have hh₁ := forest_subset G Finset.subset_union_left h.1
    have hh₂ := forest_subset G Finset.subset_union_right h.1
    exact ⟨hh₁, hh₂, (htrace F₁ (Finset.mem_powerset.mp hF₁) F₂ (Finset.mem_powerset.mp hF₂) hh₁ hh₂).mp h⟩
  · rintro ⟨hh₁, hh₂, h⟩
    exact (htrace F₁ (Finset.mem_powerset.mp hF₁) F₂ (Finset.mem_powerset.mp hF₂) hh₁ hh₂).mpr h

private theorem pairMass_product (L₁ L₂ : Finset E) (A B : Finset E → Prop) :
    pairMass G w L₁ L₂ (fun F₁ F₂ => A F₁ ∧ B F₂) = massOn G w L₁ A * massOn G w L₂ B := by
  unfold pairMass massOn
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro F₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F₂ _
  by_cases h₁ : IsForest G F₁ ∧ A F₁ <;> by_cases h₂ : IsForest G F₂ ∧ B F₂
  · simp [h₁.1, h₁.2, h₂.1, h₂.2]
  · have hh : ¬ (IsForest G F₁ ∧ IsForest G F₂ ∧ A F₁ ∧ B F₂) :=
      fun h => h₂ ⟨h.2.1, h.2.2.2⟩
    simp [hh, h₂]
  · have hh : ¬ (IsForest G F₁ ∧ IsForest G F₂ ∧ A F₁ ∧ B F₂) :=
      fun h => h₁ ⟨h.1, h.2.2.1⟩
    simp [hh, h₁]
  · have hh : ¬ (IsForest G F₁ ∧ IsForest G F₂ ∧ A F₁ ∧ B F₂) :=
      fun h => h₁ ⟨h.1, h.2.2.1⟩
    simp [hh, h₁]

private theorem pairMass_or (L₁ L₂ : Finset E) (A B : Finset E → Finset E → Prop)
    (hne : ∀ F₁ F₂, A F₁ F₂ → B F₁ F₂ → False) :
    pairMass G w L₁ L₂ (fun F₁ F₂ => A F₁ F₂ ∨ B F₁ F₂) =
      pairMass G w L₁ L₂ A + pairMass G w L₁ L₂ B := by
  simp only [pairMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F₁ _
  apply Finset.sum_congr rfl
  intro F₂ _
  by_cases h₁ : IsForest G F₁
  · by_cases h₂ : IsForest G F₂
    · by_cases hA : A F₁ F₂
      · have hB : ¬ B F₁ F₂ := hne F₁ F₂ hA
        simp [h₁, h₂, hA, hB]
      · simp [h₁, h₂, hA]
    · simp [h₂]
  · simp [h₁]

private theorem massOn_or (L : Finset E) (A B : Finset E → Prop)
    (hne : ∀ F, A F → B F → False) :
    massOn G w L (fun F => A F ∨ B F) = massOn G w L A + massOn G w L B := by
  simp only [massOn, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hF : IsForest G F
  · by_cases hA : A F
    · have hB : ¬ B F := hne F hA
      simp [hF, hA, hB]
    · simp [hF, hA]
  · simp [hF]

private theorem disconnectedTrace_not_conn {T : Finset V} {F : Finset E} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (h : DisconnectedTrace G T F) :
    ¬ Conn G F a b := fun hconn => hab ((h a ha b hb).mp hconn)

private theorem pairTrace_conn {T : Finset V} {F : Finset E} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (h : SinglePairTrace G T a b F) : Conn G F a b :=
  (h a ha b hb).mpr (Or.inr ⟨by simp, by simp⟩)

private theorem pairTrace_not_conn {T : Finset V} {F : Finset E} {a b i j : V}
    (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) (hn : i ∉ ({a,b} : Finset V) ∨ j ∉ ({a,b} : Finset V))
    (h : SinglePairTrace G T a b F) : ¬ Conn G F i j := by
  intro hconn
  rcases (h i hi j hj).mp hconn with heq | ⟨hni, hnj⟩
  · exact hij heq
  · exact hn.elim (fun h => h hni) (fun h => h hnj)

/-- The discrete mass is the product of the two discrete masses. -/
theorem massOn_disconnected_union {T : Finset V} {L₁ L₂ : Finset E}
    (hdisj : Disjoint L₁ L₂) (hshared : SharedEndpointsIn G T L₁ L₂) :
    massOn G w (L₁ ∪ L₂) (DisconnectedTrace G T) =
      massOn G w L₁ (DisconnectedTrace G T) * massOn G w L₂ (DisconnectedTrace G T) := by
  rw [massOn_union_eq_pairMass G w hdisj _ (fun F₁ F₂ => DisconnectedTrace G T F₁ ∧
    DisconnectedTrace G T F₂), pairMass_product]
  intro F₁ h₁ F₂ h₂ hF₁ hF₂
  have hs := sharedEndpointsIn_subset G h₁ h₂ hshared
  rw [disconnectedTrace_union_iff G hs]
  exact ⟨And.right, fun hh => ⟨isForest_union_of_disconnectedTrace_right G hs
    (disjoint_of_subset h₁ h₂ hdisj) hF₁ hF₂ hh.2, hh⟩⟩

/-- The two ways of obtaining one exact pair give an additive mass formula. -/
theorem massOn_singlePair_union {T : Finset V} {L₁ L₂ : Finset E} {a b : V}
    (hdisj : Disjoint L₁ L₂) (hshared : SharedEndpointsIn G T L₁ L₂)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    massOn G w (L₁ ∪ L₂) (SinglePairTrace G T a b) =
      massOn G w L₁ (SinglePairTrace G T a b) * massOn G w L₂ (DisconnectedTrace G T) +
      massOn G w L₁ (DisconnectedTrace G T) * massOn G w L₂ (SinglePairTrace G T a b) := by
  rw [massOn_union_eq_pairMass G w hdisj _ (fun F₁ F₂ =>
    (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
    (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂)), pairMass_or, pairMass_product, pairMass_product]
  · intro F₁ _ hp hd
    exact disconnectedTrace_not_conn G ha hb hab hd.1 (pairTrace_conn G ha hb hp.1)
  · intro F₁ h₁ F₂ h₂ hF₁ hF₂
    have hs := sharedEndpointsIn_subset G h₁ h₂ hshared
    have hd := disjoint_of_subset h₁ h₂ hdisj
    refine ⟨isForest_singlePairTrace_union_forward G hs hd ha hb hab, fun h => ⟨?_, singlePairTrace_union_backward G hs h⟩⟩
    rcases h with ⟨_, hh⟩ | ⟨hh, _⟩
    · exact isForest_union_of_disconnectedTrace_right G hs hd hF₁ hF₂ hh
    · exact isForest_union_of_disconnectedTrace_left G hs hd hF₁ hF₂ hh

private theorem triple_trace_flags {T : Finset V} {a b c : V} (F : Finset E)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (DisconnectedTrace G T F → ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F b c) ∧
    (SinglePairTrace G T a b F → Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F b c) ∧
    (SinglePairTrace G T a c F → ¬ Conn G F a b ∧ Conn G F a c ∧ ¬ Conn G F b c) ∧
    (SinglePairTrace G T b c F → ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ Conn G F b c) ∧
    (TripleTrace G T a b c F → Conn G F a b ∧ Conn G F a c ∧ Conn G F b c) := by
  refine ⟨fun h => ⟨disconnectedTrace_not_conn G ha hb hab h,
    disconnectedTrace_not_conn G ha hc hac h, disconnectedTrace_not_conn G hb hc hbc h⟩,
    ?_, ?_, ?_, ?_⟩
  · intro h
    have hn : c ∉ ({a,b} : Finset V) := by simp [Ne.symm hac, Ne.symm hbc]
    exact ⟨pairTrace_conn G ha hb h, pairTrace_not_conn G ha hc hac (Or.inr hn) h,
      pairTrace_not_conn G hb hc hbc (Or.inr hn) h⟩
  · intro h
    have hn : b ∉ ({a,c} : Finset V) := by simp [Ne.symm hab, hbc]
    exact ⟨pairTrace_not_conn G ha hb hab (Or.inr hn) h, pairTrace_conn G ha hc h,
      pairTrace_not_conn G hb hc hbc (Or.inl hn) h⟩
  · intro h
    have hn : a ∉ ({b,c} : Finset V) := by simp [hab, hac]
    exact ⟨pairTrace_not_conn G ha hb hab (Or.inl hn) h, pairTrace_not_conn G ha hc hac (Or.inl hn) h,
      pairTrace_conn G hb hc h⟩
  · intro h
    exact ⟨(h a ha b hb).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩)),
      (h a ha c hc).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩)),
      (h b hb c hc).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩))⟩

private theorem twoPair_trace_flags {T : Finset V} {a b c d : V} (F : Finset E)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d) :
    (DisconnectedTrace G T F → ¬ Conn G F a b ∧ ¬ Conn G F c d) ∧
    (SinglePairTrace G T a b F → Conn G F a b ∧ ¬ Conn G F c d) ∧
    (SinglePairTrace G T c d F → ¬ Conn G F a b ∧ Conn G F c d) ∧
    (TwoPairTrace G T a b c d F → Conn G F a b ∧ Conn G F c d) := by
  refine ⟨fun h => ⟨disconnectedTrace_not_conn G ha hb hab h, disconnectedTrace_not_conn G hc hd hcd h⟩,
    ?_, ?_, ?_⟩
  · intro h
    have hn : c ∉ ({a,b} : Finset V) := by simp [Ne.symm hac, Ne.symm hbc]
    exact ⟨pairTrace_conn G ha hb h, pairTrace_not_conn G hc hd hcd (Or.inl hn) h⟩
  · intro h
    have hn : a ∉ ({c,d} : Finset V) := by simp [hac, had]
    exact ⟨pairTrace_not_conn G ha hb hab (Or.inl hn) h, pairTrace_conn G hc hd h⟩
  · intro h
    exact ⟨(h a ha b hb).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩)),
      (h c hc d hd).mpr (Or.inr (Or.inr ⟨by simp, by simp⟩))⟩

/-- The triple mass consists of its two intact-piece terms and six ordered pair terms. -/
theorem massOn_triple_union {T : Finset V} {L₁ L₂ : Finset E} {a b c : V}
    (hdisj : Disjoint L₁ L₂) (hshared : SharedEndpointsIn G T L₁ L₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hdist : [a,b,c].Nodup) :
    let D L := massOn G w L (DisconnectedTrace G T)
    let X L := massOn G w L (SinglePairTrace G T a b)
    let Y L := massOn G w L (SinglePairTrace G T a c)
    let Z L := massOn G w L (SinglePairTrace G T b c)
    let M L := massOn G w L (TripleTrace G T a b c)
    M (L₁ ∪ L₂) = M L₁ * D L₂ + D L₁ * M L₂ + X L₁ * Y L₂ + Y L₁ * X L₂ +
      X L₁ * Z L₂ + Z L₁ * X L₂ + Y L₁ * Z L₂ + Z L₁ * Y L₂ := by
  dsimp only
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using hdist
  rw [massOn_union_eq_pairMass G w hdisj _ (TripleGluing G T a b c)]
  · unfold TripleGluing
    rw [pairMass_or, pairMass_or, pairMass_or, pairMass_or]
    · simp only [pairMass_product]
      rw [massOn_or, massOn_or, massOn_or]
      · simp only [mul_add]
        ac_rfl
      all_goals
        intro F hp hq
        have ⟨_, hAB, hAC, hBC, _⟩ := triple_trace_flags G F ha hb hc hab hac hbc
        first
        | exact (hAC hq).1 (hAB hp).1
        | exact (hBC hq).1 (hAB hp).1
        | exact (hBC hq).2.1 (hAC hp).2.1
    all_goals
      intro F₁ F₂ hp hq
      have ⟨hD, hAB, hAC, hBC, hT⟩ := triple_trace_flags G F₁ ha hb hc hab hac hbc
      first
      | rcases hq with ⟨hd, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hz, _⟩
        · exact (hD hd).1 (hT hp.1).1
        · exact (hAB hx).2.1 (hT hp.1).2.1
        · exact (hAC hy).1 (hT hp.1).1
        · exact (hBC hz).1 (hT hp.1).1
      | rcases hq with ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨hz, _⟩
        · exact (hD hp.1).1 (hAB hx).1
        · exact (hD hp.1).2.1 (hAC hy).2.1
        · exact (hD hp.1).2.2 (hBC hz).2.2
      | rcases hq with ⟨hy, _⟩ | ⟨hz, _⟩
        · exact (hAC hy).1 (hAB hp.1).1
        · exact (hBC hz).1 (hAB hp.1).1
      | exact (hBC hq.1).2.1 (hAC hp.1).2.1
  · intro F₁ h₁ F₂ h₂ hF₁ hF₂
    exact isForest_tripleTrace_union_iff G (sharedEndpointsIn_subset G h₁ h₂ hshared)
      (disjoint_of_subset h₁ h₂ hdisj) ha hb hc hdist hF₁ hF₂

/-- The two-pair mass consists of its two intact-piece terms and two ordered pair terms. -/
theorem massOn_twoPair_union {T : Finset V} {L₁ L₂ : Finset E} {a b c d : V}
    (hdisj : Disjoint L₁ L₂) (hshared : SharedEndpointsIn G T L₁ L₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hdist : [a,b,c,d].Nodup) :
    let D L := massOn G w L (DisconnectedTrace G T)
    let X L := massOn G w L (SinglePairTrace G T a b)
    let Y L := massOn G w L (SinglePairTrace G T c d)
    let M L := massOn G w L (TwoPairTrace G T a b c d)
    M (L₁ ∪ L₂) = M L₁ * D L₂ + D L₁ * M L₂ + X L₁ * Y L₂ + Y L₁ * X L₂ := by
  dsimp only
  obtain ⟨hab, hac, had, hbc, _, hcd⟩ :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by simpa [and_assoc] using hdist
  rw [massOn_union_eq_pairMass G w hdisj _ (TwoPairGluing G T a b c d)]
  · unfold TwoPairGluing
    rw [pairMass_or, pairMass_or, pairMass_or]
    · simp only [pairMass_product]
      ac_rfl
    all_goals
      intro F₁ F₂ hp hq
      have ⟨hD, hAB, hCD, hT⟩ := twoPair_trace_flags G F₁ ha hb hc hd hab hac had hbc hcd
      first
      | rcases hq with ⟨hd, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩
        · exact (hD hd).1 (hT hp.1).1
        · exact (hAB hx).2 (hT hp.1).2
        · exact (hCD hy).1 (hT hp.1).1
      | rcases hq with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact (hD hp.1).1 (hAB hx).1
        · exact (hD hp.1).2 (hCD hy).2
      | exact (hCD hq.1).1 (hAB hp.1).1
  · intro F₁ h₁ F₂ h₂ hF₁ hF₂
    exact isForest_twoPairTrace_union_iff G (sharedEndpointsIn_subset G h₁ h₂ hshared)
      (disjoint_of_subset h₁ h₂ hdisj) ha hb hc hd hdist hF₁ hF₂

end Glue
end ForestCorrelations
