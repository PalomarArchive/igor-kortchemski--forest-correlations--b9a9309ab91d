module

public import ForestCorrelations.Terminal.GlueForest
import Mathlib.Tactic.Tauto

/-! # Exact triple and two-pair traces when gluing labelled forests -/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations
namespace Glue

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The displayed blocks are the only possible nonsingleton terminal blocks. -/
def BlockTrace (T A B : Finset V) (F : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, Conn G F i j ↔ i = j ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)

/-- The exact triple-block trace, retaining every additional terminal as a singleton. -/
abbrev TripleTrace (T : Finset V) (a b c : V) (F : Finset E) : Prop :=
  BlockTrace G T {a,b,c} ∅ F

/-- The exact trace with two specified pair blocks. -/
abbrev TwoPairTrace (T : Finset V) (a b c d : V) (F : Finset E) : Prop :=
  BlockTrace G T {a,b} {c,d} F

private def blockRel (A B : Finset V) (i j : V) : Prop :=
  i = j ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)

private theorem blockRel_equivalence {A B : Finset V} (hAB : Disjoint A B) :
    Equivalence (blockRel A B) := by
  have hno {i : V} (ha : i ∈ A) (hb : i ∈ B) : False := Finset.disjoint_left.mp hAB ha hb
  constructor
  · intro _
    exact Or.inl rfl
  · rintro i j (rfl | ⟨hi, hj⟩ | ⟨hi, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hj, hi⟩)
    · exact Or.inr (Or.inr ⟨hj, hi⟩)
  · intro i j k hij hjk
    rcases hij with rfl | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hjk
    · rcases hjk with rfl | ⟨_, hk⟩ | ⟨hj', _⟩
      · exact Or.inr (Or.inl ⟨hi, hj⟩)
      · exact Or.inr (Or.inl ⟨hi, hk⟩)
      · exact (hno hj hj').elim
    · rcases hjk with rfl | ⟨hj', _⟩ | ⟨_, hk⟩
      · exact Or.inr (Or.inr ⟨hi, hj⟩)
      · exact (hno hj' hj).elim
      · exact Or.inr (Or.inr ⟨hi, hk⟩)

private theorem conn_pair {F : Finset E} {a b i j : V} (h : Conn G F a b)
    (hi : i ∈ ({a,b} : Finset V)) (hj : j ∈ ({a,b} : Finset V)) : Conn G F i j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact conn_refl G _ _
  · exact h
  · exact conn_symm G h
  · exact conn_refl G _ _

private theorem eq_of_not_conn_pair {F : Finset E} {a b i j : V} (h : ¬ Conn G F a b)
    (hi : i ∈ ({a,b} : Finset V)) (hj : j ∈ ({a,b} : Finset V)) (hij : Conn G F i j) : i = j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rfl
  · exact (h hij).elim
  · exact (h (conn_symm G hij)).elim
  · rfl

private theorem conn_triple {F : Finset E} {a b c i j : V} (hab : Conn G F a b)
    (hac : Conn G F a c) (hi : i ∈ ({a,b,c} : Finset V)) (hj : j ∈ ({a,b,c} : Finset V)) :
    Conn G F i j := by
  have connected_to_base k (hk : k ∈ ({a,b,c} : Finset V)) : Conn G F a k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact conn_refl G _ _
    · exact hab
    · exact hac
  exact conn_trans G (conn_symm G (connected_to_base i hi)) (connected_to_base j hj)

private theorem conn_of_piece_bounds_on_terminals {T A B : Finset V} {F₁ F₂ : Finset E}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hAB : Disjoint A B)
    (h₁ : ∀ i ∈ T, ∀ j ∈ T, Conn G F₁ i j → blockRel A B i j)
    (h₂ : ∀ i ∈ T, ∀ j ∈ T, Conn G F₂ i j → blockRel A B i j) :
    ∀ i ∈ T, ∀ j ∈ T, Conn G (F₁ ∪ F₂) i j → blockRel A B i j := by
  have e := blockRel_equivalence hAB
  have hclosed {i j : V} (hterm : TerminalPieceConn G T F₁ F₂ i j) : blockRel A B i j := by
    unfold TerminalPieceConn at hterm
    induction hterm with
    | rel x y h => exact h.2.2.elim (h₁ x h.1 y h.2.1) (h₂ x h.1 y h.2.1)
    | refl x => exact e.refl x
    | symm _ _ _ ih => exact e.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact e.trans ih₁ ih₂
  exact fun _ hi _ hj h => hclosed ((conn_union_terminals_iff G hshared hi hj).mp h)

private theorem trace_refines_triple_flags {T : Finset V} {a b c : V} {F : Finset E}
    (hRef : ∀ i ∈ T, ∀ j ∈ T, Conn G F i j → blockRel {a,b,c} ∅ i j) :
    ∀ i ∈ T, ∀ j ∈ T, Conn G F i j ↔ i = j ∨
      (Conn G F a b ∧ (i ∈ ({a,b} : Finset V) ∧ j ∈ ({a,b} : Finset V))) ∨
      (Conn G F a c ∧ (i ∈ ({a,c} : Finset V) ∧ j ∈ ({a,c} : Finset V))) ∨
      (Conn G F b c ∧ (i ∈ ({b,c} : Finset V) ∧ j ∈ ({b,c} : Finset V))) := by
  intro i hi j hj
  constructor
  · intro hij
    rcases hRef i hi j hj hij with h | ⟨hi', hj'⟩ | ⟨hi', _⟩
    · exact Or.inl h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
      rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hij, by simp, by simp⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hij, by simp, by simp⟩))
      · exact Or.inr (Or.inl ⟨conn_symm G hij, by simp, by simp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨hij, by simp, by simp⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨conn_symm G hij, by simp, by simp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨conn_symm G hij, by simp, by simp⟩))
      · exact Or.inl rfl
    · exact (Finset.notMem_empty _ hi').elim
  · rintro (rfl | ⟨h, hi', hj'⟩ | ⟨h, hi', hj'⟩ | ⟨h, hi', hj'⟩)
    · exact conn_refl G _ _
    · exact conn_pair G h hi' hj'
    · exact conn_pair G h hi' hj'
    · exact conn_pair G h hi' hj'

private theorem piece_triple_cases {T : Finset V} {a b c : V} {F : Finset E}
    (hRef : ∀ i ∈ T, ∀ j ∈ T, Conn G F i j → blockRel {a,b,c} ∅ i j) :
    DisconnectedTrace G T F ∨ SinglePairTrace G T a b F ∨ SinglePairTrace G T a c F ∨
      SinglePairTrace G T b c F ∨ TripleTrace G T a b c F := by
  by_cases hab : Conn G F a b
  · by_cases hac : Conn G F a c
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      intro i hi j hj
      refine ⟨hRef i hi j hj, ?_⟩
      rintro (rfl | ⟨hi', hj'⟩ | ⟨hi', _⟩)
      · exact conn_refl G _ _
      · exact conn_triple G hab hac hi' hj'
      · exact (Finset.notMem_empty _ hi').elim
    · have hbc : ¬ Conn G F b c := fun hc => hac (conn_trans G hab hc)
      refine Or.inr (Or.inl fun i hi j hj => ?_)
      simpa only [hab, hac, hbc, true_and, false_and, or_false] using
        trace_refines_triple_flags G hRef i hi j hj
  · by_cases hac : Conn G F a c
    · have hbc : ¬ Conn G F b c := fun hc => hab (conn_trans G hac (conn_symm G hc))
      refine Or.inr (Or.inr (Or.inl fun i hi j hj => ?_))
      simpa only [hab, hac, hbc, true_and, false_and, false_or, or_false] using
        trace_refines_triple_flags G hRef i hi j hj
    · by_cases hbc : Conn G F b c
      · refine Or.inr (Or.inr (Or.inr (Or.inl fun i hi j hj => ?_)))
        simpa only [hab, hac, hbc, true_and, false_and, false_or] using
          trace_refines_triple_flags G hRef i hi j hj
      · refine Or.inl fun i hi j hj => ?_
        simpa only [hab, hac, hbc, false_and, or_false] using
          trace_refines_triple_flags G hRef i hi j hj

private theorem trace_refines_two_pair_flags {T : Finset V} {a b c d : V} {F : Finset E}
    (hRef : ∀ i ∈ T, ∀ j ∈ T, Conn G F i j → blockRel {a,b} {c,d} i j) :
    ∀ i ∈ T, ∀ j ∈ T, Conn G F i j ↔ i = j ∨
      (Conn G F a b ∧ i ∈ ({a,b} : Finset V) ∧ j ∈ ({a,b} : Finset V)) ∨
      (Conn G F c d ∧ i ∈ ({c,d} : Finset V) ∧ j ∈ ({c,d} : Finset V)) := by
  intro i hi j hj
  constructor
  · intro hij
    rcases hRef i hi j hj hij with h | ⟨hi', hj'⟩ | ⟨hi', hj'⟩
    · exact Or.inl h
    · by_cases hab : Conn G F a b
      · exact Or.inr (Or.inl ⟨hab, hi', hj'⟩)
      · exact Or.inl (eq_of_not_conn_pair G hab hi' hj' hij)
    · by_cases hcd : Conn G F c d
      · exact Or.inr (Or.inr ⟨hcd, hi', hj'⟩)
      · exact Or.inl (eq_of_not_conn_pair G hcd hi' hj' hij)
  · rintro (rfl | ⟨h, hi', hj'⟩ | ⟨h, hi', hj'⟩)
    · exact conn_refl G _ _
    · exact conn_pair G h hi' hj'
    · exact conn_pair G h hi' hj'

private theorem piece_two_pair_cases {T : Finset V} {a b c d : V} {F : Finset E}
    (hRef : ∀ i ∈ T, ∀ j ∈ T, Conn G F i j → blockRel {a,b} {c,d} i j) :
    DisconnectedTrace G T F ∨ SinglePairTrace G T a b F ∨ SinglePairTrace G T c d F ∨
      TwoPairTrace G T a b c d F := by
  by_cases hab : Conn G F a b <;> by_cases hcd : Conn G F c d
  · refine Or.inr (Or.inr (Or.inr fun i hi j hj => ?_))
    simpa only [hab, hcd, true_and] using trace_refines_two_pair_flags G hRef i hi j hj
  · refine Or.inr (Or.inl fun i hi j hj => ?_)
    simpa only [hab, hcd, true_and, false_and, or_false] using trace_refines_two_pair_flags G hRef i hi j hj
  · refine Or.inr (Or.inr (Or.inl fun i hi j hj => ?_))
    simpa only [hab, hcd, true_and, false_and, false_or] using trace_refines_two_pair_flags G hRef i hi j hj
  · refine Or.inl fun i hi j hj => ?_
    simpa only [hab, hcd, false_and, or_false] using trace_refines_two_pair_flags G hRef i hi j hj

/-- The compatible pairs of piece traces that form one exact triple block. -/
def TripleGluing (T : Finset V) (a b c : V) (F₁ F₂ : Finset E) : Prop :=
  (TripleTrace G T a b c F₁ ∧ DisconnectedTrace G T F₂) ∨
    (DisconnectedTrace G T F₁ ∧ TripleTrace G T a b c F₂) ∨
    (SinglePairTrace G T a b F₁ ∧ (SinglePairTrace G T a c F₂ ∨ SinglePairTrace G T b c F₂)) ∨
    (SinglePairTrace G T a c F₁ ∧ (SinglePairTrace G T a b F₂ ∨ SinglePairTrace G T b c F₂)) ∨
    (SinglePairTrace G T b c F₁ ∧ (SinglePairTrace G T a b F₂ ∨ SinglePairTrace G T a c F₂))

/-- The compatible pairs of piece traces that form the two indicated pair blocks. -/
def TwoPairGluing (T : Finset V) (a b c d : V) (F₁ F₂ : Finset E) : Prop :=
  (TwoPairTrace G T a b c d F₁ ∧ DisconnectedTrace G T F₂) ∨
    (DisconnectedTrace G T F₁ ∧ TwoPairTrace G T a b c d F₂) ∨
    (SinglePairTrace G T a b F₁ ∧ SinglePairTrace G T c d F₂) ∨
    (SinglePairTrace G T c d F₁ ∧ SinglePairTrace G T a b F₂)

private theorem pairTrace_connects {T : Finset V} {a b : V} {F : Finset E}
    (ha : a ∈ T) (hb : b ∈ T) (h : SinglePairTrace G T a b F) : Conn G F a b :=
  (h a ha b hb).mpr (Or.inr ⟨by simp, by simp⟩)

private theorem tripleTrace_connects {T : Finset V} {a b c i j : V} {F : Finset E}
    (hi : i ∈ T) (hj : j ∈ T) (hi' : i ∈ ({a,b,c} : Finset V)) (hj' : j ∈ ({a,b,c} : Finset V))
    (h : TripleTrace G T a b c F) : Conn G F i j :=
  (h i hi j hj).mpr (Or.inr (Or.inl ⟨hi', hj'⟩))

private theorem twoPairTrace_connects_left {T : Finset V} {a b c d : V} {F : Finset E}
    (ha : a ∈ T) (hb : b ∈ T) (h : TwoPairTrace G T a b c d F) : Conn G F a b :=
  (h a ha b hb).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩))

private theorem twoPairTrace_connects_right {T : Finset V} {a b c d : V} {F : Finset E}
    (hc : c ∈ T) (hd : d ∈ T) (h : TwoPairTrace G T a b c d F) : Conn G F c d :=
  (h c hc d hd).mpr (Or.inr (Or.inr ⟨by simp, by simp⟩))

/-- Forward classification for the triple sector. A repeated pair in the
piece traces contradicts the acyclicity of their union. -/
theorem tripleTrace_union_forward {T : Finset V} {F₁ F₂ : Finset E} {a b c : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hdist : [a,b,c].Nodup)
    (hforest : IsForest G (F₁ ∪ F₂)) (htrace : TripleTrace G T a b c (F₁ ∪ F₂)) :
    TripleGluing G T a b c F₁ F₂ := by
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using hdist
  have pAB {F : Finset E} := pairTrace_connects G (F := F) ha hb
  have pAC {F : Finset E} := pairTrace_connects G (F := F) ha hc
  have pBC {F : Finset E} := pairTrace_connects G (F := F) hb hc
  have tAB {F : Finset E} := tripleTrace_connects G (F := F) (a := a) (b := b) (c := c) ha hb (by simp) (by simp)
  have tAC {F : Finset E} := tripleTrace_connects G (F := F) (a := a) (b := b) (c := c) ha hc (by simp) (by simp)
  have tBC {F : Finset E} := tripleTrace_connects G (F := F) (a := a) (b := b) (c := c) hb hc (by simp) (by simp)
  have notDisc (hD : DisconnectedTrace G T F₁ ∧ DisconnectedTrace G T F₂) : False :=
    hab (((disconnectedTrace_union_iff G hshared).mpr hD a ha b hb).mp (tAB htrace))
  have notAB (hP : (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂)) : False := by
    have h := (singlePairTrace_union_backward G hshared hP a ha c hc).mp (tAC htrace)
    simp [hac, Ne.symm hac, Ne.symm hbc] at h
  have notAC (hP : (SinglePairTrace G T a c F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a c F₂)) : False := by
    have h := (singlePairTrace_union_backward G hshared hP a ha b hb).mp (tAB htrace)
    simp [hab, Ne.symm hab, hbc] at h
  have notBC (hP : (SinglePairTrace G T b c F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T b c F₂)) : False := by
    have h := (singlePairTrace_union_backward G hshared hP a ha b hb).mp (tAB htrace)
    simp [hab, hac] at h
  have noRepeat {i j : V} (hne : i ≠ j) (h₁ : Conn G F₁ i j) (h₂ : Conn G F₂ i j) : False :=
    not_isForest_union_of_conn_of_ne G hdisj hne h₁ h₂ hforest
  have hRef₁ i hi j hj (h : Conn G F₁ i j) : blockRel {a,b,c} ∅ i j :=
    (htrace i hi j hj).mp (conn_mono G Finset.subset_union_left h)
  have hRef₂ i hi j hj (h : Conn G F₂ i j) : blockRel {a,b,c} ∅ i j :=
    (htrace i hi j hj).mp (conn_mono G Finset.subset_union_right h)
  unfold TripleGluing
  rcases piece_triple_cases G hRef₁ with h₁ | h₁ | h₁ | h₁ | h₁ <;>
    rcases piece_triple_cases G hRef₂ with h₂ | h₂ | h₂ | h₂ | h₂
  · exact (notDisc ⟨h₁, h₂⟩).elim
  · exact (notAB (Or.inr ⟨h₁, h₂⟩)).elim
  · exact (notAC (Or.inr ⟨h₁, h₂⟩)).elim
  · exact (notBC (Or.inr ⟨h₁, h₂⟩)).elim
  · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
  · exact (notAB (Or.inl ⟨h₁, h₂⟩)).elim
  · exact (noRepeat hab (pAB h₁) (pAB h₂)).elim
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, Or.inl h₂⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, Or.inr h₂⟩))
  · exact (noRepeat hab (pAB h₁) (tAB h₂)).elim
  · exact (notAC (Or.inl ⟨h₁, h₂⟩)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, Or.inl h₂⟩)))
  · exact (noRepeat hac (pAC h₁) (pAC h₂)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, Or.inr h₂⟩)))
  · exact (noRepeat hac (pAC h₁) (tAC h₂)).elim
  · exact (notBC (Or.inl ⟨h₁, h₂⟩)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, Or.inl h₂⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, Or.inr h₂⟩)))
  · exact (noRepeat hbc (pBC h₁) (pBC h₂)).elim
  · exact (noRepeat hbc (pBC h₁) (tBC h₂)).elim
  · exact Or.inl ⟨h₁, h₂⟩
  · exact (noRepeat hab (tAB h₁) (pAB h₂)).elim
  · exact (noRepeat hac (tAC h₁) (pAC h₂)).elim
  · exact (noRepeat hbc (tBC h₁) (pBC h₂)).elim
  · exact (noRepeat hab (tAB h₁) (tAB h₂)).elim

private theorem bound_disconnected {T A B : Finset V} {F : Finset E}
    (hF : DisconnectedTrace G T F) : ∀ i ∈ T, ∀ j ∈ T, Conn G F i j → blockRel A B i j :=
  fun i hi j hj h => Or.inl ((hF i hi j hj).mp h)

private theorem bound_pair_left {T A B : Finset V} {F : Finset E} {a b : V}
    (hSub : ({a,b} : Finset V) ⊆ A) (hF : SinglePairTrace G T a b F) :
    ∀ i ∈ T, ∀ j ∈ T, Conn G F i j → blockRel A B i j := by
  intro i hi j hj h
  rcases (hF i hi j hj).mp h with h | ⟨hi', hj'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hSub hi', hSub hj'⟩)

private theorem bound_pair_right {T A B : Finset V} {F : Finset E} {a b : V}
    (hSub : ({a,b} : Finset V) ⊆ B) (hF : SinglePairTrace G T a b F) :
    ∀ i ∈ T, ∀ j ∈ T, Conn G F i j → blockRel A B i j := by
  intro i hi j hj h
  rcases (hF i hi j hj).mp h with h | ⟨hi', hj'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hSub hi', hSub hj'⟩)

/-- Conversely the compatible piece traces give the triple trace in their
union. This trace statement does not need a forest assumption. -/
theorem tripleTrace_union_backward {T : Finset V} {F₁ F₂ : Finset E} {a b c : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (h : TripleGluing G T a b c F₁ F₂) : TripleTrace G T a b c (F₁ ∪ F₂) := by
  let A : Finset V := {a,b,c}
  have mk (h₁ : ∀ i ∈ T, ∀ j ∈ T, Conn G F₁ i j → blockRel A ∅ i j)
      (h₂ : ∀ i ∈ T, ∀ j ∈ T, Conn G F₂ i j → blockRel A ∅ i j)
      (hab : Conn G (F₁ ∪ F₂) a b) (hac : Conn G (F₁ ∪ F₂) a c) : TripleTrace G T a b c (F₁ ∪ F₂) := by
    intro i hi j hj
    refine ⟨conn_of_piece_bounds_on_terminals G hshared (Finset.disjoint_empty_right _) h₁ h₂ i hi j hj, ?_⟩
    rintro (rfl | ⟨hi', hj'⟩ | ⟨hi', _⟩)
    · exact conn_refl G _ _
    · exact conn_triple G hab hac hi' hj'
    · exact (Finset.notMem_empty _ hi').elim
  have boundAB {F : Finset E} := bound_pair_left G (T := T) (A := A) (B := ∅) (F := F)
    (show ({a,b} : Finset V) ⊆ A from by simp [A, Finset.insert_subset_iff])
  have boundAC {F : Finset E} := bound_pair_left G (T := T) (A := A) (B := ∅) (F := F)
    (show ({a,c} : Finset V) ⊆ A from by simp [A, Finset.insert_subset_iff])
  have boundBC {F : Finset E} := bound_pair_left G (T := T) (A := A) (B := ∅) (F := F)
    (show ({b,c} : Finset V) ⊆ A from by simp [A])
  have boundT {F : Finset E} (h : TripleTrace G T a b c F) i hi j hj := (h i hi j hj).mp
  have in₁ {i j : V} (h : Conn G F₁ i j) := conn_mono G (Finset.subset_union_left : F₁ ⊆ F₁ ∪ F₂) h
  have in₂ {i j : V} (h : Conn G F₂ i j) := conn_mono G (Finset.subset_union_right : F₂ ⊆ F₁ ∪ F₂) h
  have pAB {F : Finset E} := pairTrace_connects G (F := F) ha hb
  have pAC {F : Finset E} := pairTrace_connects G (F := F) ha hc
  have pBC {F : Finset E} := pairTrace_connects G (F := F) hb hc
  have tAB {F : Finset E} := tripleTrace_connects G (F := F) (a := a) (b := b) (c := c) ha hb (by simp) (by simp)
  have tAC {F : Finset E} := tripleTrace_connects G (F := F) (a := a) (b := b) (c := c) ha hc (by simp) (by simp)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩
  · exact mk (boundT h₁) (bound_disconnected G h₂) (in₁ (tAB h₁)) (in₁ (tAC h₁))
  · exact mk (bound_disconnected G h₁) (boundT h₂) (in₂ (tAB h₂)) (in₂ (tAC h₂))
  · exact mk (boundAB h₁) (boundAC h₂) (in₁ (pAB h₁)) (in₂ (pAC h₂))
  · exact mk (boundAB h₁) (boundBC h₂) (in₁ (pAB h₁)) (conn_trans G (in₁ (pAB h₁)) (in₂ (pBC h₂)))
  · exact mk (boundAC h₁) (boundAB h₂) (in₂ (pAB h₂)) (in₁ (pAC h₁))
  · exact mk (boundAC h₁) (boundBC h₂) (conn_trans G (in₁ (pAC h₁)) (conn_symm G (in₂ (pBC h₂)))) (in₁ (pAC h₁))
  · exact mk (boundBC h₁) (boundAB h₂) (in₂ (pAB h₂)) (conn_trans G (in₂ (pAB h₂)) (in₁ (pBC h₁)))
  · exact mk (boundBC h₁) (boundAC h₂) (conn_trans G (in₂ (pAC h₂)) (conn_symm G (in₁ (pBC h₁)))) (in₂ (pAC h₂))

/-- Forward classification for the two-pair sector. -/
theorem twoPairTrace_union_forward {T : Finset V} {F₁ F₂ : Finset E} {a b c d : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hdist : [a,b,c,d].Nodup)
    (hforest : IsForest G (F₁ ∪ F₂)) (htrace : TwoPairTrace G T a b c d (F₁ ∪ F₂)) :
    TwoPairGluing G T a b c d F₁ F₂ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by simpa [and_assoc] using hdist
  have pAB {F : Finset E} := pairTrace_connects G (F := F) ha hb
  have pCD {F : Finset E} := pairTrace_connects G (F := F) hc hd
  have tAB {F : Finset E} := twoPairTrace_connects_left G (F := F) (c := c) (d := d) ha hb
  have tCD {F : Finset E} := twoPairTrace_connects_right G (F := F) (a := a) (b := b) hc hd
  have notDisc (hD : DisconnectedTrace G T F₁ ∧ DisconnectedTrace G T F₂) : False :=
    hab (((disconnectedTrace_union_iff G hshared).mpr hD a ha b hb).mp (tAB htrace))
  have notAB (hP : (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂)) : False := by
    have h := (singlePairTrace_union_backward G hshared hP c hc d hd).mp (tCD htrace)
    simp [hcd, Ne.symm hac, Ne.symm hbc] at h
  have notCD (hP : (SinglePairTrace G T c d F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T c d F₂)) : False := by
    have h := (singlePairTrace_union_backward G hshared hP a ha b hb).mp (tAB htrace)
    simp [hab, hac, had] at h
  have noRepeat {i j : V} (hne : i ≠ j) (h₁ : Conn G F₁ i j) (h₂ : Conn G F₂ i j) : False :=
    not_isForest_union_of_conn_of_ne G hdisj hne h₁ h₂ hforest
  have hRef₁ i hi j hj (h : Conn G F₁ i j) : blockRel {a,b} {c,d} i j :=
    (htrace i hi j hj).mp (conn_mono G Finset.subset_union_left h)
  have hRef₂ i hi j hj (h : Conn G F₂ i j) : blockRel {a,b} {c,d} i j :=
    (htrace i hi j hj).mp (conn_mono G Finset.subset_union_right h)
  unfold TwoPairGluing
  rcases piece_two_pair_cases G hRef₁ with h₁ | h₁ | h₁ | h₁ <;>
    rcases piece_two_pair_cases G hRef₂ with h₂ | h₂ | h₂ | h₂
  · exact (notDisc ⟨h₁, h₂⟩).elim
  · exact (notAB (Or.inr ⟨h₁, h₂⟩)).elim
  · exact (notCD (Or.inr ⟨h₁, h₂⟩)).elim
  · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
  · exact (notAB (Or.inl ⟨h₁, h₂⟩)).elim
  · exact (noRepeat hab (pAB h₁) (pAB h₂)).elim
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂⟩))
  · exact (noRepeat hab (pAB h₁) (tAB h₂)).elim
  · exact (notCD (Or.inl ⟨h₁, h₂⟩)).elim
  · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂⟩))
  · exact (noRepeat hcd (pCD h₁) (pCD h₂)).elim
  · exact (noRepeat hcd (pCD h₁) (tCD h₂)).elim
  · exact Or.inl ⟨h₁, h₂⟩
  · exact (noRepeat hab (tAB h₁) (pAB h₂)).elim
  · exact (noRepeat hcd (tCD h₁) (pCD h₂)).elim
  · exact (noRepeat hab (tAB h₁) (tAB h₂)).elim

/-- Each compatible pair of piece traces gives exactly the two indicated blocks. -/
theorem twoPairTrace_union_backward {T : Finset V} {F₁ F₂ : Finset E} {a b c d : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hdist : [a,b,c,d].Nodup) (h : TwoPairGluing G T a b c d F₁ F₂) :
    TwoPairTrace G T a b c d (F₁ ∪ F₂) := by
  obtain ⟨_, hac, had, hbc, hbd, _⟩ :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by simpa [and_assoc] using hdist
  have hBlocks : Disjoint ({a,b} : Finset V) {c,d} := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl
    · exact hj.elim hac had
    · exact hj.elim hbc hbd
  have mk (h₁ : ∀ i ∈ T, ∀ j ∈ T, Conn G F₁ i j → blockRel {a,b} {c,d} i j)
      (h₂ : ∀ i ∈ T, ∀ j ∈ T, Conn G F₂ i j → blockRel {a,b} {c,d} i j)
      (hab : Conn G (F₁ ∪ F₂) a b) (hcd : Conn G (F₁ ∪ F₂) c d) :
      TwoPairTrace G T a b c d (F₁ ∪ F₂) := by
    intro i hi j hj
    refine ⟨conn_of_piece_bounds_on_terminals G hshared hBlocks h₁ h₂ i hi j hj, ?_⟩
    rintro (rfl | ⟨hi', hj'⟩ | ⟨hi', hj'⟩)
    · exact conn_refl G _ _
    · exact conn_pair G hab hi' hj'
    · exact conn_pair G hcd hi' hj'
  have boundAB {F : Finset E} := bound_pair_left G (T := T) (A := {a,b}) (B := {c,d}) (F := F)
    (Finset.Subset.rfl : ({a,b} : Finset V) ⊆ {a,b})
  have boundCD {F : Finset E} := bound_pair_right G (T := T) (A := {a,b}) (B := {c,d}) (F := F)
    (Finset.Subset.rfl : ({c,d} : Finset V) ⊆ {c,d})
  have boundT {F : Finset E} (h : TwoPairTrace G T a b c d F) i hi j hj := (h i hi j hj).mp
  have in₁ {i j : V} (h : Conn G F₁ i j) := conn_mono G (Finset.subset_union_left : F₁ ⊆ F₁ ∪ F₂) h
  have in₂ {i j : V} (h : Conn G F₂ i j) := conn_mono G (Finset.subset_union_right : F₂ ⊆ F₁ ∪ F₂) h
  have pAB {F : Finset E} := pairTrace_connects G (F := F) ha hb
  have pCD {F : Finset E} := pairTrace_connects G (F := F) hc hd
  have tAB {F : Finset E} := twoPairTrace_connects_left G (F := F) (c := c) (d := d) ha hb
  have tCD {F : Finset E} := twoPairTrace_connects_right G (F := F) (a := a) (b := b) hc hd
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact mk (boundT h₁) (bound_disconnected G h₂) (in₁ (tAB h₁)) (in₁ (tCD h₁))
  · exact mk (bound_disconnected G h₁) (boundT h₂) (in₂ (tAB h₂)) (in₂ (tCD h₂))
  · exact mk (boundAB h₁) (boundCD h₂) (in₁ (pAB h₁)) (in₂ (pCD h₂))
  · exact mk (boundCD h₁) (boundAB h₂) (in₂ (pAB h₂)) (in₁ (pCD h₁))

private theorem pair_ne_of_mem_notMem {A B : Finset V} {x : V} (hA : x ∈ A) (hB : x ∉ B) :
    A ≠ B := fun h => hB (h ▸ hA)

/-- The triple-sector classification includes acyclicity of every compatible union. -/
theorem isForest_tripleTrace_union_iff {T : Finset V} {F₁ F₂ : Finset E} {a b c : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hdist : [a,b,c].Nodup)
    (hF₁ : IsForest G F₁) (hF₂ : IsForest G F₂) :
    (IsForest G (F₁ ∪ F₂) ∧ TripleTrace G T a b c (F₁ ∪ F₂)) ↔ TripleGluing G T a b c F₁ F₂ := by
  constructor
  · exact fun ⟨hforest, htrace⟩ => tripleTrace_union_forward G hshared hdisj ha hb hc hdist hforest htrace
  · intro h
    refine ⟨?_, tripleTrace_union_backward G hshared ha hb hc h⟩
    obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using hdist
    have hab_ac : ({a,b} : Finset V) ≠ {a,c} :=
      pair_ne_of_mem_notMem (x := b) (by simp) (by simp [Ne.symm hab, hbc])
    have hab_bc : ({a,b} : Finset V) ≠ {b,c} :=
      pair_ne_of_mem_notMem (x := a) (by simp) (by simp [hab, hac])
    have hac_bc : ({a,c} : Finset V) ≠ {b,c} :=
      pair_ne_of_mem_notMem (x := a) (by simp) (by simp [hab, hac])
    have pairs {i j k l : V} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
        (hij : i ≠ j) (hkl : k ≠ l) (h₁ : SinglePairTrace G T i j F₁)
        (h₂ : SinglePairTrace G T k l F₂) (hne : ({i,j} : Finset V) ≠ {k,l}) :
        IsForest G (F₁ ∪ F₂) :=
      isForest_union_of_distinct_singlePairTrace G hshared hdisj hF₁ hF₂ hi hj hk hl hij hkl h₁ h₂ hne
    rcases h with ⟨_, h₂⟩ | ⟨h₁, _⟩ | ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩
    · exact isForest_union_of_disconnectedTrace_right G hshared hdisj hF₁ hF₂ h₂
    · exact isForest_union_of_disconnectedTrace_left G hshared hdisj hF₁ hF₂ h₁
    · exact pairs ha hb ha hc hab hac h₁ h₂ hab_ac
    · exact pairs ha hb hb hc hab hbc h₁ h₂ hab_bc
    · exact pairs ha hc ha hb hac hab h₁ h₂ hab_ac.symm
    · exact pairs ha hc hb hc hac hbc h₁ h₂ hac_bc
    · exact pairs hb hc ha hb hbc hab h₁ h₂ hab_bc.symm
    · exact pairs hb hc ha hc hbc hac h₁ h₂ hac_bc.symm

/-- The two-pair-sector classification includes acyclicity of every compatible union. -/
theorem isForest_twoPairTrace_union_iff {T : Finset V} {F₁ F₂ : Finset E} {a b c d : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hdist : [a,b,c,d].Nodup)
    (hF₁ : IsForest G F₁) (hF₂ : IsForest G F₂) :
    (IsForest G (F₁ ∪ F₂) ∧ TwoPairTrace G T a b c d (F₁ ∪ F₂)) ↔ TwoPairGluing G T a b c d F₁ F₂ := by
  constructor
  · exact fun ⟨hforest, htrace⟩ => twoPairTrace_union_forward G hshared hdisj ha hb hc hd hdist hforest htrace
  · intro h
    refine ⟨?_, twoPairTrace_union_backward G hshared ha hb hc hd hdist h⟩
    obtain ⟨hab, hac, had, _, _, hcd⟩ :
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by simpa [and_assoc] using hdist
    have hab_cd : ({a,b} : Finset V) ≠ {c,d} :=
      pair_ne_of_mem_notMem (x := a) (by simp) (by simp [hac, had])
    rcases h with ⟨_, h₂⟩ | ⟨h₁, _⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact isForest_union_of_disconnectedTrace_right G hshared hdisj hF₁ hF₂ h₂
    · exact isForest_union_of_disconnectedTrace_left G hshared hdisj hF₁ hF₂ h₁
    · exact isForest_union_of_distinct_singlePairTrace G hshared hdisj hF₁ hF₂ ha hb hc hd
        hab hcd h₁ h₂ hab_cd
    · exact isForest_union_of_distinct_singlePairTrace G hshared hdisj hF₁ hF₂ hc hd ha hb
        hcd hab h₁ h₂ hab_cd.symm

end Glue
end ForestCorrelations
