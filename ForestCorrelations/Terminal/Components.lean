module

public import ForestCorrelations.Terminal.Isolated
public import ForestCorrelations.Matrix.Forest
import Mathlib.Tactic.Ring

public section

namespace ForestCorrelations.Components

open scoped Classical

noncomputable section

universe u v

variable {V : Type u} {E : Type v} [Fintype E]

/-- Positive labels with at least one endpoint outside the terminal set. -/
def positiveNonInterterminalLabels (G : Network V E) (w : E → ℝ) (T : Finset V) :
    Finset E :=
  Finset.univ.filter fun e => 0 < w e ∧ (G.src e ∉ T ∨ G.dst e ∉ T)

/-- An endpoint outside `T`, choosing the source when both endpoints are exterior. -/
def interiorEndpoint (G : Network V E) (T : Finset V) (e : E) : V :=
  if G.src e ∈ T then G.dst e else G.src e

/-- The positive interior component to which a non-interterminal label is assigned. -/
def labelComponent (G : Network V E) (w : E → ℝ) (T : Finset V) (e : E) :
    Component G (positiveLabels G w T) :=
  componentOf G (positiveLabels G w T) (interiorEndpoint G T e)

/-- All positive non-interterminal labels assigned to one interior component. -/
def pieceLabels (G : Network V E) (w : E → ℝ) (T : Finset V)
    (C : Component G (positiveLabels G w T)) : Finset E :=
  (positiveNonInterterminalLabels G w T).filter fun e => labelComponent G w T e = C

/-- Restriction of the weights to one component, retaining the ambient vertex type. -/
@[expose] def pieceWeight (G : Network V E) (w : E → ℝ) (T : Finset V)
    (C : Component G (positiveLabels G w T)) (e : E) : ℝ :=
  if e ∈ pieceLabels G w T C then w e else 0

/-- Positive terminal-to-terminal labels are absent. -/
@[expose] def NoPositiveInterterminal (G : Network V E) (w : E → ℝ) (T : Finset V) : Prop :=
  ∀ e, 0 < w e → ¬ (G.src e ∈ T ∧ G.dst e ∈ T)

/-- A terminal has a positive edge whose other endpoint lies in component `C`. -/
def ComponentTouches (G : Network V E) (w : E → ℝ) (T : Finset V)
    (C : Component G (positiveLabels G w T)) (a : V) : Prop :=
  ∃ e, 0 < w e ∧
    ((G.src e = a ∧ componentOf G (positiveLabels G w T) (G.dst e) = C) ∨
      (G.dst e = a ∧ componentOf G (positiveLabels G w T) (G.src e) = C))

/-- The exact normalized source triple excess. -/
@[expose] def normalizedN (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c : V) : ℝ :=
  N G w T a b c / (W G w T ∅ ∅)^2

/-- The exact normalized source two-pair excess. -/
@[expose] def normalizedP (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c d : V) : ℝ :=
  P G w T a b c d / (W G w T ∅ ∅)^2

@[simp] theorem mem_pieceLabels {G : Network V E} {w : E → ℝ} {T : Finset V}
    {C : Component G (positiveLabels G w T)} {e : E} :
    e ∈ pieceLabels G w T C ↔
      0 < w e ∧ (G.src e ∉ T ∨ G.dst e ∉ T) ∧ labelComponent G w T e = C := by
  simp [pieceLabels, positiveNonInterterminalLabels, and_assoc]

omit [Fintype E] in
theorem interiorEndpoint_not_mem {G : Network V E} {T : Finset V} {e : E}
    (he : G.src e ∉ T ∨ G.dst e ∉ T) : interiorEndpoint G T e ∉ T := by
  unfold interiorEndpoint
  split_ifs with h
  · exact he.resolve_left (by simpa using h)
  · exact h

theorem conn_endpoints_of_mem_positiveLabels {G : Network V E} {w : E → ℝ}
    {T : Finset V} {e : E} (he : e ∈ positiveLabels G w T) :
    Conn G (positiveLabels G w T) (G.src e) (G.dst e) :=
  Relation.EqvGen.rel _ _ ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem labelComponent_eq_src_of_src_not_mem {G : Network V E} {w : E → ℝ}
    {T : Finset V} {e : E} (he : G.src e ∉ T) :
    labelComponent G w T e = componentOf G (positiveLabels G w T) (G.src e) := by
  simp [labelComponent, interiorEndpoint, he]

theorem labelComponent_eq_dst_of_dst_not_mem {G : Network V E} {w : E → ℝ}
    {T : Finset V} {e : E} (hpos : 0 < w e) (he : G.dst e ∉ T) :
    labelComponent G w T e = componentOf G (positiveLabels G w T) (G.dst e) := by
  by_cases hs : G.src e ∈ T
  · simp [labelComponent, interiorEndpoint, hs]
  · have hmem : e ∈ positiveLabels G w T := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos, hs, he⟩
    rw [labelComponent_eq_src_of_src_not_mem hs]
    exact (componentOf_eq_iff G (positiveLabels G w T)).mpr
      (conn_endpoints_of_mem_positiveLabels hmem)

/-- A vertex shared by labels from two different pieces must be terminal. -/
theorem eq_of_mem_pieceLabels_of_common_vertex {G : Network V E} {w : E → ℝ}
    {T : Finset V} {C D : Component G (positiveLabels G w T)} {e f : E} {x : V}
    (he : e ∈ pieceLabels G w T C) (hf : f ∈ pieceLabels G w T D)
    (hxe : G.src e = x ∨ G.dst e = x) (hxf : G.src f = x ∨ G.dst f = x)
    (hx : x ∉ T) : C = D := by
  have component_of_vertex {g : E} {B : Component G (positiveLabels G w T)}
      (hg : g ∈ pieceLabels G w T B) (hxg : G.src g = x ∨ G.dst g = x) :
      componentOf G (positiveLabels G w T) x = B := by
    obtain ⟨hpos, _, hcomp⟩ := mem_pieceLabels.mp hg
    rcases hxg with hs | hd
    · rw [← hs]
      rw [← hcomp]
      exact (labelComponent_eq_src_of_src_not_mem (by simpa [hs] using hx)).symm
    · rw [← hd]
      rw [← hcomp]
      exact (labelComponent_eq_dst_of_dst_not_mem hpos (by simpa [hd] using hx)).symm
  exact (component_of_vertex he hxe).symm.trans (component_of_vertex hf hxf)

theorem pieceWeight_nonneg {G : Network V E} {w : E → ℝ} {T : Finset V}
    (hw : ∀ e, 0 ≤ w e) (C : Component G (positiveLabels G w T)) :
    ∀ e, 0 ≤ pieceWeight G w T C e := by
  intro e
  by_cases he : e ∈ pieceLabels G w T C
  · simpa [pieceWeight, he] using hw e
  · simp [pieceWeight, he]

theorem ComponentTouches.of_mem_pieceLabels {G : Network V E} {w : E → ℝ}
    {T : Finset V} {C : Component G (positiveLabels G w T)} {e : E} {a : V}
    (he : e ∈ pieceLabels G w T C) (ha : a ∈ T)
    (hinc : G.src e = a ∨ G.dst e = a) : ComponentTouches G w T C a := by
  obtain ⟨hpos, hnon, hcomp⟩ := mem_pieceLabels.mp he
  refine ⟨e, hpos, ?_⟩
  rcases hinc with hs | hd
  · left
    refine ⟨hs, ?_⟩
    have hdst : G.dst e ∉ T := hnon.resolve_left (by simpa [hs] using ha)
    rw [← hcomp]
    exact (labelComponent_eq_dst_of_dst_not_mem hpos hdst).symm
  · right
    refine ⟨hd, ?_⟩
    have hsrc : G.src e ∉ T := hnon.resolve_right (by simpa [hd] using ha)
    rw [← hcomp]
    exact (labelComponent_eq_src_of_src_not_mem hsrc).symm

theorem exists_interior_touch {G : Network V E} {w : E → ℝ} {T : Finset V}
    (hinter : NoPositiveInterterminal G w T)
    {C : Component G (positiveLabels G w T)} {a : V} (ha : a ∈ T)
    (h : ComponentTouches G w T C a) :
    ∃ y, y ∉ T ∧ componentOf G (positiveLabels G w T) y = C ∧
      ∃ e, 0 < w e ∧ Link G e y a := by
  obtain ⟨e, hpos, hor⟩ := h
  rcases hor with ⟨hs, hc⟩ | ⟨hd, hc⟩
  · refine ⟨G.dst e, ?_, hc, e, hpos, Or.inr ⟨hs, rfl⟩⟩
    intro hd
    exact hinter e hpos ⟨by simpa [hs] using ha, hd⟩
  · refine ⟨G.src e, ?_, hc, e, hpos, Or.inl ⟨rfl, hd⟩⟩
    intro hs
    exact hinter e hpos ⟨hs, by simpa [hd] using ha⟩

/-- If a nonempty tested set touches one component at every terminal, there is a witness. -/
theorem witness_of_forall_componentTouches {G : Network V E} {w : E → ℝ}
    {T A : Finset V} (hAT : A ⊆ T) (hA : A.Nonempty)
    (hinter : NoPositiveInterterminal G w T)
    (C : Component G (positiveLabels G w T))
    (h : ∀ a ∈ A, ComponentTouches G w T C a) : Witness G w T ∅ A := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨x, hx, hxC, e, he, hxe⟩ :=
    exists_interior_touch hinter (hAT ha₀) (h a₀ ha₀)
  refine ⟨x, hx, by simp, ?_⟩
  intro a ha
  obtain ⟨y, hy, hyC, f, hf, hyf⟩ := exists_interior_touch hinter (hAT ha) (h a ha)
  refine ⟨y, ?_, f, hf, hyf⟩
  apply (reach_iff_conn_positiveLabels G w T x y).mpr
  refine ⟨hx, hy, ?_⟩
  exact (componentOf_eq_iff G (positiveLabels G w T)).mp (hxC.trans hyC.symm)

/-- Without a witness, every component misses at least one tested terminal. -/
theorem exists_terminal_not_componentTouches {G : Network V E} {w : E → ℝ}
    {T A : Finset V} (hAT : A ⊆ T) (hA : A.Nonempty)
    (hinter : NoPositiveInterterminal G w T) (hno : ¬ Witness G w T ∅ A)
    (C : Component G (positiveLabels G w T)) :
    ∃ a ∈ A, ¬ ComponentTouches G w T C a := by
  classical
  by_contra! h
  exact hno (witness_of_forall_componentTouches hAT hA hinter C h)

theorem pieceWeight_eq_zero_of_not_componentTouches {G : Network V E} {w : E → ℝ}
    {T : Finset V} {C : Component G (positiveLabels G w T)} {a : V} (ha : a ∈ T)
    (h : ¬ ComponentTouches G w T C a) (e : E)
    (he : G.src e = a ∨ G.dst e = a) : pieceWeight G w T C e = 0 := by
  by_cases hmem : e ∈ pieceLabels G w T C
  · exact (h (ComponentTouches.of_mem_pieceLabels hmem ha he)).elim
  · simp [pieceWeight, hmem]

/-- The two-block mass is symmetric in its two blocks. -/
theorem W_comm (G : Network V E) (w : E → ℝ) (T A B : Finset V) :
    W G w T A B = W G w T B A := by
  unfold W
  apply mass_congr
  intro F _
  constructor <;> intro h i hi j hj <;> rw [h i hi j hj] <;>
    simp only [or_comm]

/-- The triple excess is invariant under swapping its first two terminals. -/
theorem N_comm (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c : V) :
    N G w T b a c = N G w T a b c := by
  have hset : ({b,a,c} : Finset V) = {a,b,c} := Finset.insert_comm _ _ _
  simp only [N, hset, Finset.pair_comm b a]
  ring

/-- The triple excess is invariant under cycling its terminals to the right. -/
theorem N_rotate_right (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c : V) :
    N G w T c a b = N G w T a b c := by
  have hset : ({c,a,b} : Finset V) = {a,b,c} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [N, hset, Finset.pair_comm c a, Finset.pair_comm c b]
  ring

/-- The two-pair excess is invariant within its first pair. -/
theorem P_comm_left (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c d : V) :
    P G w T b a c d = P G w T a b c d := by
  simp only [P, Finset.pair_comm b a]

/-- The two-pair excess is invariant within its second pair. -/
theorem P_comm_right (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c d : V) :
    P G w T a b d c = P G w T a b c d := by
  simp only [P, Finset.pair_comm d c]

/-- The two-pair excess is invariant under exchanging the pairs. -/
theorem P_swap_pairs (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c d : V) :
    P G w T c d a b = P G w T a b c d := by
  unfold P
  rw [W_comm G w T {c,d} {a,b}]
  ring

/-- Exact symmetry coverage for an isolated second triple terminal. -/
theorem N_zero_of_isolated_second {G : Network V E} {w : E → ℝ} {T : Finset V}
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hw : ∀ e, 0 ≤ w e)
    (hisolated : ∀ e, G.src e = b ∨ G.dst e = b → w e = 0) :
    N G w T a b c = 0 := by
  rw [← N_comm G w T a b c]
  exact N_zero_of_isolated G w hab.symm hbc hb ha hc hw hisolated

/-- Exact symmetry coverage for an isolated third triple terminal. -/
theorem N_zero_of_isolated_third {G : Network V E} {w : E → ℝ} {T : Finset V}
    {a b c : V} (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hw : ∀ e, 0 ≤ w e)
    (hisolated : ∀ e, G.src e = c ∨ G.dst e = c → w e = 0) :
    N G w T a b c = 0 := by
  rw [← N_rotate_right G w T a b c]
  exact N_zero_of_isolated G w hac.symm hbc.symm hc ha hb hw hisolated

/-- Exact symmetry coverage for an isolated terminal in the second position of `P`. -/
theorem P_zero_of_isolated_second {G : Network V E} {w : E → ℝ} {T : Finset V}
    {a b c d : V} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hisolated : ∀ e, G.src e = b ∨ G.dst e = b → w e = 0) :
    P G w T a b c d = 0 := by
  rw [← P_comm_left G w T a b c d]
  exact P_zero_of_isolated G w (c := c) (d := d) hab.symm hb ha hw hisolated

/-- Exact symmetry coverage for an isolated terminal in the third position of `P`. -/
theorem P_zero_of_isolated_third {G : Network V E} {w : E → ℝ} {T : Finset V}
    {a b c d : V} (hcd : c ≠ d) (_ha : a ∈ T) (_hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hw : ∀ e, 0 ≤ w e)
    (hisolated : ∀ e, G.src e = c ∨ G.dst e = c → w e = 0) :
    P G w T a b c d = 0 := by
  rw [← P_swap_pairs G w T a b c d]
  exact P_zero_of_isolated G w (c := a) (d := b) hcd hc hd hw hisolated

/-- Exact symmetry coverage for an isolated terminal in the fourth position of `P`. -/
theorem P_zero_of_isolated_fourth {G : Network V E} {w : E → ℝ} {T : Finset V}
    {a b c d : V} (hcd : c ≠ d) (_ha : a ∈ T) (_hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hw : ∀ e, 0 ≤ w e)
    (hisolated : ∀ e, G.src e = d ∨ G.dst e = d → w e = 0) :
    P G w T a b c d = 0 := by
  rw [← P_swap_pairs G w T a b c d, ← P_comm_left G w T c d a b]
  exact P_zero_of_isolated G w (c := a) (d := b) hcd.symm hd hc hw hisolated

/-- On every piece, absence of a triple witness makes the normalized excess vanish. -/
theorem normalizedN_pieceWeight_eq_zero {G : Network V E} {w : E → ℝ} {T : Finset V}
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hinter : NoPositiveInterterminal G w T)
    (hno : ¬ Witness G w T ∅ {a,b,c})
    (C : Component G (positiveLabels G w T)) :
    normalizedN G (pieceWeight G w T C) T a b c = 0 := by
  have hsubset : ({a,b,c} : Finset V) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨t, ht, hnot⟩ := exists_terminal_not_componentTouches hsubset
    ⟨a, by simp⟩ hinter hno C
  have htT : t ∈ T := hsubset ht
  have hisolated := pieceWeight_eq_zero_of_not_componentTouches htT hnot
  have hwp := pieceWeight_nonneg hw C
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · have hz := N_zero_of_isolated G (pieceWeight G w T C) hab hac ha hb hc hwp hisolated
    simp [normalizedN, hz]
  · have hz := N_zero_of_isolated_second (G := G) (w := pieceWeight G w T C)
      hab hbc ha hb hc hwp hisolated
    simp [normalizedN, hz]
  · have hz := N_zero_of_isolated_third (G := G) (w := pieceWeight G w T C)
      hac hbc ha hb hc hwp hisolated
    simp [normalizedN, hz]

/-- On every piece, absence of a four-terminal witness makes the normalized excess vanish. -/
theorem normalizedP_pieceWeight_eq_zero {G : Network V E} {w : E → ℝ} {T : Finset V}
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hinter : NoPositiveInterterminal G w T)
    (hno : ¬ Witness G w T ∅ {a,b,c,d})
    (C : Component G (positiveLabels G w T)) :
    normalizedP G (pieceWeight G w T C) T a b c d = 0 := by
  have hsubset : ({a,b,c,d} : Finset V) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  obtain ⟨t, ht, hnot⟩ := exists_terminal_not_componentTouches hsubset
    ⟨a, by simp⟩ hinter hno C
  have htT : t ∈ T := hsubset ht
  have hisolated := pieceWeight_eq_zero_of_not_componentTouches htT hnot
  have hwp := pieceWeight_nonneg hw C
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · have hz : P G (pieceWeight G w T C) T t b c d = 0 :=
      P_zero_of_isolated G (pieceWeight G w T C) hab ha hb hwp hisolated
    simp [normalizedP, hz]
  · have hz : P G (pieceWeight G w T C) T a t c d = 0 :=
      P_zero_of_isolated_second (G := G) (w := pieceWeight G w T C)
        hab ha hb hwp hisolated
    simp [normalizedP, hz]
  · have hz : P G (pieceWeight G w T C) T a b t d = 0 :=
      P_zero_of_isolated_third (G := G) (w := pieceWeight G w T C)
        hcd ha hb hc hd hwp hisolated
    simp [normalizedP, hz]
  · have hz : P G (pieceWeight G w T C) T a b c t = 0 :=
      P_zero_of_isolated_fourth (G := G) (w := pieceWeight G w T C)
        hcd ha hb hc hd hwp hisolated
    simp [normalizedP, hz]

section Additivity

variable [Fintype V]

/-- Strictness converse for the triple bound, using exact normalized gluing/additivity. -/
theorem N_eq_zero_of_noWitness_of_additivity {G : Network V E} {w : E → ℝ}
    {T : Finset V} {a b c : V} (habc : [a,b,c].Nodup)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hinter : NoPositiveInterterminal G w T) (hno : ¬ Witness G w T ∅ {a,b,c})
    (hadd : normalizedN G w T a b c =
      ∑ C : Component G (positiveLabels G w T),
        normalizedN G (pieceWeight G w T C) T a b c) :
    N G w T a b c = 0 := by
  have hab : a ≠ b := by
    intro h
    subst b
    simp at habc
  have hac : a ≠ c := by
    intro h
    subst c
    simp at habc
  have hbc : b ≠ c := by
    intro h
    subst c
    simp at habc
  have hnorm : normalizedN G w T a b c = 0 := by
    rw [hadd]
    exact Finset.sum_eq_zero fun C _ =>
      normalizedN_pieceWeight_eq_zero hab hac hbc ha hb hc hw hinter hno C
  have hD : W G w T ∅ ∅ ≠ 0 := (separated_mass_pos G w T hw).ne'
  have hz := (div_eq_zero_iff.mp hnorm)
  exact hz.resolve_right (pow_ne_zero 2 hD)

/-- Strictness converse for the two-pair bound, using exact normalized gluing/additivity. -/
theorem P_eq_zero_of_noWitness_of_additivity {G : Network V E} {w : E → ℝ}
    {T : Finset V} {a b c d : V} (habcd : [a,b,c,d].Nodup)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hinter : NoPositiveInterterminal G w T) (hno : ¬ Witness G w T ∅ {a,b,c,d})
    (hadd : normalizedP G w T a b c d =
      ∑ C : Component G (positiveLabels G w T),
        normalizedP G (pieceWeight G w T C) T a b c d) :
    P G w T a b c d = 0 := by
  have hab : a ≠ b := by
    intro h
    subst b
    simp at habcd
  have hcd : c ≠ d := by
    intro h
    subst d
    simp at habcd
  have hnorm : normalizedP G w T a b c d = 0 := by
    rw [hadd]
    exact Finset.sum_eq_zero fun C _ =>
      normalizedP_pieceWeight_eq_zero hab hcd ha hb hc hd hw hinter hno C
  have hD : W G w T ∅ ∅ ≠ 0 := (separated_mass_pos G w T hw).ne'
  have hz := (div_eq_zero_iff.mp hnorm)
  exact hz.resolve_right (pow_ne_zero 2 hD)

/-- Positive strict triple excess supplies the component witness. -/
theorem witness_of_N_pos_of_additivity {G : Network V E} {w : E → ℝ}
    {T : Finset V} {a b c : V} (habc : [a,b,c].Nodup)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hinter : NoPositiveInterterminal G w T) (hpos : 0 < N G w T a b c)
    (hadd : normalizedN G w T a b c =
      ∑ C : Component G (positiveLabels G w T),
        normalizedN G (pieceWeight G w T C) T a b c) :
    Witness G w T ∅ {a,b,c} := by
  by_contra hno
  have hz := N_eq_zero_of_noWitness_of_additivity habc ha hb hc hw hinter hno hadd
  rw [hz] at hpos
  exact (lt_irrefl 0 hpos)

/-- Positive strict two-pair excess supplies the component witness. -/
theorem witness_of_P_pos_of_additivity {G : Network V E} {w : E → ℝ}
    {T : Finset V} {a b c d : V} (habcd : [a,b,c,d].Nodup)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hw : ∀ e, 0 ≤ w e)
    (hinter : NoPositiveInterterminal G w T) (hpos : 0 < P G w T a b c d)
    (hadd : normalizedP G w T a b c d =
      ∑ C : Component G (positiveLabels G w T),
        normalizedP G (pieceWeight G w T C) T a b c d) :
    Witness G w T ∅ {a,b,c,d} := by
  by_contra hno
  have hz := P_eq_zero_of_noWitness_of_additivity habcd ha hb hc hd hw hinter hno hadd
  rw [hz] at hpos
  exact (lt_irrefl 0 hpos)

end Additivity
end
end ForestCorrelations.Components
