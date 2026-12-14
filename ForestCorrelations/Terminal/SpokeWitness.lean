module

public import ForestCorrelations.Forest.Orientation
public import ForestCorrelations.Forest.Positive
public import ForestCorrelations.Kernel.LoadChange
public import ForestCorrelations.Terminal.PositiveWitness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E)

/-- Labels with both endpoints outside the terminal set. -/
def terminalInteriorLabels (T : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.src e ∉ T ∧ G.dst e ∉ T

/-- Labels directed outwards from a terminal to an interior vertex. -/
def terminalSpokeLabels (T : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.src e ∈ T ∧ G.dst e ∉ T

theorem positiveLabels_eq_filter_terminalInteriorLabels (T : Finset V) (w : E → ℝ) :
    positiveLabels G w T = (terminalInteriorLabels G T).filter (fun e => 0 < w e) := by
  classical
  ext e
  simp only [positiveLabels, terminalInteriorLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem zero_outside_interior_and_spokes (T : Finset V) (w : E → ℝ)
    (horiented : ∀ e, G.dst e ∈ T → G.src e ∈ T)
    (hzero : ∀ e, G.src e ∈ T → G.dst e ∈ T → w e = 0) :
    ∀ e ∉ terminalInteriorLabels G T ∪ terminalSpokeLabels G T, w e = 0 := by
  classical
  intro e he
  by_cases hd : G.dst e ∈ T
  · exact hzero e (horiented e hd) hd
  · exfalso
    by_cases hs : G.src e ∈ T
    · exact he (Finset.mem_union.mpr (Or.inr (by simp [terminalSpokeLabels, hs, hd])))
    · exact he (Finset.mem_union.mpr (Or.inl (by simp [terminalInteriorLabels, hs, hd])))

private theorem outward_spoke_of_link {T : Finset V} {i x : V}
    (horiented : ∀ e, G.dst e ∈ T → G.src e ∈ T)
    (hi : i ∈ T) (hx : x ∉ T) {e : E} (hlink : Link G e x i) :
    e ∈ terminalSpokeLabels G T ∧ G.src e = i ∧ G.dst e = x := by
  classical
  rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact (hx (hs ▸ horiented e (hd.symm ▸ hi))).elim
  · simp [terminalSpokeLabels, hs, hd, hi, hx]

/-- A witness supplies a positive outward spoke at the chosen terminal and
positive spokes at the other specified terminals meeting its interior component. -/
theorem terminalWitness_spokes {T U : Finset V} {a : V} (hUT : U ⊆ T) (ha : a ∈ U)
    (horiented : ∀ e, G.dst e ∈ T → G.src e ∈ T)
    (w : E → ℝ) (hwit : Witness G w T ∅ U) :
    ∃ g ∈ terminalSpokeLabels G T, G.src g = a ∧ 0 < w g ∧
      ∀ i ∈ U.erase a, ∃ f ∈ terminalSpokeLabels G T, G.src f = i ∧ 0 < w f ∧
        Conn G ((terminalInteriorLabels G T).filter (fun e => 0 < w e)) (G.dst g) (G.dst f) := by
  classical
  obtain ⟨x, _, _, h⟩ := hwit
  obtain ⟨y, hy, g, hg, hlink⟩ := h a ha
  obtain ⟨hgR, gsrc, gdst⟩ := outward_spoke_of_link G horiented (hUT ha) hy.2.1 hlink
  refine ⟨g, hgR, gsrc, hg, ?_⟩
  intro i hi
  have hiU := (Finset.mem_erase.mp hi).2
  obtain ⟨z, hz, f, hf, hflink⟩ := h i hiU
  obtain ⟨hfR, fsrc, fdst⟩ := outward_spoke_of_link G horiented (hUT hiU) hz.2.1 hflink
  refine ⟨f, hfR, fsrc, hf, ?_⟩
  have hconn := (reach_iff_conn_positiveLabels G w T y z).mp
    (reach_trans G w (reach_symm G w hy) hz)
  simpa only [gdst, fdst, positiveLabels_eq_filter_terminalInteriorLabels] using hconn.2.2

omit [Fintype E] in
/-- A single positive spoke contributes positively to its source load. -/
theorem terminalSourceLoad_pos_of_spoke (R : Finset E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {f : E} (hf : f ∈ R) (hpos : 0 < w f) :
    0 < terminalSourceLoad G R w (G.src f) (G.dst f) := by
  classical
  unfold terminalSourceLoad spokeVertexLoad
  have hmem : f ∈ (R.filter (fun e => G.src e = G.src f)).filter (fun e => G.dst e = G.dst f) := by
    simp [hf]
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := w) (fun e _ => hw e) hmem)

theorem positive_interior_labels_update_spoke (T : Finset V) (w : E → ℝ)
    {g : E} (hg : g ∈ terminalSpokeLabels G T) (t : ℝ) :
    (terminalInteriorLabels G T).filter (fun e => 0 < Function.update w g t e) =
      (terminalInteriorLabels G T).filter (fun e => 0 < w e) := by
  classical
  have hs : G.src g ∈ T := (Finset.mem_filter.mp hg).2.1
  ext e
  by_cases h : e = g
  · subst e
    simp [terminalInteriorLabels, hs]
  · simp [Function.update_of_ne h]

end ForestCorrelations
