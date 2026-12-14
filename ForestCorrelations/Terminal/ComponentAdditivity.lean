module

public import ForestCorrelations.Terminal.Components
public import ForestCorrelations.Terminal.GlueForest

/-!
# Additivity over the positive interior components

Every nonzero label belongs to exactly one positive interior component once
positive terminal-to-terminal labels are absent. Binary gluing therefore
iterates across the component pieces with the same terminal set at every step.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations.Components

universe u v
variable {V : Type u} {E : Type v}

/-- Keep the weights on the given labels and put zero elsewhere. -/
def restrictWeight (w : E → ℝ) (L : Finset E) (e : E) : ℝ :=
  if e ∈ L then w e else 0

@[simp] theorem restrictWeight_of_mem {w : E → ℝ} {L : Finset E} {e : E} (he : e ∈ L) :
    restrictWeight w L e = w e := by simp [restrictWeight, he]

@[simp] theorem restrictWeight_of_notMem {w : E → ℝ} {L : Finset E} {e : E} (he : e ∉ L) :
    restrictWeight w L e = 0 := by simp [restrictWeight, he]

theorem restrictWeight_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (L : Finset E) :
    ∀ e, 0 ≤ restrictWeight w L e := by
  intro e
  by_cases he : e ∈ L <;> simp [he, hw]

/-- Restricting available labels is equivalent to setting the excluded label
weights to zero, for every forest event. -/
theorem mass_restrictWeight_eq_massOn [Fintype E] (G : Network V E) (w : E → ℝ)
    (L : Finset E) (A : Finset E → Prop) : mass G (restrictWeight w L) A = massOn G w L A := by
  classical
  rw [← massOn_eq_mass_of_zero_outside G (restrictWeight w L) L A
    (fun _ he => restrictWeight_of_notMem he)]
  unfold massOn
  apply Finset.sum_congr rfl
  intro F hF
  split
  · apply Finset.prod_congr rfl
    intro e he
    exact restrictWeight_of_mem ((Finset.mem_powerset.mp hF) he)
  · rfl

variable [Fintype E] (G : Network V E) (w : E → ℝ) (T : Finset V)

/-- All labels belonging to the selected positive interior components. -/
def componentLabelsUnion (s : Finset (Component G (positiveLabels G w T))) : Finset E :=
  s.biUnion (pieceLabels G w T)

theorem pieceWeight_eq_restrictWeight (C : Component G (positiveLabels G w T)) :
    pieceWeight G w T C = restrictWeight w (pieceLabels G w T C) := by
  unfold pieceWeight restrictWeight
  rfl

/-- Different component pieces have disjoint label sets. -/
theorem disjoint_pieceLabels {C D : Component G (positiveLabels G w T)} (hCD : C ≠ D) :
    Disjoint (pieceLabels G w T C) (pieceLabels G w T D) := by
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  exact hCD ((mem_pieceLabels.mp he).2.2.symm.trans (mem_pieceLabels.mp hf).2.2)

/-- A common endpoint of labels from distinct pieces must be a terminal. -/
theorem sharedEndpointsIn_pieceLabels {C D : Component G (positiveLabels G w T)} (hCD : C ≠ D) :
    Glue.SharedEndpointsIn G T (pieceLabels G w T C) (pieceLabels G w T D) := by
  unfold Glue.SharedEndpointsIn
  intro e he f hf x hx hy
  by_contra hn
  unfold Glue.Endpoint at hx hy
  exact hCD (eq_of_mem_pieceLabels_of_common_vertex he hf hx hy hn)

/-- Fresh pieces are disjoint from the union of the pieces selected so far. -/
theorem disjoint_pieceLabels_componentLabelsUnion {C : Component G (positiveLabels G w T)}
    {s : Finset (Component G (positiveLabels G w T))} (hC : C ∉ s) :
    Disjoint (pieceLabels G w T C) (componentLabelsUnion G w T s) := by
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  obtain ⟨D, hD, hf⟩ := Finset.mem_biUnion.mp hf
  exact Finset.disjoint_left.mp (disjoint_pieceLabels G w T (C := C) (D := D) (fun h => hC (h.symm ▸ hD))) he hf

/-- All shared endpoints between a fresh piece and the earlier pieces are
terminals. -/
theorem sharedEndpointsIn_pieceLabels_componentLabelsUnion {C : Component G (positiveLabels G w T)}
    {s : Finset (Component G (positiveLabels G w T))} (hC : C ∉ s) :
    Glue.SharedEndpointsIn G T (pieceLabels G w T C) (componentLabelsUnion G w T s) := by
  unfold Glue.SharedEndpointsIn
  intro e he f hf x hx hy
  obtain ⟨D, hD, hf⟩ := Finset.mem_biUnion.mp hf
  have shared := sharedEndpointsIn_pieceLabels G w T (C := C) (D := D) (fun h => hC (h.symm ▸ hD))
  unfold Glue.SharedEndpointsIn at shared
  exact shared e he f hf x hx hy

/-- When positive interterminal labels are absent, all nonzero label weights
occur in the union of the pieces. -/
theorem mem_componentLabelsUnion_univ_of_weight_ne_zero [Fintype V]
    (hw : ∀ e, 0 ≤ w e) (hinter : NoPositiveInterterminal G w T) {e : E} (he : w e ≠ 0) :
    e ∈ componentLabelsUnion G w T Finset.univ := by
  have hpos : 0 < w e := lt_of_le_of_ne (hw e) he.symm
  have hnon : G.src e ∉ T ∨ G.dst e ∉ T := by
    by_cases hs : G.src e ∈ T
    · exact Or.inr fun ht => hinter e hpos ⟨hs, ht⟩
    · exact Or.inl hs
  exact Finset.mem_biUnion.mpr ⟨labelComponent G w T e, Finset.mem_univ _,
    mem_pieceLabels.mpr ⟨hpos, hnon, rfl⟩⟩

/-- Restriction to all the component pieces recovers the original weights. -/
theorem restrictWeight_componentLabelsUnion_univ [Fintype V]
    (hw : ∀ e, 0 ≤ w e) (hinter : NoPositiveInterterminal G w T) :
    restrictWeight w (componentLabelsUnion G w T Finset.univ) = w := by
  funext e
  by_cases he : e ∈ componentLabelsUnion G w T Finset.univ
  · exact restrictWeight_of_mem he
  · have hzero : w e = 0 := by
      by_contra h
      exact he (mem_componentLabelsUnion_univ_of_weight_ne_zero G w T hw hinter h)
    simp [he, hzero]

private theorem componentLabelsUnion_insert (C : Component G (positiveLabels G w T))
    (s : Finset (Component G (positiveLabels G w T))) :
    componentLabelsUnion G w T (insert C s) = pieceLabels G w T C ∪ componentLabelsUnion G w T s := by
  simp [componentLabelsUnion, Finset.biUnion_insert]

/-- A normalized quantity additive under binary gluing adds over every
finite collection of positive interior component pieces. -/
theorem sum_pieceWeight_of_binary (value : (E → ℝ) → ℝ)
    (binary : ∀ L₁ L₂ : Finset E, Disjoint L₁ L₂ → Glue.SharedEndpointsIn G T L₁ L₂ →
      value (restrictWeight w (L₁ ∪ L₂)) =
        value (restrictWeight w L₁) + value (restrictWeight w L₂))
    (s : Finset (Component G (positiveLabels G w T))) :
    value (restrictWeight w (componentLabelsUnion G w T s)) =
      ∑ C ∈ s, value (pieceWeight G w T C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have shared : Glue.SharedEndpointsIn G T ∅ ∅ := by
      unfold Glue.SharedEndpointsIn
      simp
    have hb := binary ∅ ∅ (by simp) shared
    have hz : value (restrictWeight w ∅) = 0 :=
      add_eq_left.mp (by simpa only [Finset.empty_union] using hb.symm)
    simpa [componentLabelsUnion] using hz
  | @insert C s hC ih =>
    have hb := binary (pieceLabels G w T C) (componentLabelsUnion G w T s)
      (disjoint_pieceLabels_componentLabelsUnion G w T hC)
      (sharedEndpointsIn_pieceLabels_componentLabelsUnion G w T hC)
    rw [componentLabelsUnion_insert, hb, ← pieceWeight_eq_restrictWeight, ih, Finset.sum_insert hC]

/-- Binary normalized gluing gives the exact normalized triple decomposition
used for the converse strictness criterion. -/
theorem normalizedN_eq_sum_pieceWeight_of_binary [Fintype V] (a b c : V)
    (hw : ∀ e, 0 ≤ w e) (hinter : NoPositiveInterterminal G w T)
    (binary : ∀ L₁ L₂ : Finset E, Disjoint L₁ L₂ → Glue.SharedEndpointsIn G T L₁ L₂ →
      normalizedN G (restrictWeight w (L₁ ∪ L₂)) T a b c =
        normalizedN G (restrictWeight w L₁) T a b c + normalizedN G (restrictWeight w L₂) T a b c) :
    normalizedN G w T a b c =
      ∑ C : Component G (positiveLabels G w T), normalizedN G (pieceWeight G w T C) T a b c := by
  simpa only [restrictWeight_componentLabelsUnion_univ G w T hw hinter] using
    sum_pieceWeight_of_binary G w T (fun v => normalizedN G v T a b c) binary Finset.univ

/-- Binary normalized gluing gives the exact normalized two-pair decomposition
used for the converse strictness criterion. -/
theorem normalizedP_eq_sum_pieceWeight_of_binary [Fintype V] (a b c d : V)
    (hw : ∀ e, 0 ≤ w e) (hinter : NoPositiveInterterminal G w T)
    (binary : ∀ L₁ L₂ : Finset E, Disjoint L₁ L₂ → Glue.SharedEndpointsIn G T L₁ L₂ →
      normalizedP G (restrictWeight w (L₁ ∪ L₂)) T a b c d =
        normalizedP G (restrictWeight w L₁) T a b c d + normalizedP G (restrictWeight w L₂) T a b c d) :
    normalizedP G w T a b c d =
      ∑ C : Component G (positiveLabels G w T), normalizedP G (pieceWeight G w T C) T a b c d := by
  simpa only [restrictWeight_componentLabelsUnion_univ G w T hw hinter] using
    sum_pieceWeight_of_binary G w T (fun v => normalizedP G v T a b c d) binary Finset.univ

end ForestCorrelations.Components

end
