module

public import ForestCorrelations.Forest.Insertion
public import ForestCorrelations.Forest.Mass

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E) (w : E → ℝ)

/-- Every finite set of labels has a forest with the same connectivity. -/
theorem exists_spanning_forest (L : Finset E) :
    ∃ F ⊆ L, IsForest G F ∧ ∀ x y, Conn G F x y ↔ Conn G L x y := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, isForest_empty G, fun _ _ => Iff.rfl⟩
  | @insert e L he ih =>
    obtain ⟨F, hFL, hF, hEq⟩ := ih
    by_cases h : Conn G F (G.src e) (G.dst e)
    · refine ⟨F, hFL.trans (Finset.subset_insert e L), hF, fun x y => ⟨
        conn_mono G (hFL.trans (Finset.subset_insert e L)), ?_⟩⟩
      intro hxy
      rcases (conn_insert G L e x y).mp hxy with old | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact (hEq x y).mpr old
      · exact conn_trans G ((hEq _ _).mpr hx) (conn_trans G h ((hEq _ _).mpr hy))
      · exact conn_trans G ((hEq _ _).mpr hx)
          (conn_trans G (conn_symm G h) ((hEq _ _).mpr hy))
    · refine ⟨insert e F, Finset.insert_subset_insert _ hFL,
        (isForest_insert_iff G (fun hm => he (hFL hm))).mpr ⟨hF, h⟩, fun x y => ?_⟩
      rw [conn_insert, conn_insert]
      simp only [InsertionConn, hEq]

variable [Fintype E]

/-- Positive labels of the induced network outside `S`. -/
def positiveLabels (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => 0 < w e ∧ G.src e ∉ S ∧ G.dst e ∉ S

theorem reach_iff_conn_positiveLabels (S : Finset V) (x y : V) :
    Reach G w S x y ↔ x ∉ S ∧ y ∉ S ∧ Conn G (positiveLabels G w S) x y := by
  classical
  unfold Reach Conn
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · apply Relation.EqvGen.mono
    rintro a b ⟨ha, hb, e, he, hlink⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, ?_⟩, hlink⟩
    rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · simpa only [hs, hd] using And.intro ha hb
    · simpa only [hs, hd] using And.intro hb ha
  · apply Relation.EqvGen.mono
    rintro a b ⟨e, he, hlink⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨hw, hs, hd⟩
    refine ⟨?_, ?_, e, hw, hlink⟩
    · rcases hlink with ⟨hsrc, _⟩ | ⟨_, hdst⟩
      · rwa [← hsrc]
      · rwa [← hdst]
    · rcases hlink with ⟨_, hdst⟩ | ⟨hsrc, _⟩
      · rwa [← hdst]
      · rwa [← hsrc]

/-- Vertices removed from an induced network remain isolated when we keep
the ambient vertex type and restrict the allowed labels. -/
theorem conn_of_positiveLabels_excluded {S : Finset V} {x y : V}
    (hxy : Conn G (positiveLabels G w S) x y) :
    x = y ∨ (x ∉ S ∧ y ∉ S) := by
  classical
  induction hxy with
  | rel a b h =>
    obtain ⟨e, he, hab⟩ := h
    obtain ⟨_, hs, hd⟩ := (Finset.mem_filter.mp he).2
    right
    rcases hab with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
    · exact ⟨hsrc ▸ hs, hdst ▸ hd⟩
    · exact ⟨hdst ▸ hd, hsrc ▸ hs⟩
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx, _⟩
    · exact ih₂
    rcases ih₂ with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, by assumption⟩
    · exact Or.inr ⟨hx, hz⟩

omit [Fintype E] in
/-- Positive reachability persists when fewer vertices are removed. -/
theorem reach_mono_deleted {S T : Finset V} (hST : S ⊆ T) {x y : V}
    (h : Reach G w T x y) : Reach G w S x y := by
  obtain ⟨hx, hy, hxy⟩ := h
  refine ⟨fun hm => hx (hST hm), fun hm => hy (hST hm), ?_⟩
  exact Relation.EqvGen.mono
    (fun _ _ ⟨hi, hj, he⟩ => ⟨fun hm => hi (hST hm), fun hm => hj (hST hm), he⟩) _ _ hxy

omit [Fintype E] in
/-- A positive forest connection survives deletion of vertices outside its
component. The proof follows the equivalence closure generating the connection. -/
theorem reach_of_positive_conn_avoiding {S : Finset V} {F : Finset E} {root x y : V}
    (hw : ∀ e ∈ F, 0 < w e) (hS : ∀ z ∈ S, ¬ Conn G F root z)
    (hxy : Conn G F x y) (hx : Conn G F root x) : Reach G w S x y := by
  classical
  have hnot {z : V} (h : Conn G F root z) : z ∉ S := fun hz => hS z hz h
  refine ⟨hnot hx, hnot (conn_trans G hx hxy), ?_⟩
  revert hx
  induction hxy with
  | rel a b h =>
    intro ha
    obtain ⟨e, he, hlink⟩ := h
    have hb := conn_trans G ha (Relation.EqvGen.rel _ _ ⟨e, he, hlink⟩)
    exact Relation.EqvGen.rel _ _ ⟨hnot ha, hnot hb, e, hw e he, hlink⟩
  | refl _ => exact fun _ => Relation.EqvGen.refl _
  | symm _ _ h ih =>
    intro hx
    exact Relation.EqvGen.symm _ _ (ih (conn_trans G hx (conn_symm G h)))
  | trans _ _ _ h₁ _ ih₁ ih₂ =>
    intro hx
    exact Relation.EqvGen.trans _ _ _ (ih₁ hx) (ih₂ (conn_trans G hx h₁))

/-- The excluded vertices are isolated in a spanning forest of the available
positive labels, and its connectivity on remaining vertices is unchanged. -/
theorem exists_positive_forest_outside (S : Finset V) :
    ∃ F, IsForest G F ∧ (∀ e ∈ F, 0 < w e) ∧
      (∀ x y, x ∈ S → Conn G F x y → x = y) ∧
      (∀ x y, x ∉ S → y ∉ S → (Conn G F x y ↔ Reach G w S x y)) := by
  classical
  obtain ⟨F, hFsub, hF, hEq⟩ := exists_spanning_forest G (positiveLabels G w S)
  refine ⟨F, hF, fun e he => (Finset.mem_filter.mp (hFsub he)).2.1, ?_, ?_⟩
  · intro x y hx hxy
    exact (conn_of_positiveLabels_excluded G w ((hEq x y).mp hxy)).elim id
      (fun h => (h.1 hx).elim)
  · intro x y hx hy
    rw [hEq, reach_iff_conn_positiveLabels]
    simp [hx, hy]

end ForestCorrelations
