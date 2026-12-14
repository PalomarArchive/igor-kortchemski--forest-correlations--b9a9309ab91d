module

public import ForestCorrelations.Kernel.Choices.TwoSources

/-!
# Vertex-removal counting for the two-point numerator

After removing the two distinguished source vertices, a separated forest
can attach each remaining component to at most one source. In the off-diagonal
numerator, the component of the other endpoint must attach to the first source.
-/

public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- Labels joining separated vertices directly do not contribute to any of
their separated-event masses. -/
theorem massOn_sdiff_of_separated (w : E → ℝ) (L D : Finset E) (A : Finset E → Prop)
    {a b : V} (hD : ∀ e ∈ D, Link G e a b) :
    massOn G w L (fun F => A F ∧ ¬ Conn G F a b) =
      massOn G w (L \ D) (fun F => A F ∧ ¬ Conn G F a b) := by
  classical
  unfold massOn
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr Finset.sdiff_subset)
  intro F hF hNot
  refine ite_eq_right ?_
  intro h
  apply hNot
  apply Finset.mem_powerset.mpr
  intro e he
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hF) he,
    fun hd => h.2.2 (Relation.EqvGen.rel _ _ ⟨e, he, hD e hd⟩)⟩

private theorem separated_spoke_event_iff {F S T₁ T₂ : Finset E} {a b x : V}
    (hab : a ≠ b) (hFa : ∀ e ∈ F, G.src e ≠ a ∧ G.dst e ≠ a)
    (hFb : ∀ e ∈ F, G.src e ≠ b ∧ G.dst e ≠ b)
    (hT₁ : ∀ e ∈ T₁, G.src e = a ∧ G.dst e ≠ b)
    (hT₂ : ∀ e ∈ T₂, G.src e = b ∧ G.dst e ≠ a)
    (hS : S ⊆ T₁ ∪ T₂) :
    (IsForest G (F ∪ S) ∧ (Conn G (F ∪ S) x a ∧ ¬ Conn G (F ∪ S) a b)) ↔
      IsForest G F ∧ Set.InjOn (fun e => componentOf G F (G.dst e)) (S : Set E) ∧
        (x = a ∨ ∃ e ∈ S, e ∈ T₁ ∧ componentOf G F (G.dst e) = componentOf G F x) := by
  classical
  let S₁ := S ∩ T₁
  let S₂ := S ∩ T₂
  have covers : S₁ ∪ S₂ = S := by
    ext e
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun h => h.elim And.left And.left, fun he => (Finset.mem_union.mp (hS he)).elim
      (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩)⟩
  have hs₁ : ∀ e ∈ S₁, G.src e = a ∧ G.dst e ≠ b := fun e he => hT₁ e (Finset.mem_inter.mp he).2
  have hs₂ : ∀ e ∈ S₂, G.src e = b ∧ G.dst e ≠ a := fun e he => hT₂ e (Finset.mem_inter.mp he).2
  have forestEvent := isForest_separated_spoke_sources_iff G hab hFa hFb hs₁ hs₂
  rw [Finset.union_assoc, covers] at forestEvent
  have attachEvent (hne : x ≠ a) (hn : ¬ Conn G (F ∪ S) a b) :
      Conn G (F ∪ S) x a ↔
        ∃ e ∈ S, e ∈ T₁ ∧ componentOf G F (G.dst e) = componentOf G F x := by
    have organize : F ∪ S₁ ∪ S₂ = F ∪ S := by rw [Finset.union_assoc, covers]
    have hevent := conn_first_source_iff_of_separated G hab hFa hFb hs₁ hs₂ hne (organize ▸ hn)
    rw [organize] at hevent
    simpa only [S₁, Finset.mem_inter, and_assoc] using hevent
  constructor
  · rintro ⟨hf, hx, hn⟩
    obtain ⟨hf, hi⟩ := forestEvent.mp ⟨hf, hn⟩
    refine ⟨hf, hi, ?_⟩
    by_cases h : x = a
    · exact Or.inl h
    · exact Or.inr ((attachEvent h hn).mp hx)
  · rintro ⟨hf, hi, hall⟩
    obtain ⟨hf, hn⟩ := forestEvent.mpr ⟨hf, hi⟩
    refine ⟨hf, ?_, hn⟩
    by_cases h : x = a
    · rw [h]
      exact conn_refl G _ _
    · exact (attachEvent h hn).mpr (hall.resolve_left h)

/-- A common counting expression for the diagonal and off-diagonal
vertex-removal numerators. The first-source marked weight appears only in the
off-diagonal case. The direct links between the two sources can be removed
before invoking this identity. -/
theorem massOn_separated_spoke_sources [Finite V] {L T₁ T₂ : Finset E} {a b x : V}
    (hab : a ≠ b)
    (hLa : ∀ e ∈ L, G.src e ≠ a ∧ G.dst e ≠ a)
    (hLb : ∀ e ∈ L, G.src e ≠ b ∧ G.dst e ≠ b)
    (hT₁ : ∀ e ∈ T₁, G.src e = a ∧ G.dst e ≠ b)
    (hT₂ : ∀ e ∈ T₂, G.src e = b ∧ G.dst e ≠ a)
    (w : E → ℝ) :
    massOn G w (L ∪ (T₁ ∪ T₂)) (fun F => Conn G F x a ∧ ¬ Conn G F a b) =
      ∑ F ∈ L.powerset.filter (IsForest G), (∏ e ∈ F, w e) *
        if x = a then
          ∏ C : Component G F,
            (1 + ∑ e ∈ (T₁ ∪ T₂).filter (fun e => componentOf G F (G.dst e) = C), w e)
        else
          (∑ e ∈ T₁.filter (fun e => componentOf G F (G.dst e) = componentOf G F x), w e) *
            ∏ C ∈ (Finset.univ : Finset (Component G F)).erase (componentOf G F x),
              (1 + ∑ e ∈ (T₁ ∪ T₂).filter (fun e => componentOf G F (G.dst e) = C), w e) := by
  classical
  have hdisj : Disjoint L (T₁ ∪ T₂) := by
    refine Finset.disjoint_left.mpr fun e he h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (hLa e he).1 (hT₁ e h).1
    · exact (hLb e he).1 (hT₂ e h).1
  have hinter : (T₁ ∪ T₂) ∩ T₁ = T₁ := Finset.inter_eq_right.mpr Finset.subset_union_left
  simp only [massOn, Finset.sum_filter]
  rw [sum_powerset_union_split hdisj]
  apply Finset.sum_congr rfl
  intro F hF
  have hFL := Finset.mem_powerset.mp hF
  have avoids_a : ∀ e ∈ F, G.src e ≠ a ∧ G.dst e ≠ a := fun e he => hLa e (hFL he)
  have avoids_b : ∀ e ∈ F, G.src e ≠ b ∧ G.dst e ≠ b := fun e he => hLb e (hFL he)
  let p : E → Component G F := fun e => componentOf G F (G.dst e)
  have event (S : Finset E) (hs : S ∈ (T₁ ∪ T₂).powerset) :=
    separated_spoke_event_iff G (x := x) hab avoids_a avoids_b hT₁ hT₂ (Finset.mem_powerset.mp hs)
  by_cases hforest : IsForest G F
  · have extensions :
        (∑ S ∈ (T₁ ∪ T₂).powerset, if Set.InjOn p (S : Set E) ∧
          (x = a ∨ ∃ e ∈ S, e ∈ T₁ ∧ p e = componentOf G F x) then ∏ e ∈ S, w e else 0) =
        if x = a then ∏ C, (1 + ∑ e ∈ T₁ ∪ T₂, if p e = C then w e else 0)
        else (∑ e ∈ T₁, if p e = componentOf G F x then w e else 0) *
          ∏ C ∈ Finset.univ.erase (componentOf G F x),
            (1 + ∑ e ∈ T₁ ∪ T₂, if p e = C then w e else 0) := by
      by_cases hx : x = a
      · simpa only [hx, true_or, and_true, ite_true, Finset.sum_filter] using
          (sum_prod_injOn_eq_prod_fibers (T₁ ∪ T₂) p w)
      · simpa only [hx, false_or, ite_false, Finset.sum_filter, hinter] using
          (sum_prod_injOn_marked_fiber (T₁ ∪ T₂) T₁ p (componentOf G F x) w)
    rw [ite_eq_left hforest, ← extensions, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hST := Finset.mem_powerset.mp hS
    have hdisj' : Disjoint F S := Finset.disjoint_left.mpr fun _ hf hs =>
      Finset.disjoint_left.mp hdisj (hFL hf) (hST hs)
    simp only [event S hS, hforest, true_and, Finset.prod_union hdisj']
    split <;> simp
  · rw [ite_eq_right hforest]
    apply Finset.sum_eq_zero
    intro S hS
    have hnot := fun h => hforest ((event S hS).mp h).1
    exact ite_eq_right hnot

private theorem sum_marked_spoke_fibers_swap {R : Type*} [CommSemiring R]
    (Q : Finset (Finset E)) (T : Finset E) (x : V) (w : E → R) (c : Finset E → R) :
    ∑ F ∈ Q, c F * (∑ e ∈ T.filter (fun e => Conn G F (G.dst e) x), w e) =
      ∑ e ∈ T, w e * (∑ F ∈ Q.filter (fun F => Conn G F (G.dst e) x), c F) := by
  classical
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro F _
  split <;> simp [mul_comm, *]

/-- The off-diagonal vertex-removal numerator is a weighted sum over first
source labels of the smaller two-point numerators. The combined spoke set
supplies the loads in every remaining component. -/
theorem massOn_separated_spoke_sources_off_diagonal [Finite V] {L T₁ T₂ : Finset E} {a b x : V}
    (hab : a ≠ b) (hx : x ≠ a)
    (hLa : ∀ e ∈ L, G.src e ≠ a ∧ G.dst e ≠ a)
    (hLb : ∀ e ∈ L, G.src e ≠ b ∧ G.dst e ≠ b)
    (hT₁ : ∀ e ∈ T₁, G.src e = a ∧ G.dst e ≠ b)
    (hT₂ : ∀ e ∈ T₂, G.src e = b ∧ G.dst e ≠ a)
    (w : E → ℝ) :
    massOn G w (L ∪ (T₁ ∪ T₂)) (fun F => Conn G F x a ∧ ¬ Conn G F a b) =
      ∑ e ∈ T₁, w e * ∑ F ∈ L.powerset.filter (fun F => IsForest G F ∧ Conn G F (G.dst e) x),
        (∏ f ∈ F, w f) *
          ∏ C ∈ (Finset.univ : Finset (Component G F)).erase (componentOf G F x),
            (1 + ∑ f ∈ (T₁ ∪ T₂).filter (fun f => componentOf G F (G.dst f) = C), w f) := by
  classical
  rw [massOn_separated_spoke_sources G hab hLa hLb hT₁ hT₂ w]
  simp only [ite_eq_right hx, componentOf_eq_iff]
  let c (F : Finset E) := (∏ f ∈ F, w f) *
    ∏ C ∈ (Finset.univ : Finset (Component G F)).erase (componentOf G F x),
      (1 + ∑ f ∈ (T₁ ∪ T₂).filter (fun f => componentOf G F (G.dst f) = C), w f)
  calc
    _ = ∑ F ∈ L.powerset.filter (IsForest G),
        c F * ∑ e ∈ T₁.filter (fun e => Conn G F (G.dst e) x), w e := by
      apply Finset.sum_congr rfl
      intro F _
      simp only [c, mul_left_comm, mul_comm]
    _ = _ := by
      rw [sum_marked_spoke_fibers_swap G]
      simp only [Finset.filter_filter, c]

end ForestCorrelations

end
