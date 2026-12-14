module

public import ForestCorrelations.Kernel.Choices.Marked

/-!
# Spoke sums with two separated source vertices

When the two sources remain disconnected, no old component can receive a
spoke from each of them. Acyclicity further excludes a repeated spoke from
either source into one old component.
-/

public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The vertex joined to a new source is in an old component met by a spoke,
unless it is the source itself. -/
theorem conn_spokes_source_iff {F S : Finset E} {root x : V}
    (hF : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root) (hS : ∀ e ∈ S, G.src e = root) :
    Conn G (F ∪ S) x root ↔ SpokeAttached G F S root x := by
  rw [conn_union_spokes_iff G hF hS]
  constructor
  · rintro (hc | ⟨ha, _⟩)
    · exact Or.inl ((conn_root_iff_of_avoids G hF hc).mpr rfl)
    · exact ha
  · exact fun ha => Or.inr ⟨ha, Or.inl rfl⟩

private theorem avoids_secondary_source {F S : Finset E} {a b : V} (hab : a ≠ b)
    (hF : ∀ e ∈ F, G.src e ≠ b ∧ G.dst e ≠ b)
    (hS : ∀ e ∈ S, G.src e = a ∧ G.dst e ≠ b) :
    ∀ e ∈ F ∪ S, G.src e ≠ b ∧ G.dst e ≠ b := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact hF e he
  · exact ⟨(hS e he).1.trans_ne hab, (hS e he).2⟩

/-- Separation of the two sources is equivalent to disjointness of the old
components hit by their respective spokes. -/
theorem disconnected_spoke_sources_iff {F S₁ S₂ : Finset E} {a b : V} (hab : a ≠ b)
    (hFa : ∀ e ∈ F, G.src e ≠ a ∧ G.dst e ≠ a)
    (hFb : ∀ e ∈ F, G.src e ≠ b ∧ G.dst e ≠ b)
    (hS₁ : ∀ e ∈ S₁, G.src e = a ∧ G.dst e ≠ b)
    (hS₂ : ∀ e ∈ S₂, G.src e = b ∧ G.dst e ≠ a) :
    (¬ Conn G (F ∪ S₁ ∪ S₂) a b) ↔
      ∀ e ∈ S₁, ∀ f ∈ S₂, componentOf G F (G.dst e) ≠ componentOf G F (G.dst f) := by
  have avoids_b := avoids_secondary_source G hab hFb hS₁
  rw [conn_spokes_source_iff G avoids_b (fun e he => (hS₂ e he).1)]
  constructor
  · intro hn e he f hf hcomp
    apply hn
    right
    refine ⟨f, hf, ?_⟩
    apply (conn_spokes_source_iff G hFa (fun e he => (hS₁ e he).1)).mpr
    exact Or.inr ⟨e, he, (componentOf_eq_iff G F).mp hcomp⟩
  · intro h
    rintro (heq | ⟨f, hf, hconn⟩)
    · exact hab heq
    · rcases (conn_spokes_source_iff G hFa (fun e he => (hS₁ e he).1)).mp hconn
        with heq | ⟨e, he, hc⟩
      · exact (hS₂ f hf).2 heq
      · exact h e he f hf ((componentOf_eq_iff G F).mpr hc)

/-- The two sources remain disconnected in an acyclic extension exactly when
the union of their spokes chooses at most one label from each old component. -/
theorem isForest_separated_spoke_sources_iff {F S₁ S₂ : Finset E} {a b : V} (hab : a ≠ b)
    (hFa : ∀ e ∈ F, G.src e ≠ a ∧ G.dst e ≠ a)
    (hFb : ∀ e ∈ F, G.src e ≠ b ∧ G.dst e ≠ b)
    (hS₁ : ∀ e ∈ S₁, G.src e = a ∧ G.dst e ≠ b)
    (hS₂ : ∀ e ∈ S₂, G.src e = b ∧ G.dst e ≠ a) :
    (IsForest G (F ∪ S₁ ∪ S₂) ∧ ¬ Conn G (F ∪ S₁ ∪ S₂) a b) ↔
      IsForest G F ∧ Set.InjOn (fun e => componentOf G F (G.dst e)) (↑(S₁ ∪ S₂) : Set E) := by
  have avoids_b := avoids_secondary_source G hab hFb hS₁
  have disjointLabel : ∀ e ∈ S₁, e ∉ S₂ := by
    intro e he hf
    exact hab ((hS₁ e he).1.symm.trans (hS₂ e hf).1)
  have connOld (h : ∀ e ∈ S₁, ∀ f ∈ S₂, componentOf G F (G.dst e) ≠ componentOf G F (G.dst f))
      {e f : E} (he : e ∈ S₂) :
      Conn G (F ∪ S₁) (G.dst e) (G.dst f) ↔ Conn G F (G.dst e) (G.dst f) := by
    rw [conn_union_spokes_iff G hFa (fun e he => (hS₁ e he).1)]
    constructor
    · rintro (hc | ⟨ha, _⟩)
      · exact hc
      · rcases ha with heq | ⟨g, hg, hc⟩
        · exact ((hS₂ e he).2 heq).elim
        · exact (h g hg e he ((componentOf_eq_iff G F).mpr hc)).elim
    · exact Or.inl
  rw [disconnected_spoke_sources_iff G hab hFa hFb hS₁ hS₂,
    isForest_union_spokes_iff G avoids_b (fun e he => (hS₂ e he).1),
    isForest_union_spokes_iff G hFa (fun e he => (hS₁ e he).1)]
  constructor
  · rintro ⟨⟨⟨hforest, hi₁⟩, hi₂⟩, hcross⟩
    refine ⟨hforest, ?_⟩
    intro e he f hf hcomp
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact hi₁ he hf hcomp
    · exact (hcross e he f hf hcomp).elim
    · exact (hcross f hf e he hcomp.symm).elim
    · exact hi₂ he hf ((componentOf_eq_iff G (F ∪ S₁)).mpr
        ((connOld hcross he).mpr ((componentOf_eq_iff G F).mp hcomp)))
  · rintro ⟨hforest, hi⟩
    have hcross e (he : e ∈ S₁) f (hf : f ∈ S₂) :
        componentOf G F (G.dst e) ≠ componentOf G F (G.dst f) := by
      intro hcomp
      have heq := hi (Finset.mem_union_left S₂ he) (Finset.mem_union_right S₁ hf) hcomp
      exact disjointLabel e he (heq.symm ▸ hf)
    refine ⟨⟨⟨hforest, ?_⟩, ?_⟩, hcross⟩
    · exact fun _ he _ hf hc => hi (Finset.mem_union_left S₂ he) (Finset.mem_union_left S₂ hf) hc
    · exact fun _ he _ hf hc => hi (Finset.mem_union_right S₁ he) (Finset.mem_union_right S₁ hf)
        ((componentOf_eq_iff G F).mpr ((connOld hcross he).mp ((componentOf_eq_iff G _).mp hc)))

/-- In a configuration separating the two sources, reaching the first source
from an old vertex is equivalent to choosing a first-source spoke in its
component. -/
theorem conn_first_source_iff_of_separated {F S₁ S₂ : Finset E} {a b x : V} (hab : a ≠ b)
    (hFa : ∀ e ∈ F, G.src e ≠ a ∧ G.dst e ≠ a)
    (hFb : ∀ e ∈ F, G.src e ≠ b ∧ G.dst e ≠ b)
    (hS₁ : ∀ e ∈ S₁, G.src e = a ∧ G.dst e ≠ b)
    (hS₂ : ∀ e ∈ S₂, G.src e = b ∧ G.dst e ≠ a)
    (hx : x ≠ a) (hsep : ¬ Conn G (F ∪ S₁ ∪ S₂) a b) :
    Conn G (F ∪ S₁ ∪ S₂) x a ↔
      ∃ e ∈ S₁, componentOf G F (G.dst e) = componentOf G F x := by
  have avoids_b := avoids_secondary_source G hab hFb hS₁
  rw [conn_union_spokes_iff G avoids_b (fun e he => (hS₂ e he).1),
    conn_spokes_source_iff G hFa (fun e he => (hS₁ e he).1)]
  constructor
  · rintro (ha | ⟨_, hb⟩)
    · rcases ha with heq | ⟨e, he, hc⟩
      · exact (hx heq).elim
      · exact ⟨e, he, (componentOf_eq_iff G F).mpr hc⟩
    · exact (hsep ((conn_spokes_source_iff G avoids_b (fun e he => (hS₂ e he).1)).mpr hb)).elim
  · rintro ⟨e, he, hc⟩
    exact Or.inl (Or.inr ⟨e, he, (componentOf_eq_iff G F).mp hc⟩)

end ForestCorrelations

end
