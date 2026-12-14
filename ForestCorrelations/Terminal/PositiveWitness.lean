module

public import ForestCorrelations.Forest.Positive

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E) (w : E → ℝ)

theorem link_symm {e : E} {x y : V} (h : Link G e x y) : Link G e y x := h.symm

theorem reach_refl {S : Finset V} {x : V} (hx : x ∉ S) : Reach G w S x x :=
  ⟨hx, hx, Relation.EqvGen.refl _⟩

theorem reach_symm {S : Finset V} {x y : V} (h : Reach G w S x y) : Reach G w S y x :=
  ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

theorem reach_trans {S : Finset V} {x y z : V}
    (hxy : Reach G w S x y) (hyz : Reach G w S y z) : Reach G w S x z :=
  ⟨hxy.1, hyz.2.1, Relation.EqvGen.trans _ _ _ hxy.2.2 hyz.2.2⟩

theorem reach_of_positive_link {S : Finset V} {x y : V} (hx : x ∉ S) (hy : y ∉ S)
    {e : E} (he : 0 < w e) (hlink : Link G e x y) : Reach G w S x y :=
  ⟨hx, hy, Relation.EqvGen.rel _ _ ⟨hx, hy, e, he, hlink⟩⟩

/-- A positive connection to a distinguished removed vertex enters it along
an edge from the original component in the smaller induced graph. -/
theorem exists_positive_exit {S : Finset V} {x a : V} (hx : x ∉ insert a S)
    (hxa : Reach G w S x a) :
    ∃ y, Reach G w (insert a S) x y ∧ ∃ e, 0 < w e ∧ Link G e y a := by
  classical
  by_contra! hno
  let P := Reach G w (insert a S) x
  let R := fun i j => i ∉ S ∧ j ∉ S ∧ ∃ e, 0 < w e ∧ Link G e i j
  have step {i j : V} (hij : R i j) (hi : P i) : P j := by
    obtain ⟨_, hj, e, he, hlink⟩ := hij
    by_cases hja : j = a
    · subst j
      exact (hno i hi e he hlink).elim
    · have hnotj : j ∉ insert a S := fun hmem =>
        (Finset.mem_insert.mp hmem).elim hja hj
      exact reach_trans G w hi (reach_of_positive_link G w hi.2.1 hnotj he hlink)
  have inv {i j : V} (h : Relation.EqvGen R i j) : P i ↔ P j := by
    induction h with
    | rel i j h =>
      obtain ⟨hi, hj, e, he, hlink⟩ := h
      exact ⟨step ⟨hi, hj, e, he, hlink⟩, step ⟨hj, hi, e, he, link_symm G hlink⟩⟩
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have ha := (inv hxa.2.2).mp (reach_refl G w hx)
  exact ha.2.1 (Finset.mem_insert_self _ _)

/-- Reachability of `b,c` after deleting `a`, plus reachability of `a` before
its deletion, is exactly the component witness in the association theorem.
The ambient deleted set `S` can contain additional excluded vertices. -/
theorem witness_pair_adjacent_iff {S : Finset V} {a b c : V} (ha : a ∉ S) :
    Witness G w (insert a S) {b,c} {a} ↔
      Reach G w (insert a S) b c ∧ Reach G w S b a := by
  classical
  have subset : S ⊆ insert a S := Finset.subset_insert _ _
  constructor
  · rintro ⟨x, _, hcontains, hadjacent⟩
    obtain ⟨y, hxy, e, he, hya⟩ := hadjacent a (by simp)
    have hxb := hcontains b (by simp)
    have hxc := hcontains c (by simp)
    have hby := reach_trans G w (reach_symm G w hxb) hxy
    exact ⟨reach_trans G w (reach_symm G w hxb) hxc,
      reach_trans G w (reach_mono_deleted G w subset hby)
        (reach_of_positive_link G w (fun hm => hby.2.1 (subset hm)) ha he hya)⟩
  · rintro ⟨hbc, hba⟩
    obtain ⟨y, hy, e, he, hya⟩ := exists_positive_exit G w hbc.1 hba
    refine ⟨b, hbc.1, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact reach_refl G w hbc.1
      · have : z = c := Finset.mem_singleton.mp hz
        subst z
        exact hbc
    · intro z hz
      have : z = a := Finset.mem_singleton.mp hz
      subst z
      exact ⟨y, hy, e, he, hya⟩

/-- Adjacency of two terminals to the same positive interior component
produces a positive connection wherever both terminals are retained. -/
theorem reach_from_shared_component {T S : Finset V} {b c : V} (hST : S ⊆ T)
    (hb : b ∉ S) (hc : c ∉ S) (hwit : Witness G w T ∅ {b,c}) : Reach G w S b c := by
  classical
  obtain ⟨x, _, _, h⟩ := hwit
  obtain ⟨y, hy, e, he, hlinkB⟩ := h b (by simp)
  obtain ⟨z, hz, f, hf, hlinkC⟩ := h c (by simp)
  have hxy := reach_mono_deleted G w hST hy
  have hxz := reach_mono_deleted G w hST hz
  exact reach_trans G w (reach_of_positive_link G w hb hxy.2.1 he (link_symm G hlinkB))
    (reach_trans G w (reach_symm G w hxy) (reach_trans G w hxz
      (reach_of_positive_link G w hxz.2.1 hc hf hlinkC)))

end ForestCorrelations
