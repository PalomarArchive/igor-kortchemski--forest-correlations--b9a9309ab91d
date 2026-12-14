module

public import ForestCorrelations.Model

/-!
# Connectivity and forests after inserting one labelled edge

The label of the inserted edge matters: the main forest characterization
assumes that this label was not already present in the old edge set.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v

variable {V : Type u} {E : Type v} (G : Network V E)

/-- Connectivity is reflexive. -/
theorem conn_refl (F : Finset E) (x : V) : Conn G F x x :=
  Relation.EqvGen.refl x

/-- Connectivity is symmetric. -/
theorem conn_symm {F : Finset E} {x y : V} (h : Conn G F x y) : Conn G F y x :=
  Relation.EqvGen.symm x y h

/-- Connectivity is transitive. -/
theorem conn_trans {F : Finset E} {x y z : V}
    (hxy : Conn G F x y) (hyz : Conn G F y z) : Conn G F x z :=
  Relation.EqvGen.trans x y z hxy hyz

/-- Connectivity is monotone in the set of edge labels. -/
theorem conn_mono {F F' : Finset E} (hFF' : F ⊆ F') {x y : V}
    (hxy : Conn G F x y) : Conn G F' x y :=
  Relation.EqvGen.mono (fun _ _ ⟨e, he, hlink⟩ => ⟨e, hFF' he, hlink⟩) x y hxy

/-- An edge whose label belongs to the edge set connects its two endpoints. -/
theorem conn_of_mem {F : Finset E} {e : E} (he : e ∈ F) :
    Conn G F (G.src e) (G.dst e) :=
  Relation.EqvGen.rel _ _ ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

/-- Connectivity is an equivalence relation for every fixed edge set. -/
theorem conn_equivalence (F : Finset E) : Equivalence (Conn G F) :=
  ⟨conn_refl G F, fun h => conn_symm G h, fun h₁ h₂ => conn_trans G h₁ h₂⟩

/-- Either the inserted edge is unnecessary, or it is traversed once from its
source to its target, or it is traversed once in the opposite orientation. -/
def InsertionConn (F : Finset E) (e : E) (x y : V) : Prop :=
  Conn G F x y ∨
    (Conn G F x (G.src e) ∧ Conn G F (G.dst e) y) ∨
    (Conn G F x (G.dst e) ∧ Conn G F (G.src e) y)

private theorem insertionConn_refl {F : Finset E} {e : E} {x : V} :
    InsertionConn G F e x x :=
  Or.inl (conn_refl G F x)

private theorem insertionConn_symm {F : Finset E} {e : E} {x y : V}
    (h : InsertionConn G F e x y) : InsertionConn G F e y x := by
  rcases h with hxy | ⟨hxs, hdy⟩ | ⟨hxd, hsy⟩
  · exact Or.inl (conn_symm G hxy)
  · exact Or.inr (Or.inr ⟨conn_symm G hdy, conn_symm G hxs⟩)
  · exact Or.inr (Or.inl ⟨conn_symm G hsy, conn_symm G hxd⟩)

private theorem insertionConn_trans {F : Finset E} {e : E} {x y z : V}
    (hxy : InsertionConn G F e x y) (hyz : InsertionConn G F e y z) :
    InsertionConn G F e x z := by
  rcases hxy with hxy | ⟨hxs, hdy⟩ | ⟨hxd, hsy⟩
  · rcases hyz with hyz | ⟨hys, hdz⟩ | ⟨hyd, hsz⟩
    · exact Or.inl (conn_trans G hxy hyz)
    · exact Or.inr (Or.inl ⟨conn_trans G hxy hys, hdz⟩)
    · exact Or.inr (Or.inr ⟨conn_trans G hxy hyd, hsz⟩)
  · rcases hyz with hyz | ⟨hys, hdz⟩ | ⟨_, hsz⟩
    · exact Or.inr (Or.inl ⟨hxs, conn_trans G hdy hyz⟩)
    · exact Or.inl (conn_trans G
        (conn_trans G hxs (conn_trans G (conn_symm G hys) (conn_symm G hdy))) hdz)
    · exact Or.inl (conn_trans G hxs hsz)
  · rcases hyz with hyz | ⟨_, hdz⟩ | ⟨hyd, hsz⟩
    · exact Or.inr (Or.inr ⟨hxd, conn_trans G hsy hyz⟩)
    · exact Or.inl (conn_trans G hxd hdz)
    · exact Or.inl (conn_trans G hxd
        (conn_trans G (conn_symm G hyd) (conn_trans G (conn_symm G hsy) hsz)))

/-- After inserting one labelled edge, connectivity is precisely old
connectivity or a path using that edge once, in either orientation. -/
theorem conn_insert (F : Finset E) (e : E) (x y : V) :
    Conn G (insert e F) x y ↔ InsertionConn G F e x y := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
        rcases h with ⟨f, hf, hlink⟩
        rcases Finset.mem_insert.1 hf with rfl | hf
        · rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · subst a
            subst b
            exact Or.inr (Or.inl ⟨conn_refl G F _, conn_refl G F _⟩)
          · subst a
            subst b
            exact Or.inr (Or.inr ⟨conn_refl G F _, conn_refl G F _⟩)
        · exact Or.inl (Relation.EqvGen.rel _ _ ⟨f, hf, hlink⟩)
    | refl a => exact insertionConn_refl G
    | symm _ _ _ ih => exact insertionConn_symm G ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact insertionConn_trans G ih₁ ih₂
  · intro h
    rcases h with hxy | ⟨hxs, hdy⟩ | ⟨hxd, hsy⟩
    · exact conn_mono G (Finset.subset_insert e F) hxy
    · exact conn_trans G (conn_mono G (Finset.subset_insert e F) hxs)
        (conn_trans G (conn_of_mem G (Finset.mem_insert_self e F))
          (conn_mono G (Finset.subset_insert e F) hdy))
    · exact conn_trans G (conn_mono G (Finset.subset_insert e F) hxd)
        (conn_trans G (conn_symm G (conn_of_mem G (Finset.mem_insert_self e F)))
          (conn_mono G (Finset.subset_insert e F) hsy))

/-- Inserting an unused label preserves forests exactly when its ends belonged
to different old components. -/
theorem isForest_insert_iff {F : Finset E} {e : E} (he : e ∉ F) :
    IsForest G (insert e F) ↔ IsForest G F ∧ ¬ Conn G F (G.src e) (G.dst e) := by
  constructor
  · intro h_insert
    constructor
    · intro f hf hconn
      apply h_insert f (Finset.mem_insert_of_mem hf)
      apply conn_mono G _ hconn
      intro g hg
      exact Finset.mem_erase.2
        ⟨(Finset.mem_erase.1 hg).1, Finset.mem_insert_of_mem (Finset.mem_erase.1 hg).2⟩
    · simpa only [Finset.erase_insert he] using
        h_insert e (Finset.mem_insert_self e F)
  · rintro ⟨h_forest, h_separate⟩ f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · simpa only [Finset.erase_insert he] using h_separate
    · have hef : e ≠ f := by
        intro h
        subst f
        exact he hf
      rw [Finset.erase_insert_of_ne hef]
      intro hconn
      rcases (conn_insert G (F.erase f) e _ _).1 hconn with
        h_old | ⟨h_src, h_dst⟩ | ⟨h_src, h_dst⟩
      · exact h_forest f hf h_old
      · apply h_separate
        have h_src' := conn_mono G (Finset.erase_subset f F) h_src
        have h_dst' := conn_mono G (Finset.erase_subset f F) h_dst
        exact conn_trans G (conn_symm G h_src')
          (conn_trans G (conn_of_mem G hf) (conn_symm G h_dst'))
      · apply h_separate
        have h_src' := conn_mono G (Finset.erase_subset f F) h_src
        have h_dst' := conn_mono G (Finset.erase_subset f F) h_dst
        exact conn_trans G h_dst'
          (conn_trans G (conn_symm G (conn_of_mem G hf)) h_src')

end ForestCorrelations

end
