module

public import ForestCorrelations.Kernel.Diagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Labelled graph embeddings and unloaded isolated vertices

A labelled embedding preserves incidence and does not identify any vertices
or labels. When only the embedded labels are allowed, vertices outside the
embedded graph are isolated; giving them load zero preserves the diagonal
forest polynomial and its connection numerator on embedded vertices.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v u' v'
variable {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}

/-- An injective map of both vertex names and edge labels preserving endpoints. -/
structure NetworkEmbedding (G : Network V E) (H : Network V' E') where
  vertex : V ↪ V'
  label : E ↪ E'
  source (e : E) : H.src (label e) = vertex (G.src e)
  target (e : E) : H.dst (label e) = vertex (G.dst e)

namespace NetworkEmbedding

variable {G : Network V E} {H : Network V' E'} (ι : NetworkEmbedding G H)
variable (F : Finset E)

theorem conn_map {x y : V} (h : Conn G F x y) : Conn H (F.map ι.label) (ι.vertex x) (ι.vertex y) := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, hl⟩ := h
    apply Relation.EqvGen.rel
    refine ⟨ι.label e, Finset.mem_map_of_mem ι.label he, ?_⟩
    rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl ⟨(ι.source e).trans (congrArg ι.vertex hs), (ι.target e).trans (congrArg ι.vertex hd)⟩
    · exact Or.inr ⟨(ι.source e).trans (congrArg ι.vertex hs), (ι.target e).trans (congrArg ι.vertex hd)⟩
  | refl _ => exact conn_refl H _ _
  | symm _ _ _ ih => exact conn_symm H ih
  | trans _ _ _ _ _ h₁ h₂ => exact conn_trans H h₁ h₂

private theorem conn_map_retract {inv : V' → V} (hinv : Function.LeftInverse inv ι.vertex)
    {x y : V'} (h : Conn H (F.map ι.label) x y) : Conn G F (inv x) (inv y) := by
  induction h with
  | rel x y h =>
    obtain ⟨_, he, hl⟩ := h
    obtain ⟨e, he', rfl⟩ := Finset.mem_map.mp he
    apply Relation.EqvGen.rel
    refine ⟨e, he', ?_⟩
    have hs : inv (H.src (ι.label e)) = G.src e := by rw [ι.source, hinv]
    have hd : inv (H.dst (ι.label e)) = G.dst e := by rw [ι.target, hinv]
    rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨hs.symm.trans (congrArg inv h₁), hd.symm.trans (congrArg inv h₂)⟩
    · exact Or.inr ⟨hs.symm.trans (congrArg inv h₁), hd.symm.trans (congrArg inv h₂)⟩
  | refl _ => exact conn_refl G _ _
  | symm _ _ _ ih => exact conn_symm G ih
  | trans _ _ _ _ _ h₁ h₂ => exact conn_trans G h₁ h₂

/-- The selected embedded labels preserve and reflect connectivity. -/
theorem conn_map_iff (x y : V) : Conn H (F.map ι.label) (ι.vertex x) (ι.vertex y) ↔ Conn G F x y := by
  refine ⟨?_, ι.conn_map F⟩
  intro h
  let _ : Nonempty V := ⟨x⟩
  have hinv := Function.leftInverse_invFun ι.vertex.injective
  have hc := ι.conn_map_retract F hinv h
  rw [hinv x, hinv y] at hc
  exact hc

/-- Every vertex outside the embedded vertex type is isolated. -/
theorem conn_map_eq_or_inRange {x y : V'} (h : Conn H (F.map ι.label) x y) :
    x = y ∨ x ∈ Set.range ι.vertex ∧ y ∈ Set.range ι.vertex := by
  induction h with
  | rel x y h =>
    obtain ⟨_, he, hl⟩ := h
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he
    rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inr ⟨⟨G.src e, (ι.source e).symm.trans hs⟩, ⟨G.dst e, (ι.target e).symm.trans hd⟩⟩
    · exact Or.inr ⟨⟨G.dst e, (ι.target e).symm.trans hd⟩, ⟨G.src e, (ι.source e).symm.trans hs⟩⟩
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  | trans _ _ _ _ _ h₁ h₂ =>
    rcases h₁ with rfl | ⟨hx, hy⟩
    · exact h₂
    rcases h₂ with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

/-- Relabelling the selected edges and adding isolated vertices preserve forests. -/
theorem isForest_map_iff : IsForest H (F.map ι.label) ↔ IsForest G F := by
  classical
  have edge (e : E) : Conn H ((F.map ι.label).erase (ι.label e))
      (H.src (ι.label e)) (H.dst (ι.label e)) ↔ Conn G (F.erase e) (G.src e) (G.dst e) := by
    rw [← Finset.map_erase, ι.source, ι.target, ι.conn_map_iff]
  constructor
  · intro h e he hconn
    exact h (ι.label e) (Finset.mem_map_of_mem ι.label he) ((edge e).mpr hconn)
  · intro h _ he hconn
    obtain ⟨e, he', rfl⟩ := Finset.mem_map.mp he
    exact h e he' ((edge e).mp hconn)

/-- An embedded old component induces an old component in the larger network. -/
def componentMap : Component G F → Component H (F.map ι.label) :=
  Quotient.map ι.vertex (fun _ _ h => ι.conn_map F h)

@[simp] theorem componentMap_componentOf (x : V) :
    ι.componentMap F (componentOf G F x) = componentOf H (F.map ι.label) (ι.vertex x) := rfl

theorem componentMap_injective : Function.Injective (ι.componentMap F) := by
  intro C D h
  obtain ⟨x, rfl⟩ := componentOf_surjective G F C
  obtain ⟨y, rfl⟩ := componentOf_surjective G F D
  exact (componentOf_eq_iff G F).mpr ((ι.conn_map_iff F x y).mp
    ((componentOf_eq_iff H (F.map ι.label)).mp h))

/-- The complement of the embedded vertex type. -/
def Outside := {x : V' // x ∉ Set.range ι.vertex}

instance [Finite V'] : Finite ι.Outside := by unfold Outside; infer_instance
instance [Finite V'] : Fintype ι.Outside := Fintype.ofFinite _

/-- A larger component is either embedded or an isolated outside vertex. -/
noncomputable def componentEquiv : Component G F ⊕ ι.Outside ≃ Component H (F.map ι.label) := by
  let map := Sum.elim (ι.componentMap F) (fun x : ι.Outside => componentOf H (F.map ι.label) x.val)
  apply Equiv.ofBijective map
  constructor
  · rintro (C | x) (D | y) h
    · exact congrArg Sum.inl (ι.componentMap_injective F h)
    · obtain ⟨z, rfl⟩ := componentOf_surjective G F C
      have hc : Conn H (F.map ι.label) (ι.vertex z) y.val := (componentOf_eq_iff H _).mp h
      rcases ι.conn_map_eq_or_inRange F hc with heq | ⟨_, hy⟩
      · exact (y.property ⟨z, heq⟩).elim
      · exact (y.property hy).elim
    · obtain ⟨z, rfl⟩ := componentOf_surjective G F D
      have hc : Conn H (F.map ι.label) x.val (ι.vertex z) := (componentOf_eq_iff H _).mp h
      rcases ι.conn_map_eq_or_inRange F hc with heq | ⟨hx, _⟩
      · exact (x.property ⟨z, heq.symm⟩).elim
      · exact (x.property hx).elim
    · have hc : Conn H (F.map ι.label) x.val y.val := (componentOf_eq_iff H _).mp h
      rcases ι.conn_map_eq_or_inRange F hc with heq | ⟨hx, _⟩
      · exact congrArg Sum.inr (Subtype.ext heq)
      · exact (x.property hx).elim
  · intro C
    obtain ⟨x, rfl⟩ := componentOf_surjective H (F.map ι.label) C
    by_cases h : x ∈ Set.range ι.vertex
    · obtain ⟨y, rfl⟩ := h
      exact ⟨Sum.inl (componentOf G F y), rfl⟩
    · exact ⟨Sum.inr ⟨x, h⟩, rfl⟩

@[simp] theorem componentEquiv_inl (C : Component G F) :
    ι.componentEquiv F (Sum.inl C) = ι.componentMap F C := rfl

@[simp] theorem componentEquiv_inr (x : ι.Outside) :
    ι.componentEquiv F (Sum.inr x) = componentOf H (F.map ι.label) x.val := rfl

/-- Vertices of the larger graph split into embedded and outside vertices. -/
noncomputable def vertexEquiv : V ⊕ ι.Outside ≃ V' := by
  let map := Sum.elim ι.vertex (fun x : ι.Outside => x.val)
  apply Equiv.ofBijective map
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (ι.vertex.injective h)
    · exact (y.property ⟨x, h⟩).elim
    · exact (x.property ⟨y, h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    by_cases h : x ∈ Set.range ι.vertex
    · obtain ⟨y, rfl⟩ := h
      exact ⟨Sum.inl y, rfl⟩
    · exact ⟨Sum.inr ⟨x, h⟩, rfl⟩

@[simp] theorem vertexEquiv_inl (x : V) : ι.vertexEquiv (Sum.inl x) = ι.vertex x := rfl
@[simp] theorem vertexEquiv_inr (x : ι.Outside) : ι.vertexEquiv (Sum.inr x) = x.val := rfl

section Loads

variable [Fintype V] [Fintype V'] {R : Type*} [CommRing R]
variable {m : V → R} {m' : V' → R}

/-- The load of an embedded component is preserved under zero extension. -/
theorem componentLoad_componentMap (load : ∀ x, m' (ι.vertex x) = m x)
    (zeroOutside : ∀ x, x ∉ Set.range ι.vertex → m' x = 0) (C : Component G F) :
    componentLoad H (F.map ι.label) m' (ι.componentMap F C) = componentLoad G F m C := by
  classical
  let f : V' → R := fun x =>
    if componentOf H (F.map ι.label) x = ι.componentMap F C then m' x else 0
  change (∑ x, f x) = _
  calc
    _ = ∑ x, f (ι.vertexEquiv x) := (ι.vertexEquiv.sum_comp f).symm
    _ = (∑ x : V, f (ι.vertex x)) + ∑ x : ι.Outside, f x.val := by
      simp only [Fintype.sum_sum_type, vertexEquiv_inl, vertexEquiv_inr]
    _ = _ := by
      have hz : (∑ x : ι.Outside, f x.val) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [f, zeroOutside _ x.property]
      rw [hz, add_zero, componentLoad]
      apply Finset.sum_congr rfl
      intro x _
      have heq : componentOf H (F.map ι.label) (ι.vertex x) = ι.componentMap F C ↔
          componentOf G F x = C := by
        rw [← ι.componentMap_componentOf F x, (ι.componentMap_injective F).eq_iff]
      simp only [f, heq, load]

omit [Fintype V] in
/-- An isolated outside vertex carries zero total load. -/
theorem componentLoad_outside (zeroOutside : ∀ x, x ∉ Set.range ι.vertex → m' x = 0) (a : ι.Outside) :
    componentLoad H (F.map ι.label) m' (componentOf H (F.map ι.label) a.val) = 0 := by
  classical
  unfold componentLoad
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i hcomp
    have hc := (componentOf_eq_iff H (F.map ι.label)).mp hcomp
    rcases ι.conn_map_eq_or_inRange F hc with heq | ⟨_, ha⟩
    · exact zeroOutside x (heq.symm ▸ a.property)
    · exact (a.property ha).elim
  · rfl

private theorem componentProd_map (load : ∀ x, m' (ι.vertex x) = m x)
    (zeroOutside : ∀ x, x ∉ Set.range ι.vertex → m' x = 0) :
    (∏ C, (1 + componentLoad H (F.map ι.label) m' C)) = ∏ C, (1 + componentLoad G F m C) := by
  classical
  let f := fun C => 1 + componentLoad H (F.map ι.label) m' C
  change (∏ C, f C) = _
  calc
    _ = ∏ z, f (ι.componentEquiv F z) := ((ι.componentEquiv F).prod_comp f).symm
    _ = _ := by
      simp only [Fintype.prod_sum_type, componentEquiv_inl, componentEquiv_inr, f,
        ι.componentLoad_componentMap F load zeroOutside, ι.componentLoad_outside F zeroOutside,
        add_zero, Finset.prod_const_one, mul_one]

variable [DecidableEq V] [DecidableEq V']

private theorem componentProductWithout_map (load : ∀ x, m' (ι.vertex x) = m x)
    (zeroOutside : ∀ x, x ∉ Set.range ι.vertex → m' x = 0) (x : V) :
    componentProductWithout H (F.map ι.label) m' (ι.vertex x) = componentProductWithout G F m x := by
  classical
  let f := fun C => if C ≠ ι.componentMap F (componentOf G F x) then
    1 + componentLoad H (F.map ι.label) m' C else 1
  simp only [componentProductWithout, ← Finset.filter_ne', Finset.prod_filter]
  rw [← ι.componentMap_componentOf F x]
  change (∏ C, f C) = _
  calc
    _ = ∏ z, f (ι.componentEquiv F z) := ((ι.componentEquiv F).prod_comp f).symm
    _ = _ := by
      have eqIn (C : Component G F) :
          f (ι.componentEquiv F (Sum.inl C)) =
            if C ≠ componentOf G F x then 1 + componentLoad G F m C else 1 := by
        simp only [f, componentEquiv_inl, ι.componentLoad_componentMap F load zeroOutside]
        by_cases h : C = componentOf G F x
        · simp [h]
        · have hm : ι.componentMap F C ≠ ι.componentMap F (componentOf G F x) := fun hc =>
            h (ι.componentMap_injective F hc)
          simp only [ite_eq_left hm, ite_eq_left h]
      have eqOut (y : ι.Outside) : f (ι.componentEquiv F (Sum.inr y)) = 1 := by
        simp [f, ι.componentLoad_outside F zeroOutside]
      simp only [Fintype.prod_sum_type, eqIn, eqOut, Finset.prod_const_one, mul_one]

omit [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V'] in
private theorem powerset_map_image (L : Finset E) :
    (L.map ι.label).powerset = L.powerset.image (fun F => F.map ι.label) := by
  classical
  ext A
  constructor
  · intro hA
    have h := Finset.mem_powerset.mp hA
    let F := L.filter (fun e => ι.label e ∈ A)
    refine Finset.mem_image.mpr ⟨F, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp hg).2
    · intro he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp (h he)
      exact Finset.mem_map_of_mem ι.label (Finset.mem_filter.mpr ⟨hg, he⟩)
  · intro h
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hF))

/-- The diagonal partition function is preserved under zero extension. -/
theorem rho_map (L : Finset E) {w : E → R} {w' : E' → R} (weight : ∀ e, w' (ι.label e) = w e)
    (load : ∀ x, m' (ι.vertex x) = m x) (zeroOutside : ∀ x, x ∉ Set.range ι.vertex → m' x = 0) :
    rho H (L.map ι.label) w' m' = rho G L w m := by
  classical
  have hinj : Set.InjOn (fun F : Finset E => F.map ι.label) (L.powerset : Set (Finset E)) :=
    (Finset.map_injective ι.label).injOn
  simp only [rho, forestPolynomial_diagonal, Finset.sum_filter]
  rw [ι.powerset_map_image, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro F _
  simp only [ι.isForest_map_iff F, ι.componentProd_map F load zeroOutside, Finset.prod_map, weight]

/-- The unnormalized connection kernel on old vertices is likewise preserved. -/
theorem S_map (L : Finset E) {w : E → R} {w' : E' → R} (weight : ∀ e, w' (ι.label e) = w e)
    (load : ∀ x, m' (ι.vertex x) = m x) (zeroOutside : ∀ x, x ∉ Set.range ι.vertex → m' x = 0)
    (x y : V) : S H (L.map ι.label) w' m' (ι.vertex x) (ι.vertex y) = S G L w m x y := by
  classical
  have hinj : Set.InjOn (fun F : Finset E => F.map ι.label) (L.powerset : Set (Finset E)) :=
    (Finset.map_injective ι.label).injOn
  simp only [S, Finset.sum_filter]
  rw [ι.powerset_map_image, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro F _
  simp only [ι.isForest_map_iff F, ι.conn_map_iff F, ι.componentProductWithout_map F load zeroOutside,
    Finset.prod_map, weight]

end Loads

end NetworkEmbedding

end ForestCorrelations

end
