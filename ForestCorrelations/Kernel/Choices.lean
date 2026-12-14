module

public import ForestCorrelations.Forest.MassInsertion
public import ForestCorrelations.Matrix.Forest
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Option

/-!
# Spoke choices from one added vertex

After separating the labels that avoid the new vertex from the labels incident
with it, acyclicity is equivalent to taking at most one spoke in each component
of the old forest. The labels of distinct spokes stay distinct, even if they
have equal endpoints in the old network.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v

variable {V : Type u} {E : Type v} (G : Network V E)

/-- The vertex itself and the old components met by selected spokes. -/
def SpokeAttached (F S : Finset E) (root x : V) : Prop :=
  x = root ∨ ∃ e ∈ S, Conn G F (G.dst e) x

theorem conn_root_iff_of_avoids {F : Finset E} {root x y : V}
    (hF : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root)
    (h : Conn G F x y) : (x = root ↔ y = root) := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, hlink⟩ := h
    obtain ⟨hs, hd⟩ := hF e he
    rcases hlink with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨fun hx => (hs (h₁.trans hx)).elim, fun hy => (hd (h₂.trans hy)).elim⟩
    · exact ⟨fun hx => (hd (h₂.trans hx)).elim, fun hy => (hs (h₁.trans hy)).elim⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem SpokeAttached.of_conn {F S : Finset E} {root x y : V}
    (hF : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root)
    (hxy : Conn G F x y) (hx : SpokeAttached G F S root x) : SpokeAttached G F S root y := by
  rcases hx with hx | ⟨e, he, hconn⟩
  · exact Or.inl ((conn_root_iff_of_avoids G hF hxy).mp hx)
  · exact Or.inr ⟨e, he, conn_trans G hconn hxy⟩

private theorem SpokeAttached.conn {F S : Finset E} {root x : V}
    (hS : ∀ e ∈ S, G.src e = root) (hx : SpokeAttached G F S root x) :
    Conn G (F ∪ S) root x := by
  rcases hx with rfl | ⟨e, he, hconn⟩
  · exact conn_refl G _ _
  · have hs : Conn G (F ∪ S) root (G.dst e) := by
      rw [← hS e he]
      exact conn_of_mem G (Finset.mem_union_right F he)
    exact conn_trans G hs (conn_mono G Finset.subset_union_left hconn)

/-- Two vertices remain connected in the old network, or both connect to the
new vertex through chosen spokes. The old labels do not touch the new vertex,
and the spokes are oriented away from it. -/
theorem conn_union_spokes_iff {F S : Finset E} {root x y : V}
    (hF : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root) (hS : ∀ e ∈ S, G.src e = root) :
    Conn G (F ∪ S) x y ↔
      Conn G F x y ∨ (SpokeAttached G F S root x ∧ SpokeAttached G F S root y) := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨e, he, hlink⟩ := h
      rcases Finset.mem_union.mp he with he | he
      · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e, he, hlink⟩)
      · rcases hlink with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
        · exact Or.inr ⟨Or.inl (hsrc.symm.trans (hS e he)),
            Or.inr ⟨e, he, hdst ▸ conn_refl G F (G.dst e)⟩⟩
        · exact Or.inr ⟨Or.inr ⟨e, he, hdst ▸ conn_refl G F (G.dst e)⟩,
            Or.inl (hsrc.symm.trans (hS e he))⟩
    | refl a => exact Or.inl (conn_refl G F a)
    | symm a b _ ih => exact ih.elim (fun h => Or.inl (conn_symm G h)) (fun h => Or.inr h.symm)
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with hab | ⟨ha, hb⟩
      · rcases ih₂ with hbc | ⟨hb, hc⟩
        · exact Or.inl (conn_trans G hab hbc)
        · exact Or.inr ⟨SpokeAttached.of_conn G hF (conn_symm G hab) hb, hc⟩
      · rcases ih₂ with hbc | ⟨_, hc⟩
        · exact Or.inr ⟨ha, SpokeAttached.of_conn G hF hbc hb⟩
        · exact Or.inr ⟨ha, hc⟩
  · rintro (hxy | ⟨hx, hy⟩)
    · exact conn_mono G Finset.subset_union_left hxy
    · exact conn_trans G (conn_symm G (SpokeAttached.conn G hS hx))
        (SpokeAttached.conn G hS hy)

/-- The chosen spokes preserve acyclicity exactly when no two distinct labels
lead into the same old component. -/
theorem isForest_union_spokes_iff {F S : Finset E} {root : V}
    (hF : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root)
    (hS : ∀ e ∈ S, G.src e = root) :
    IsForest G (F ∪ S) ↔ IsForest G F ∧
      Set.InjOn (fun e => componentOf G F (G.dst e)) (S : Set E) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro e he hconn
      apply h e (Finset.mem_union_left S he)
      exact conn_mono G (Finset.erase_subset_erase _ Finset.subset_union_left) hconn
    · intro e he f hf hcomp
      by_contra hne
      apply h e (Finset.mem_union_right F he)
      have hf' : f ∈ (F ∪ S).erase e := Finset.mem_erase.mpr ⟨Ne.symm hne,
        Finset.mem_union_right F hf⟩
      have hsub : F ⊆ (F ∪ S).erase e := by
        intro g hg
        have hge : g ≠ e := fun hge => (hF g hg).1 ((congrArg G.src hge).trans (hS e he))
        exact Finset.mem_erase.mpr ⟨hge, Finset.mem_union_left S hg⟩
      have hfg := conn_of_mem G hf'
      rw [hS f hf] at hfg
      rw [hS e he]
      exact conn_trans G hfg (conn_mono G hsub (conn_symm G ((componentOf_eq_iff G F).mp hcomp)))
  · rintro ⟨hforest, hinj⟩
    induction S using Finset.induction_on with
    | empty => simpa using hforest
    | @insert e S he ih =>
      have heroot : G.src e = root := hS e (Finset.mem_insert_self _ _)
      have heF : e ∉ F := fun hef => (hF e hef).1 heroot
      have heFS : e ∉ F ∪ S := by simp [he, heF]
      have hUnion : F ∪ insert e S = insert e (F ∪ S) := by
        ext f
        simp only [Finset.mem_union, Finset.mem_insert]
        exact or_left_comm
      rw [hUnion, isForest_insert_iff G heFS]
      refine ⟨ih (fun f hf => hS f (Finset.mem_insert_of_mem hf))
        (fun _ hf _ hg hc => hinj (Finset.mem_insert_of_mem hf) (Finset.mem_insert_of_mem hg) hc), ?_⟩
      intro hconn
      rw [heroot] at hconn
      rcases (conn_union_spokes_iff G hF (fun f hf => hS f (Finset.mem_insert_of_mem hf))).mp
          hconn with hconn | ⟨_, hattach⟩
      · exact G.loopless e (heroot.trans ((conn_root_iff_of_avoids G hF hconn).mp rfl).symm)
      · rcases hattach with hdr | ⟨f, hf, hconn⟩
        · exact G.loopless e (heroot.trans hdr.symm)
        · exact he ((hinj (Finset.mem_insert_of_mem hf) (Finset.mem_insert_self _ _)
            ((componentOf_eq_iff G F).mpr hconn)) ▸ hf)

section WeightedChoices

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The sum of the weights of partial choices of one label per fiber factors
into independent sums of the weights of the labels in each fiber. -/
theorem sum_prod_injOn_eq_prod_fibers (L : Finset E) (p : E → ι) (w : E → R) :
    ∑ S ∈ L.powerset.filter (fun (S : Finset E) => Set.InjOn p (S : Set E)), ∏ e ∈ S, w e =
      ∏ i, (1 + ∑ e ∈ L.filter (fun e => p e = i), w e) := by
  classical
  let entries (i : ι) := Finset.insertNone (L.filter (fun e => p e = i))
  let choices := Fintype.piFinset entries
  let value := fun a : Option E => a.elim 1 w
  let selected (f : ι → Option E) := Finset.univ.biUnion (fun i => (f i).toFinset)
  have choice_iff {f : ι → Option E} (hf : f ∈ choices) {i : ι} {e : E}
      (he : f i = some e) : e ∈ L ∧ p e = i := by
    have hi := Fintype.mem_piFinset.mp hf i
    rw [he] at hi
    simpa [entries] using hi
  have selected_iff {f : ι → Option E} (hf : f ∈ choices) {e : E} :
      e ∈ selected f ↔ f (p e) = some e := by
    constructor
    · intro he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, he⟩
      have hs : f i = some e := Option.mem_toFinset.mp he
      rwa [(choice_iff hf hs).2]
    · intro he
      exact Finset.mem_biUnion.mpr ⟨p e, Finset.mem_univ _, Option.mem_toFinset.mpr he⟩
  have htarget : ∀ f ∈ choices, selected f ∈ L.powerset.filter
      (fun (S : Finset E) => Set.InjOn p (S : Set E)) := by
    intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro e he
      exact (choice_iff hf (selected_iff hf |>.mp he)).1
    · intro e he e' he' hcomp
      have heq := (selected_iff hf).mp he
      rw [hcomp] at heq
      exact Option.some_injective _ (heq.symm.trans ((selected_iff hf).mp he'))
  have hinj : ∀ f ∈ choices, ∀ g ∈ choices, selected f = selected g → f = g := by
    intro f hf g hg h
    funext i
    have transfer {f g : ι → Option E} (hf : f ∈ choices) (hg : g ∈ choices)
        (heq : selected f = selected g) {e : E} (hi : f i = some e) : g i = some e := by
      have hp := (choice_iff hf hi).2
      have hs : e ∈ selected g := heq ▸ (selected_iff hf).mpr (hp.symm ▸ hi)
      exact hp ▸ (selected_iff hg).mp hs
    cases hfi : f i with
    | some e => exact (transfer hf hg h hfi).symm
    | none =>
      cases hgi : g i with
      | none => rfl
      | some e => exact (hfi.symm.trans (transfer hg hf h.symm hgi))
  have hsurj : ∀ S ∈ L.powerset.filter (fun (S : Finset E) => Set.InjOn p (S : Set E)),
      ∃ f ∈ choices, selected f = S := by
    intro S hS
    obtain ⟨hsub, hInj⟩ := Finset.mem_filter.mp hS
    let f (i : ι) : Option E :=
      if h : ∃ e ∈ S, p e = i then some h.choose else none
    have hf : f ∈ choices := by
      apply Fintype.mem_piFinset.mpr
      intro i
      dsimp only [f]
      split
      · rename_i h
        have hs := h.choose_spec
        apply Finset.some_mem_insertNone.mpr
        exact Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp hsub) hs.1, hs.2⟩
      · exact Finset.mem_insertNone.mpr (by simp)
    refine ⟨f, hf, Finset.ext fun e => ?_⟩
    rw [selected_iff hf]
    constructor
    · intro he
      dsimp only [f] at he
      split at he
      · rename_i h
        exact (Option.some_injective _ he) ▸ h.choose_spec.1
      · simp at he
    · intro he
      have hex : ∃ e' ∈ S, p e' = p e := ⟨e, he, rfl⟩
      have hchoose : hex.choose = e := hInj hex.choose_spec.1 he hex.choose_spec.2
      simp only [f, dite_eq_left hex, hchoose]
  have hprod {f : ι → Option E} (hf : f ∈ choices) :
      (∏ i, value (f i)) = ∏ e ∈ selected f, w e := by
    have disjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι))
        (fun i => (f i).toFinset) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun e hi hj => ?_
      have hpi := (choice_iff hf (Option.mem_toFinset.mp hi)).2
      have hpj := (choice_iff hf (Option.mem_toFinset.mp hj)).2
      exact hij (hpi.symm.trans hpj)
    rw [show (∏ e ∈ selected f, w e) = ∏ i, ∏ e ∈ (f i).toFinset, w e from
      Finset.prod_biUnion disjoint]
    apply Finset.prod_congr rfl
    intro i _
    cases f i <;> simp [value]
  calc
    _ = ∑ f ∈ choices, ∏ i, value (f i) := by
      symm
      apply Finset.sum_bij (fun f _ => selected f) htarget
      · exact hinj
      · intro S hS
        obtain ⟨f, hf, heq⟩ := hsurj S hS
        exact ⟨f, hf, heq⟩
      · intro f hf
        exact hprod hf
    _ = ∏ i, ∑ z ∈ entries i, value z := by
      exact (Finset.prod_univ_sum entries (fun _ z => value z)).symm
    _ = _ := by
      simp [entries, value]

end WeightedChoices

/-- The extension weights for one fixed old forest are a product over its
components of one plus the total weight of the available spokes there. -/
theorem sum_forest_spoke_extensions [Finite V] {R : Type*} [CommSemiring R]
    {F L : Finset E} {root : V} (hforest : IsForest G F)
    (hF : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root) (hL : ∀ e ∈ L, G.src e = root)
    (w : E → R) :
    ∑ S ∈ L.powerset.filter (fun (S : Finset E) => IsForest G (F ∪ S)), ∏ e ∈ S, w e =
      ∏ C : Component G F, (1 + ∑ e ∈ L.filter (fun e => componentOf G F (G.dst e) = C), w e) := by
  classical
  have hfilter : L.powerset.filter (fun (S : Finset E) => IsForest G (F ∪ S)) =
      L.powerset.filter (fun (S : Finset E) =>
        Set.InjOn (fun e => componentOf G F (G.dst e)) (S : Set E)) := by
    ext S
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hS
    rw [isForest_union_spokes_iff G hF (fun e he => hL e ((Finset.mem_powerset.mp hS) he))]
    exact and_iff_right hforest
  rw [hfilter, sum_prod_injOn_eq_prod_fibers]

theorem sum_powerset_union_split {R : Type*} [AddCommMonoid R]
    {L T : Finset E} (hdisj : Disjoint L T) (f : Finset E → R) :
    ∑ J ∈ (L ∪ T).powerset, f J = ∑ F ∈ L.powerset, ∑ S ∈ T.powerset, f (F ∪ S) := by
  classical
  rw [← Finset.sum_product L.powerset T.powerset (fun p => f (p.1 ∪ p.2))]
  symm
  apply Finset.sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    obtain ⟨hF, hS⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp hF) (Finset.mem_powerset.mp hS))
  · intro p hp q hq h
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    have firstPart {F S : Finset E} (hF : F ∈ L.powerset) (hS : S ∈ T.powerset) :
        (F ∪ S) ∩ L = F := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, hl⟩
        · exact he
        · exact (Finset.disjoint_left.mp hdisj hl ((Finset.mem_powerset.mp hS) he)).elim
      · intro he
        exact ⟨Or.inl he, (Finset.mem_powerset.mp hF) he⟩
    have secondPart {F S : Finset E} (hF : F ∈ L.powerset) (hS : S ∈ T.powerset) :
        (F ∪ S) ∩ T = S := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, ht⟩
        · exact (Finset.disjoint_left.mp hdisj ((Finset.mem_powerset.mp hF) he) ht).elim
        · exact he
      · intro he
        exact ⟨Or.inr he, (Finset.mem_powerset.mp hS) he⟩
    exact Prod.ext
      (by simpa only [firstPart hp₁ hp₂, firstPart hq₁ hq₂] using congrArg (· ∩ L) h)
      (by simpa only [secondPart hp₁ hp₂, secondPart hq₁ hq₂] using congrArg (· ∩ T) h)
  · intro J hJ
    have hsub := Finset.mem_powerset.mp hJ
    refine ⟨(J ∩ L, J ∩ T), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun h => h.elim And.left And.left, fun he => (Finset.mem_union.mp (hsub he)).elim
      (fun hl => Or.inl ⟨he, hl⟩) (fun ht => Or.inr ⟨he, ht⟩)⟩
  · intro p _
    rfl

/-- The forest partition function after adjoining one vertex is evaluated
by multiplying the factor for each old component and summing over old forests. -/
theorem massOn_union_spokes [Finite V] {L T : Finset E} {root : V}
    (hL : ∀ e ∈ L, G.src e ≠ root ∧ G.dst e ≠ root) (hT : ∀ e ∈ T, G.src e = root)
    (w : E → ℝ) :
    massOn G w (L ∪ T) (fun _ => True) =
      ∑ F ∈ L.powerset.filter (IsForest G), (∏ e ∈ F, w e) *
        ∏ C : Component G F,
          (1 + ∑ e ∈ T.filter (fun e => componentOf G F (G.dst e) = C), w e) := by
  classical
  have hdisj : Disjoint L T := Finset.disjoint_left.mpr fun _ hl ht =>
    (hL _ hl).1 (hT _ ht)
  simp only [massOn, and_true, Finset.sum_filter]
  rw [sum_powerset_union_split hdisj]
  apply Finset.sum_congr rfl
  intro F hF
  have hFL := Finset.mem_powerset.mp hF
  have avoids : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root := fun e he => hL e (hFL he)
  by_cases hforest : IsForest G F
  · have extensions := sum_forest_spoke_extensions G hforest avoids hT w
    simp only [Finset.sum_filter] at extensions
    rw [ite_eq_left hforest, ← extensions, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hST := Finset.mem_powerset.mp hS
    have hdisj' : Disjoint F S := Finset.disjoint_left.mpr fun _ hf hs =>
      Finset.disjoint_left.mp hdisj (hFL hf) (hST hs)
    by_cases h : IsForest G (F ∪ S)
    · simp [h, Finset.prod_union hdisj']
    · simp [h]
  · rw [ite_eq_right hforest]
    apply Finset.sum_eq_zero
    intro S hS
    have hST := Finset.mem_powerset.mp hS
    have hnot : ¬ IsForest G (F ∪ S) := fun h => hforest
      ((isForest_union_spokes_iff G avoids (fun e he => hT e (hST he))).mp h).1
    exact ite_eq_right hnot

end ForestCorrelations

end
