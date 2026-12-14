module

public import ForestCorrelations.Terminal.Glue

/-!
# Forest compatibility across the terminal interface

A path which leaves one piece and returns to it can be compressed by tracking
only the two endpoints of the excursion. A discrete piece gives only trivial
excursions. A piece with one pair gives the effect of at most one added link.
-/

public section

noncomputable section
open scoped Classical

namespace ForestCorrelations
namespace Glue

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The vertex is incident to one of the selected labels. -/
def Occupied (F : Finset E) (x : V) : Prop := ∃ e ∈ F, Endpoint G e x

private theorem endpoint_of_src {e : E} {x : V} (h : G.src e = x) : Endpoint G e x := by
  unfold Endpoint
  exact Or.inl h

private theorem endpoint_of_dst {e : E} {x : V} (h : G.dst e = x) : Endpoint G e x := by
  unfold Endpoint
  exact Or.inr h

/-- A nontrivial connection has an incident label at each endpoint. -/
theorem eq_or_occupied_of_conn {F : Finset E} {x y : V} (h : Conn G F x y) :
    x = y ∨ Occupied G F x ∧ Occupied G F y := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, h⟩ := h
    rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inr ⟨⟨e, he, endpoint_of_src G hs⟩, ⟨e, he, endpoint_of_dst G hd⟩⟩
    · exact Or.inr ⟨⟨e, he, endpoint_of_dst G hd⟩, ⟨e, he, endpoint_of_src G hs⟩⟩
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  | trans _ _ _ _ _ h₁ h₂ =>
    rcases h₁ with rfl | ⟨hx, hy⟩
    · exact h₂
    rcases h₂ with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

private theorem occupied_mono {F U : Finset E} (hFU : F ⊆ U) {x : V}
    (hx : Occupied G F x) : Occupied G U x := by
  obtain ⟨e, he, hp⟩ := hx
  exact ⟨e, hFU he, hp⟩

private theorem occupied_shared_mem {T : Finset V} {F₁ F₂ : Finset E} (hshared : SharedEndpointsIn G T F₁ F₂)
    {x : V} (h₁ : Occupied G F₁ x) (h₂ : Occupied G F₂ x) : x ∈ T := by
  obtain ⟨e, he, he'⟩ := h₁
  obtain ⟨f, hf, hf'⟩ := h₂
  unfold SharedEndpointsIn at hshared
  exact hshared e he f hf x he' hf'

/-- Compress all interior excursions through the second piece into an
arbitrary equivalence relation on the first piece's carrier. -/
theorem conn_union_compress {F₁ F₂ carrier : Finset E} {R : V → V → Prop} (hR : Equivalence R)
    (hsub : F₁ ⊆ carrier) (h₁ : ∀ {x y}, Conn G F₁ x y → R x y)
    (h₂ : ∀ {x y}, Occupied G carrier x → Occupied G carrier y → Conn G F₂ x y → R x y)
    {x y : V} (h : Conn G (F₁ ∪ F₂) x y) : Conn G F₂ x y ∨
      ∃ u v, Occupied G carrier u ∧ Occupied G carrier v ∧
        Conn G F₂ x u ∧ R u v ∧ Conn G F₂ v y := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, hl⟩ := h
    have hor : Conn G F₁ x y ∨ Conn G F₂ x y := (Finset.mem_union.mp he).elim
      (fun he' => Or.inl (Relation.EqvGen.rel _ _ ⟨e, he', hl⟩))
      (fun he' => Or.inr (Relation.EqvGen.rel _ _ ⟨e, he', hl⟩))
    rcases hor with h | h
    · rcases eq_or_occupied_of_conn G h with rfl | ⟨hx, hy⟩
      · exact Or.inl (conn_refl G _ _)
      · exact Or.inr ⟨x, y, occupied_mono G hsub hx, occupied_mono G hsub hy,
          conn_refl G _ _, h₁ h, conn_refl G _ _⟩
    · exact Or.inl h
  | refl _ => exact Or.inl (conn_refl G _ _)
  | symm _ _ _ ih =>
    rcases ih with h | ⟨u, v, hu, hv, hx, hr, hy⟩
    · exact Or.inl (conn_symm G h)
    · exact Or.inr ⟨v, u, hv, hu, conn_symm G hy, hR.symm hr, conn_symm G hx⟩
  | trans _ _ _ _ _ hxy hyz =>
    rcases hxy with hxy | ⟨u, v, hu, hv, hxu, huv, hvy⟩ <;>
      rcases hyz with hyz | ⟨u', v', hu', hv', hyu', hu'v', hv'z⟩
    · exact Or.inl (conn_trans G hxy hyz)
    · exact Or.inr ⟨u', v', hu', hv', conn_trans G hxy hyu', hu'v', hv'z⟩
    · exact Or.inr ⟨u, v, hu, hv, hxu, huv, conn_trans G hvy hyz⟩
    · exact Or.inr ⟨u, v', hu, hv', hxu, hR.trans huv
        (hR.trans (h₂ hv hu' (conn_trans G hvy hyu')) hu'v'), hv'z⟩

private theorem rel_of_conn_union_of_occupied {F₁ F₂ carrier : Finset E} {R : V → V → Prop}
    (hR : Equivalence R) (hsub : F₁ ⊆ carrier) (h₁ : ∀ {x y}, Conn G F₁ x y → R x y)
    (h₂ : ∀ {x y}, Occupied G carrier x → Occupied G carrier y → Conn G F₂ x y → R x y)
    {x y : V} (hx : Occupied G carrier x) (hy : Occupied G carrier y) (h : Conn G (F₁ ∪ F₂) x y) : R x y := by
  rcases conn_union_compress G hR hsub h₁ h₂ h with h | ⟨u, v, hu, hv, hxu, huv, hvy⟩
  · exact h₂ hx hy h
  · exact hR.trans (h₂ hx hu hxu) (hR.trans huv (h₂ hv hy hvy))

private theorem eq_of_disconnectedTrace_of_occupied {T : Finset V} {F₁ F₂ : Finset E}
    (hshared : SharedEndpointsIn G T F₁ F₂) (htrace : DisconnectedTrace G T F₂)
    {x y : V} (hx : Occupied G F₁ x) (hy : Occupied G F₁ y) (hc : Conn G F₂ x y) : x = y := by
  have htrace' := (disconnectedTrace_iff G T F₂).mp htrace
  simp only [Finset.notMem_empty, and_false, or_false] at htrace'
  rcases eq_or_occupied_of_conn G hc with heq | ⟨hx₂, hy₂⟩
  · exact heq
  · exact (htrace' x (occupied_shared_mem G hshared hx hx₂)
      y (occupied_shared_mem G hshared hy hy₂)).mp hc

private theorem erase_union_of_left {F₁ F₂ : Finset E} {e : E} (h : e ∉ F₂) :
    (F₁ ∪ F₂).erase e = F₁.erase e ∪ F₂ := by
  rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem h]

private theorem erase_union_of_right {F₁ F₂ : Finset E} {e : E} (h : e ∉ F₁) :
    (F₁ ∪ F₂).erase e = F₁ ∪ F₂.erase e := by
  rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem h]

/-- Gluing forests preserves acyclicity when one piece keeps all terminals
separate. -/
theorem isForest_union_of_disconnectedTrace_right {T : Finset V} {F₁ F₂ : Finset E}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (hF₁ : IsForest G F₁) (hF₂ : IsForest G F₂) (htrace : DisconnectedTrace G T F₂) :
    IsForest G (F₁ ∪ F₂) := by
  classical
  intro e he hbad
  rcases Finset.mem_union.mp he with he₁ | he₂
  · rw [erase_union_of_left (Finset.disjoint_left.mp hdisj he₁)] at hbad
    apply hF₁ e he₁
    apply rel_of_conn_union_of_occupied G (conn_equivalence G (F₁.erase e)) (Finset.erase_subset _ _)
      (fun h => h) (fun hx hy h => ?_) ⟨e, he₁, endpoint_of_src G rfl⟩ ⟨e, he₁, endpoint_of_dst G rfl⟩ hbad
    rw [eq_of_disconnectedTrace_of_occupied G hshared htrace hx hy h]
    exact conn_refl G _ _
  · have he₁ : e ∉ F₁ := Finset.disjoint_left.mp hdisj.symm he₂
    rw [erase_union_of_right he₁] at hbad
    have compression := conn_union_compress G (conn_equivalence G F₁) (show F₁ ⊆ F₁ from le_rfl)
      (fun h => h) (F₂ := F₂.erase e) (fun hx hy h => ?_) hbad
    · rcases compression with hc | ⟨u, v, hu, hv, hsu, _, hvd⟩
      · exact hF₂ e he₂ hc
      · have huv : Conn G F₂ u v := conn_trans G
          (conn_mono G (Finset.erase_subset _ _) (conn_symm G hsu))
          (conn_trans G (conn_of_mem G he₂) (conn_mono G (Finset.erase_subset _ _) (conn_symm G hvd)))
        have heq := eq_of_disconnectedTrace_of_occupied G hshared htrace hu hv huv
        exact hF₂ e he₂ (conn_trans G hsu (heq.symm ▸ hvd))
    · rw [eq_of_disconnectedTrace_of_occupied G hshared htrace hx hy
        (conn_mono G (Finset.erase_subset _ _) h)]
      exact conn_refl G _ _

private theorem sharedEndpointsIn_swap {T : Finset V} {F₁ F₂ : Finset E}
    (hshared : SharedEndpointsIn G T F₁ F₂) : SharedEndpointsIn G T F₂ F₁ := by
  unfold SharedEndpointsIn at hshared ⊢
  exact fun f hf e he x h₁ h₂ => hshared e he f hf x h₂ h₁

/-- Gluing forests preserves acyclicity when the first piece keeps all
terminals separate. -/
theorem isForest_union_of_disconnectedTrace_left {T : Finset V} {F₁ F₂ : Finset E}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (hF₁ : IsForest G F₁) (hF₂ : IsForest G F₂) (htrace : DisconnectedTrace G T F₁) :
    IsForest G (F₁ ∪ F₂) := by
  rw [Finset.union_comm]
  exact isForest_union_of_disconnectedTrace_right G (sharedEndpointsIn_swap G hshared)
    hdisj.symm hF₂ hF₁ htrace

/-- Connectivity after adjoining a single hypothetical link to an equivalence
relation. The relation merges precisely the two classes touched by the link. -/
def WithLink (R : V → V → Prop) (a b x y : V) : Prop :=
  R x y ∨ (R x a ∧ R b y) ∨ (R x b ∧ R a y)

private theorem withLink_equivalence {R : V → V → Prop} (hR : Equivalence R) (a b : V) :
    Equivalence (WithLink R a b) := by
  constructor
  · exact fun x => Or.inl (hR.refl x)
  · rintro x y (h | ⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact Or.inl (hR.symm h)
    · exact Or.inr (Or.inr ⟨hR.symm hb, hR.symm ha⟩)
    · exact Or.inr (Or.inl ⟨hR.symm ha, hR.symm hb⟩)
  · rintro x y z (hxy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩) (hyz | ⟨hya, hbz⟩ | ⟨hyb, haz⟩)
    · exact Or.inl (hR.trans hxy hyz)
    · exact Or.inr (Or.inl ⟨hR.trans hxy hya, hbz⟩)
    · exact Or.inr (Or.inr ⟨hR.trans hxy hyb, haz⟩)
    · exact Or.inr (Or.inl ⟨hxa, hR.trans hby hyz⟩)
    · exact Or.inl (hR.trans hxa (hR.trans (hR.symm hya) (hR.trans (hR.symm hby) hbz)))
    · exact Or.inl (hR.trans hxa haz)
    · exact Or.inr (Or.inr ⟨hxb, hR.trans hay hyz⟩)
    · exact Or.inl (hR.trans hxb hbz)
    · exact Or.inl (hR.trans hxb (hR.trans (hR.symm hyb) (hR.trans (hR.symm hay) haz)))

private theorem pairTrace_eq_or_swap {T : Finset V} {F : Finset E} {a b x y : V}
    (h : SinglePairTrace G T a b F) (hx : x ∈ T) (hy : y ∈ T) (hc : Conn G F x y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have ht := (singlePairTrace_iff G T a b F).mp h
  simp only [Finset.notMem_empty, and_false, or_false] at ht
  rcases (ht x hx y hy).mp hc with heq | ⟨ha, hb⟩
  · exact Or.inl heq
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl

private theorem no_first_bypass_of_singlePairTrace {T : Finset V} {F₁ F₂ : Finset E} {a b : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (hforest : IsForest G F₁) (htrace : SinglePairTrace G T a b F₂)
    (hsep : ¬ Conn G F₁ a b) {e : E} (he : e ∈ F₁) :
    ¬ Conn G ((F₁ ∪ F₂).erase e) (G.src e) (G.dst e) := by
  classical
  intro hbad
  rw [erase_union_of_left (Finset.disjoint_left.mp hdisj he)] at hbad
  let R := Conn G (F₁.erase e)
  have compress : ∀ {x y}, Occupied G F₁ x → Occupied G F₁ y → Conn G F₂ x y → WithLink R a b x y := by
    intro x y hx hy hc
    rcases eq_or_occupied_of_conn G hc with rfl | ⟨hx₂, hy₂⟩
    · exact Or.inl (conn_refl G _ _)
    · rcases pairTrace_eq_or_swap G htrace (occupied_shared_mem G hshared hx hx₂)
        (occupied_shared_mem G hshared hy hy₂) hc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (conn_refl G _ _)
      · exact Or.inr (Or.inl ⟨conn_refl G _ _, conn_refl G _ _⟩)
      · exact Or.inr (Or.inr ⟨conn_refl G _ _, conn_refl G _ _⟩)
  have h := rel_of_conn_union_of_occupied G (withLink_equivalence (conn_equivalence G (F₁.erase e)) a b)
    (Finset.erase_subset _ _) (fun h => Or.inl h) compress ⟨e, he, endpoint_of_src G rfl⟩ ⟨e, he, endpoint_of_dst G rfl⟩ hbad
  have lift {x y : V} (h : R x y) : Conn G F₁ x y := conn_mono G (Finset.erase_subset _ _) h
  have hec := conn_of_mem G he
  rcases h with hc | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact hforest e he hc
  · exact hsep (conn_trans G (conn_symm G (lift ha)) (conn_trans G hec (conn_symm G (lift hb))))
  · exact hsep (conn_trans G (lift ha) (conn_trans G (conn_symm G hec) (lift hb)))

/-- Distinct terminal pairs do not create a cycle when two forests are glued.
The two pairs may meet at one terminal. -/
theorem isForest_union_of_distinct_singlePairTrace {T : Finset V} {F₁ F₂ : Finset E} {a b c d : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (hF₁ : IsForest G F₁) (hF₂ : IsForest G F₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hab : a ≠ b) (hcd : c ≠ d)
    (htrace₁ : SinglePairTrace G T a b F₁) (htrace₂ : SinglePairTrace G T c d F₂)
    (hne : ({a,b} : Finset V) ≠ {c,d}) : IsForest G (F₁ ∪ F₂) := by
  classical
  have sep₁ : ¬ Conn G F₁ c d := by
    intro h
    rcases pairTrace_eq_or_swap G htrace₁ hc hd h with heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcd heq
    · exact hne rfl
    · exact hne (Finset.pair_comm _ _)
  have sep₂ : ¬ Conn G F₂ a b := by
    intro h
    rcases pairTrace_eq_or_swap G htrace₂ ha hb h with heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab heq
    · exact hne rfl
    · exact hne (Finset.pair_comm _ _)
  have shared' := sharedEndpointsIn_swap G hshared
  intro e he hbad
  rcases Finset.mem_union.mp he with he | he
  · exact no_first_bypass_of_singlePairTrace G hshared hdisj hF₁ htrace₂ sep₁ he hbad
  · rw [Finset.union_comm] at hbad
    exact no_first_bypass_of_singlePairTrace G shared' hdisj.symm hF₂ htrace₁ sep₂ he hbad

end Glue
end ForestCorrelations

end
