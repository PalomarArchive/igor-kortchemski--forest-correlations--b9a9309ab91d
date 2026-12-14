module

public import ForestCorrelations.Kernel.Choices.Removal
public import ForestCorrelations.Kernel.Diagonal

/-!
# Spoke sums with arbitrary terminals

The old labels avoid all terminals. Every spoke is oriented from a terminal
into the old network. Exact terminal partitions then restrict which labels
may be chosen in each old component.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The selected forest induces the discrete partition on the terminal set. -/
def TerminalDiscrete (T : Finset V) (F : Finset E) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, Conn G F x y → x = y

/-- The only nonsingleton terminal block is the specified pair. -/
def TerminalSinglePair (T : Finset V) (a b : V) (F : Finset E) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, Conn G F x y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private theorem terminal_attachment_transport {F S : Finset E} {t x y : V}
    (hF : ∀ e ∈ F, G.src e ≠ t ∧ G.dst e ≠ t)
    (hxy : Conn G F x y)
    (h : x = t ∨ ∃ e ∈ S, G.src e = t ∧ Conn G F (G.dst e) x) :
    y = t ∨ ∃ e ∈ S, G.src e = t ∧ Conn G F (G.dst e) y := by
  rcases h with rfl | ⟨e, he, ht, hc⟩
  · exact Or.inl ((conn_root_iff_of_avoids G hF hxy).mp rfl)
  · exact Or.inr ⟨e, he, ht, conn_trans G hc hxy⟩

/-- The terminal and all old components reached by its selected spokes. -/
def TerminalAttached (F S : Finset E) (t x : V) : Prop :=
  x = t ∨ ∃ e ∈ S, G.src e = t ∧ Conn G F (G.dst e) x

private theorem terminal_attachment_unique {T : Finset V} {F S : Finset E} {x t q : V}
    (hF : ∀ e ∈ F, G.src e ∉ T ∧ G.dst e ∉ T)
    (hS : ∀ e ∈ S, G.src e ∈ T ∧ G.dst e ∉ T)
    (hi : Set.InjOn (fun e => componentOf G F (G.dst e)) (S : Set E))
    (ht : t ∈ T) (hq : q ∈ T)
    (hx : TerminalAttached G F S t x) (hy : TerminalAttached G F S q x) : t = q := by
  have avoids {z : V} (hz : z ∈ T) : ∀ e ∈ F, G.src e ≠ z ∧ G.dst e ≠ z :=
    fun e he => ⟨fun h => (hF e he).1 (h.symm ▸ hz), fun h => (hF e he).2 (h.symm ▸ hz)⟩
  rcases hx with rfl | ⟨e, he, het, hex⟩ <;> rcases hy with heq | ⟨f, hf, hfq, hfx⟩
  · exact heq
  · have h := (conn_root_iff_of_avoids G (avoids ht) hfx).mpr rfl
    exact ((hS f hf).2 (h.symm ▸ ht)).elim
  · subst q
    have h := (conn_root_iff_of_avoids G (avoids hq) hex).mpr rfl
    exact ((hS e he).2 (h.symm ▸ hq)).elim
  · have heq : e = f := hi he hf ((componentOf_eq_iff G F).mpr
      (conn_trans G hex (conn_symm G hfx)))
    exact het.symm.trans (heq ▸ hfq)

/-- When at most one spoke leads into any old component, components either
retain old connectivity or connect through a single common terminal. -/
theorem conn_terminal_spokes_iff {T : Finset V} {F S : Finset E} {x y : V}
    (hF : ∀ e ∈ F, G.src e ∉ T ∧ G.dst e ∉ T)
    (hS : ∀ e ∈ S, G.src e ∈ T ∧ G.dst e ∉ T)
    (hi : Set.InjOn (fun e => componentOf G F (G.dst e)) (S : Set E)) :
    Conn G (F ∪ S) x y ↔ Conn G F x y ∨
      ∃ t ∈ T, TerminalAttached G F S t x ∧ TerminalAttached G F S t y := by
  have avoids {t : V} (ht : t ∈ T) : ∀ e ∈ F, G.src e ≠ t ∧ G.dst e ≠ t :=
    fun e he => ⟨fun h => (hF e he).1 (h.symm ▸ ht), fun h => (hF e he).2 (h.symm ▸ ht)⟩
  constructor
  · intro h
    induction h with
    | rel x y hl =>
      obtain ⟨e, he, hl⟩ := hl
      rcases Finset.mem_union.mp he with he | he
      · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e, he, hl⟩)
      · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨G.src e, (hS e he).1, Or.inl rfl,
            Or.inr ⟨e, he, rfl, conn_refl G _ _⟩⟩
        · exact Or.inr ⟨G.src e, (hS e he).1, Or.inr ⟨e, he, rfl, conn_refl G _ _⟩,
            Or.inl rfl⟩
    | refl x => exact Or.inl (conn_refl G F x)
    | symm _ _ _ ih =>
      rcases ih with hc | ⟨t, ht, h₁, h₂⟩
      · exact Or.inl (conn_symm G hc)
      · exact Or.inr ⟨t, ht, h₂, h₁⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with hc | ⟨t, ht, htx, hty⟩ <;> rcases ih₂ with hd | ⟨q, hq, hqy, hqz⟩
      · exact Or.inl (conn_trans G hc hd)
      · exact Or.inr ⟨q, hq, terminal_attachment_transport G (avoids hq) (conn_symm G hc) hqy, hqz⟩
      · exact Or.inr ⟨t, ht, htx, terminal_attachment_transport G (avoids ht) hd hty⟩
      · have heq := terminal_attachment_unique G hF hS hi ht hq hty hqy
        exact Or.inr ⟨t, ht, htx, heq.symm ▸ hqz⟩
  · rintro (hc | ⟨t, _, hx, hy⟩)
    · exact conn_mono G Finset.subset_union_left hc
    · have join {z : V} (hz : TerminalAttached G F S t z) : Conn G (F ∪ S) t z := by
        rcases hz with rfl | ⟨e, he, het, hconn⟩
        · exact conn_refl G _ _
        · have hs : Conn G (F ∪ S) t (G.dst e) := by
            rw [← het]
            exact conn_of_mem G (Finset.mem_union_right F he)
          exact conn_trans G hs (conn_mono G Finset.subset_union_left hconn)
      exact conn_trans G (conn_symm G (join hx)) (join hy)

private theorem spoke_cycle_of_same_source {F S : Finset E} {e f : E}
    (hF : e ∉ F) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (hs : G.src e = G.src f) (hc : Conn G F (G.dst e) (G.dst f)) : ¬ IsForest G (F ∪ S) := by
  intro h
  have hsub : F ⊆ (F ∪ S).erase e := by
    intro g hg
    exact Finset.mem_erase.mpr ⟨fun h => hF (h ▸ hg), Finset.mem_union_left S hg⟩
  have hf' : f ∈ (F ∪ S).erase e := Finset.mem_erase.mpr ⟨Ne.symm hef, Finset.mem_union_right F hf⟩
  have hfconn : Conn G ((F ∪ S).erase e) (G.src e) (G.dst f) := by
    rw [hs]
    exact conn_of_mem G hf'
  exact h e (Finset.mem_union_right F he) (conn_trans G hfconn (conn_mono G hsub (conn_symm G hc)))

private theorem source_conn_of_same_old_component {F S : Finset E} {e f : E}
    (he : e ∈ S) (hf : f ∈ S) (hc : Conn G F (G.dst e) (G.dst f)) :
    Conn G (F ∪ S) (G.src e) (G.src f) :=
  conn_trans G (conn_of_mem G (Finset.mem_union_right F he))
    (conn_trans G (conn_mono G Finset.subset_union_left hc)
      (conn_symm G (conn_of_mem G (Finset.mem_union_right F hf))))

/-- The exact discrete terminal partition allows at most one selected spoke
per old component, regardless of which terminal supplies the spoke. -/
theorem isForest_terminal_discrete_spokes_iff {T : Finset V} {F S : Finset E}
    (hF : ∀ e ∈ F, G.src e ∉ T ∧ G.dst e ∉ T)
    (hS : ∀ e ∈ S, G.src e ∈ T ∧ G.dst e ∉ T) :
    (IsForest G (F ∪ S) ∧ TerminalDiscrete G T (F ∪ S)) ↔
      IsForest G F ∧ Set.InjOn (fun e => componentOf G F (G.dst e)) (S : Set E) := by
  classical
  have avoids {t : V} (ht : t ∈ T) : ∀ e ∈ F, G.src e ≠ t ∧ G.dst e ≠ t :=
    fun e he => ⟨fun h => (hF e he).1 (h.symm ▸ ht), fun h => (hF e he).2 (h.symm ▸ ht)⟩
  constructor
  · rintro ⟨hf, hd⟩
    refine ⟨?_, ?_⟩
    · intro e he hconn
      exact hf e (Finset.mem_union_left S he)
        (conn_mono G (Finset.erase_subset_erase _ Finset.subset_union_left) hconn)
    · intro e he f hf' hcomp
      by_contra hne
      have hc := (componentOf_eq_iff G F).mp hcomp
      have hs := hd (G.src e) (hS e he).1 (G.src f) (hS f hf').1
        (source_conn_of_same_old_component G he hf' hc)
      exact spoke_cycle_of_same_source G (fun hm => (hF e hm).1 (hS e he).1)
        he hf' hne hs hc hf
  · rintro ⟨hforest, hi⟩
    refine ⟨?_, ?_⟩
    · induction S using Finset.induction_on with
      | empty => simpa using hforest
      | @insert e S he ih =>
        have ht := (hS e (Finset.mem_insert_self _ _)).1
        have hd := (hS e (Finset.mem_insert_self _ _)).2
        have heF : e ∉ F := fun hef => (hF e hef).1 ht
        have heFS : e ∉ F ∪ S := by simp [he, heF]
        have hSub : ∀ f ∈ S, G.src f ∈ T ∧ G.dst f ∉ T := fun f hf => hS f (Finset.mem_insert_of_mem hf)
        have hi' : Set.InjOn (fun e => componentOf G F (G.dst e)) (S : Set E) :=
          fun _ hf _ hg hc => hi (Finset.mem_insert_of_mem hf) (Finset.mem_insert_of_mem hg) hc
        have hUnion : F ∪ insert e S = insert e (F ∪ S) := by
          ext f
          simp only [Finset.mem_union, Finset.mem_insert]
          exact or_left_comm
        rw [hUnion, isForest_insert_iff G heFS]
        refine ⟨ih hSub hi', ?_⟩
        intro hc
        rcases (conn_terminal_spokes_iff G hF hSub hi').mp hc with hconn | ⟨t, htm, hst, hdt⟩
        · exact hd (((conn_root_iff_of_avoids G (avoids ht) hconn).mp rfl).symm ▸ ht)
        · rcases hdt with hEq | ⟨f, hf, _, hconn⟩
          · exact hd (hEq.symm ▸ htm)
          · exact he ((hi (Finset.mem_insert_of_mem hf) (Finset.mem_insert_self _ _)
              ((componentOf_eq_iff G F).mpr hconn)) ▸ hf)
    · intro x hx y hy hc
      rcases (conn_terminal_spokes_iff G hF hS hi).mp hc with hc | ⟨t, ht, hsx, hsy⟩
      · exact ((conn_root_iff_of_avoids G (avoids hx) hc).mp rfl).symm
      · have end_eq {z : V} (hz : z ∈ T) (ha : TerminalAttached G F S t z) : z = t := by
          rcases ha with heq | ⟨e, he, _, hconn⟩
          · exact heq
          · have hd := (conn_root_iff_of_avoids G (avoids hz) hconn).mpr rfl
            exact ((hS e he).2 (hd.symm ▸ hz)).elim
        exact (end_eq hx hsx).trans (end_eq hy hsy).symm

/-- The weight of the discrete terminal partition factors over the old
components, each of which can receive zero or one spoke. -/
theorem massOn_terminal_discrete_spokes [Finite V] {T : Finset V} {L R : Finset E}
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ) :
    massOn G w (L ∪ R) (TerminalDiscrete G T) =
      ∑ F ∈ L.powerset.filter (IsForest G), (∏ e ∈ F, w e) *
        ∏ C : Component G F,
          (1 + ∑ e ∈ R.filter (fun e => componentOf G F (G.dst e) = C), w e) := by
  classical
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr => (hL _ hl).1 (hR _ hr).1
  simp only [massOn, Finset.sum_filter]
  rw [sum_powerset_union_split hdisj]
  apply Finset.sum_congr rfl
  intro F hF
  have hFL := Finset.mem_powerset.mp hF
  let p : E → Component G F := fun e => componentOf G F (G.dst e)
  have event (S : Finset E) (hS : S ∈ R.powerset) :=
    isForest_terminal_discrete_spokes_iff G (fun e he => hL e (hFL he))
      (fun e he => hR e ((Finset.mem_powerset.mp hS) he))
  by_cases hforest : IsForest G F
  · have extensions := sum_prod_injOn_eq_prod_fibers R p w
    simp only [Finset.sum_filter] at extensions
    rw [ite_eq_left hforest, ← extensions, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hSR := Finset.mem_powerset.mp hS
    have hdisj' : Disjoint F S := Finset.disjoint_left.mpr fun _ hf hs =>
      Finset.disjoint_left.mp hdisj (hFL hf) (hSR hs)
    simp only [event S hS, hforest, true_and, Finset.prod_union hdisj']
    split <;> simp
  · rw [ite_eq_right hforest]
    apply Finset.sum_eq_zero
    intro S hS
    exact ite_eq_right (fun h => hforest ((event S hS).mp h).1)

/-- The discrete terminal predicate gives the discrete partition mass `W`. -/
theorem mass_terminal_discrete_eq_W [Fintype E] (T : Finset V) (w : E → ℝ) :
    mass G w (TerminalDiscrete G T) = W G w T ∅ ∅ := by
  refine mass_congr G w _ _ fun F _ => ?_
  simp only [TerminalDiscrete, Finset.notMem_empty, and_false, or_false]
  constructor
  · intro h x hx y hy
    exact ⟨h x hx y hy, fun heq => heq ▸ conn_refl G F _⟩
  · intro h x hx y hy hc
    exact (h x hx y hy).mp hc

/-- For an exact terminal pair, precisely one old component supplies two
spokes, one from each endpoint. Erasing the first such label leaves
an injective choice of the components of all remaining spokes. -/
theorem isForest_terminal_single_pair_spokes_iff {T : Finset V} {F S : Finset E} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hF : ∀ e ∈ F, G.src e ∉ T ∧ G.dst e ∉ T)
    (hS : ∀ e ∈ S, G.src e ∈ T ∧ G.dst e ∉ T) :
    (IsForest G (F ∪ S) ∧ TerminalSinglePair G T a b (F ∪ S)) ↔
      IsForest G F ∧ ∃ e ∈ S, ∃ f ∈ S,
        G.src e = a ∧ G.src f = b ∧ componentOf G F (G.dst e) = componentOf G F (G.dst f) ∧
          Set.InjOn (fun e => componentOf G F (G.dst e)) (S.erase e : Set E) := by
  classical
  let p : E → Component G F := fun e => componentOf G F (G.dst e)
  have avoidS {e : E} (he : e ∈ S) : e ∉ F := fun hm => (hF e hm).1 (hS e he).1
  constructor
  · rintro ⟨hf, hp⟩
    have hl : IsForest G F := by
      intro e he hconn
      exact hf e (Finset.mem_union_left S he)
        (conn_mono G (Finset.erase_subset_erase _ Finset.subset_union_left) hconn)
    have sources {e f : E} (he : e ∈ S) (hf' : f ∈ S) (hne : e ≠ f) (hc : p e = p f) :
        (G.src e = a ∧ G.src f = b) ∨ (G.src e = b ∧ G.src f = a) := by
      have hc' := (componentOf_eq_iff G F).mp hc
      rcases (hp _ (hS e he).1 _ (hS f hf').1).mp (source_conn_of_same_old_component G he hf' hc') with
        heq | hd | hd
      · exact (spoke_cycle_of_same_source G (avoidS he) he hf' hne heq hc' hf).elim
      · exact Or.inl hd
      · exact Or.inr hd
    have candidate : ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧ p e = p f := by
      by_contra! hnone
      have hInj : Set.InjOn p (S : Set E) := by
        intro e he f hf' hc
        by_contra hne
        exact hnone e he f hf' hne hc
      have hd := ((isForest_terminal_discrete_spokes_iff G hF hS).mpr ⟨hl, hInj⟩).2
      exact hab (hd a ha b hb ((hp a ha b hb).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    obtain ⟨e, he, f, hf', hne, hc⟩ := candidate
    have oriented : ∃ e ∈ S, ∃ f ∈ S, G.src e = a ∧ G.src f = b ∧ p e = p f := by
      rcases sources he hf' hne hc with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact ⟨e, he, f, hf', hs, ht, hc⟩
      · exact ⟨f, hf', e, he, ht, hs, hc.symm⟩
    obtain ⟨e, he, f, hf', hsa, hsb, hc⟩ := oriented
    have hfe : f ≠ e := fun h => hab (hsa.symm.trans (h ▸ hsb))
    have hmemf : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hfe, hf'⟩
    refine ⟨hl, e, he, f, hf', hsa, hsb, hc, ?_⟩
    intro g hg j hj hc'
    by_contra hne'
    have hg' := (Finset.mem_erase.mp hg).2
    have hj' := (Finset.mem_erase.mp hj).2
    have hgj : Conn G (F ∪ S.erase e) (G.src g) (G.src j) :=
      source_conn_of_same_old_component G hg hj ((componentOf_eq_iff G F).mp hc')
    have habConn : Conn G (F ∪ S.erase e) a b := by
      rcases sources hg' hj' hne' hc' with ⟨hga, hjb⟩ | ⟨hgb, hja⟩
      · rwa [hga, hjb] at hgj
      · rw [hgb, hja] at hgj
        exact conn_symm G hgj
    have hbd : Conn G (F ∪ S.erase e) b (G.dst e) := by
      have hbf := conn_of_mem G (Finset.mem_union_right F hmemf)
      rw [hsb] at hbf
      exact conn_trans G hbf (conn_mono G Finset.subset_union_left
        (conn_symm G ((componentOf_eq_iff G F).mp hc)))
    have hsd := conn_trans G habConn hbd
    rw [← hsa] at hsd
    apply hf e (Finset.mem_union_right F he)
    apply conn_mono G _ hsd
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact Finset.mem_erase.mpr ⟨fun h => avoidS he (h ▸ hg), Finset.mem_union_left S hg⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,
        Finset.mem_union_right F (Finset.mem_erase.mp hg).2⟩
  · rintro ⟨hl, e, he, f, hf, hsa, hsb, hc, hinj⟩
    have hfe : f ≠ e := fun h => hab (hsa.symm.trans (h ▸ hsb))
    let U := S.erase e
    have heU : e ∉ U := Finset.notMem_erase _ _
    have heFU : e ∉ F ∪ U := by simp [avoidS he, heU]
    have hfU : f ∈ U := Finset.mem_erase.mpr ⟨hfe, hf⟩
    have hUnion : F ∪ S = insert e (F ∪ U) := by
      nth_rw 1 [← Finset.insert_erase he]
      ext g
      simp only [U, Finset.mem_union, Finset.mem_insert]
      exact or_left_comm
    have ⟨hForestU, hDiscrete⟩ := (isForest_terminal_discrete_spokes_iff G hF
      (fun g hg => hS g (Finset.mem_erase.mp hg).2)).mpr ⟨hl, hinj⟩
    have hbd : Conn G (F ∪ U) b (G.dst e) := by
      have hbf := conn_of_mem G (Finset.mem_union_right F hfU)
      rw [hsb] at hbf
      exact conn_trans G hbf (conn_mono G Finset.subset_union_left
        (conn_symm G ((componentOf_eq_iff G F).mp hc)))
    have hsep : ¬ Conn G (F ∪ U) (G.src e) (G.dst e) := by
      rw [hsa]
      exact fun ha' => hab (hDiscrete a ha b hb (conn_trans G ha' (conn_symm G hbd)))
    rw [hUnion, isForest_insert_iff G heFU]
    refine ⟨⟨hForestU, hsep⟩, ?_⟩
    intro x hx y hy
    rw [conn_insert, InsertionConn, hsa]
    constructor
    · rintro (hc' | ⟨hxa, hdy⟩ | ⟨hxd, hay⟩)
      · exact Or.inl (hDiscrete x hx y hy hc')
      · exact Or.inr (Or.inl ⟨hDiscrete x hx a ha hxa,
          (hDiscrete b hb y hy (conn_trans G hbd hdy)).symm⟩)
      · exact Or.inr (Or.inr ⟨hDiscrete x hx b hb (conn_trans G hxd (conn_symm G hbd)),
          (hDiscrete a ha y hy hay).symm⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (conn_refl G _ _)
      · exact Or.inr (Or.inl ⟨conn_refl G _ _, conn_symm G hbd⟩)
      · exact Or.inr (Or.inr ⟨hbd, conn_refl G _ _⟩)

section PairedChoices

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- A fixed pair of marked classes can both supply a label in one component.
Every other component keeps the ordinary zero-or-one choices. -/
theorem sum_prod_one_double_fiber (L A B : Finset E) (p : E → ι) (w : E → R)
    (hAB : Disjoint A B) :
    ∑ S ∈ L.powerset.filter (fun (S : Finset E) => ∃ e ∈ S, ∃ f ∈ S,
      e ∈ A ∧ f ∈ B ∧ p e = p f ∧ Set.InjOn p (S.erase e : Set E)), ∏ e ∈ S, w e =
      ∑ i, (∑ e ∈ (L ∩ A).filter (fun e => p e = i), w e) *
        (∑ f ∈ (L ∩ B).filter (fun f => p f = i), w f) *
          ∏ j ∈ (Finset.univ : Finset ι).erase i, (1 + ∑ g ∈ L.filter (fun g => p g = j), w g) := by
  classical
  let paired (S : Finset E) := ∃ e ∈ S, ∃ f ∈ S,
    e ∈ A ∧ f ∈ B ∧ p e = p f ∧ Set.InjOn p (S.erase e : Set E)
  let first i := (L ∩ A).filter (fun e => p e = i)
  let second i := (L ∩ B).filter (fun f => p f = i)
  let rest i := L.powerset.filter (fun (S : Finset E) => Set.InjOn p (S : Set E) ∧
    ∀ g ∈ S, p g ≠ i)
  let configs := Finset.univ.sigma fun i => (first i).sigma fun _ => (second i).sigma fun _ => rest i
  let selected (j : Σ (_ : ι) (_ : E) (_ : E), Finset E) : Finset E :=
    insert j.2.1 (insert j.2.2.1 j.2.2.2)
  have disjoint {e f : E} (he : e ∈ A) (hf : f ∈ B) : e ≠ f := by
    rintro rfl
    exact Finset.disjoint_left.mp hAB he hf
  have unpack₁ {i e} (he : e ∈ first i) : e ∈ L ∧ e ∈ A ∧ p e = i := by
    obtain ⟨he, hp⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_inter.mp he).1, (Finset.mem_inter.mp he).2, hp⟩
  have unpack₂ {i f} (hf : f ∈ second i) : f ∈ L ∧ f ∈ B ∧ p f = i := by
    obtain ⟨hf, hp⟩ := Finset.mem_filter.mp hf
    exact ⟨(Finset.mem_inter.mp hf).1, (Finset.mem_inter.mp hf).2, hp⟩
  have unpackRest {i S} (hS : S ∈ rest i) :
      S ⊆ L ∧ Set.InjOn p (S : Set E) ∧ ∀ g ∈ S, p g ≠ i := by
    obtain ⟨hS, h⟩ := Finset.mem_filter.mp hS
    exact ⟨Finset.mem_powerset.mp hS, h⟩
  have unpack {i : ι} {e f : E} {S : Finset E} (hj : ⟨i, e, f, S⟩ ∈ configs) :
      e ∈ first i ∧ f ∈ second i ∧ S ∈ rest i := by
    exact ⟨(Finset.mem_sigma.mp (Finset.mem_sigma.mp hj).2).1,
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hj).2).2).1,
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hj).2).2).2⟩
  have image_mem {i : ι} {e f : E} {S : Finset E} (hj : ⟨i, e, f, S⟩ ∈ configs) :
      selected ⟨i, e, f, S⟩ ∈ L.powerset.filter paired := by
    obtain ⟨he, hf, hS⟩ := unpack hj
    obtain ⟨hel, hea, hei⟩ := unpack₁ he
    obtain ⟨hfl, hfb, hfi⟩ := unpack₂ hf
    obtain ⟨hSL, hinj, hnot⟩ := unpackRest hS
    have hef := disjoint hea hfb
    have heS : e ∉ S := fun he => hnot e he hei
    have he' : e ∉ insert f S := by simp [hef, heS]
    change insert e (insert f S) ∈ L.powerset.filter paired
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hel
      (Finset.insert_subset hfl hSL)), e, Finset.mem_insert_self _ _, f,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hea, hfb, hei.trans hfi.symm, ?_⟩
    rw [Finset.erase_insert he']
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxEq | hxOld <;>
      rcases Finset.mem_insert.mp hy with hyEq | hyOld
    · exact hxEq.trans hyEq.symm
    · exact (hnot y hyOld (hxy.symm.trans ((congrArg p hxEq).trans hfi))).elim
    · exact (hnot x hxOld (hxy.trans ((congrArg p hyEq).trans hfi))).elim
    · exact hinj hxOld hyOld hxy
  have bij : ∑ j ∈ configs, w j.2.1 * (w j.2.2.1 * ∏ e ∈ j.2.2.2, w e) =
      ∑ S ∈ L.powerset.filter paired, ∏ e ∈ S, w e := by
    apply Finset.sum_bij (fun j _ => selected j)
    · rintro ⟨i, e, f, S⟩ hj
      exact image_mem hj
    · rintro ⟨i, e, f, S⟩ hj ⟨i', e', f', S'⟩ hj' heq
      obtain ⟨he, hf, hS⟩ := unpack hj
      obtain ⟨he', hf', hS'⟩ := unpack hj'
      obtain ⟨_, hea, hei⟩ := unpack₁ he
      obtain ⟨_, hfb, hfi⟩ := unpack₂ hf
      obtain ⟨_, hea', hei'⟩ := unpack₁ he'
      obtain ⟨_, hfb', hfi'⟩ := unpack₂ hf'
      let U := selected ⟨i, e, f, S⟩
      have hUf : f ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hUe' : e' ∈ U := by
        change e' ∈ selected ⟨i, e, f, S⟩
        rw [heq]
        exact Finset.mem_insert_self _ _
      have hUf' : f' ∈ U := by
        change f' ∈ selected ⟨i, e, f, S⟩
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hiU : Set.InjOn p (U.erase e : Set E) := by
        have heS : e ∉ S := fun h => (unpackRest hS).2.2 e h hei
        have heFS : e ∉ insert f S := by simp [disjoint hea hfb, heS]
        change Set.InjOn p ((insert e (insert f S)).erase e : Set E)
        rw [Finset.erase_insert heFS]
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxEq | hxOld <;>
          rcases Finset.mem_insert.mp hy with hyEq | hyOld
        · exact hxEq.trans hyEq.symm
        · exact ((unpackRest hS).2.2 y hyOld (hxy.symm.trans ((congrArg p hxEq).trans hfi))).elim
        · exact ((unpackRest hS).2.2 x hxOld (hxy.trans ((congrArg p hyEq).trans hfi))).elim
        · exact (unpackRest hS).2.1 hxOld hyOld hxy
      have hee' : e = e' := by
        by_contra hn
        have hmem₁ : e' ∈ U.erase e := Finset.mem_erase.mpr ⟨Ne.symm hn, hUe'⟩
        have hmem₂ : f' ∈ U.erase e := Finset.mem_erase.mpr ⟨(disjoint hea hfb').symm, hUf'⟩
        exact disjoint hea' hfb' (hiU hmem₁ hmem₂ (hei'.trans hfi'.symm))
      cases hee'
      have hii' : i = i' := hei.symm.trans hei'
      cases hii'
      have hff' : f = f' := hiU (Finset.mem_erase.mpr ⟨(disjoint hea hfb).symm, hUf⟩)
        (Finset.mem_erase.mpr ⟨(disjoint hea hfb').symm, hUf'⟩) (hfi.trans hfi'.symm)
      cases hff'
      have hu₁ : e ∉ S := fun h => (unpackRest hS).2.2 e h hei
      have hv₁ : f ∉ S := fun h => (unpackRest hS).2.2 f h hfi
      have hu₂ : e ∉ S' := fun h => (unpackRest hS').2.2 e h hei'
      have hv₂ : f ∉ S' := fun h => (unpackRest hS').2.2 f h hfi'
      have he₁ : e ∉ insert f S := by simp [disjoint hea hfb, hu₁]
      have he₂ : e ∉ insert f S' := by simp [disjoint hea hfb, hu₂]
      have hss' : S = S' := by
        simpa only [selected, Finset.erase_insert he₁, Finset.erase_insert he₂,
          Finset.erase_insert hv₁, Finset.erase_insert hv₂] using
          congrArg (fun U : Finset E => (U.erase e).erase f) heq
      cases hss'
      rfl
    · intro S hS
      obtain ⟨hs, e, he, f, hf, hea, hfb, hpf, hinj⟩ := Finset.mem_filter.mp hS
      let U := (S.erase e).erase f
      have hUS : U ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hfe := (disjoint hea hfb).symm
      have hm : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hfe, hf⟩
      refine ⟨⟨p e, e, f, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_powerset.mp hs) he, hea⟩, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_powerset.mp hs) hf, hfb⟩, hpf.symm⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUS.trans (Finset.mem_powerset.mp hs)),
            hinj.mono (Finset.erase_subset _ _), ?_⟩
          intro g hg hp
          obtain ⟨hne, hg'⟩ := Finset.mem_erase.mp hg
          exact hne (hinj hg' hm (hp.trans hpf))
      · change insert e (insert f ((S.erase e).erase f)) = S
        rw [Finset.insert_erase hm, Finset.insert_erase he]
    · rintro ⟨i, e, f, S⟩ hj
      obtain ⟨he, hf, hS⟩ := unpack hj
      obtain ⟨_, hea, hei⟩ := unpack₁ he
      obtain ⟨_, hfb, hfi⟩ := unpack₂ hf
      have heS : e ∉ S := fun h => (unpackRest hS).2.2 e h hei
      have hfS : f ∉ S := fun h => (unpackRest hS).2.2 f h hfi
      have heFS : e ∉ insert f S := by simp [disjoint hea hfb, heS]
      simp only [selected, Finset.prod_insert heFS, Finset.prod_insert hfS]
  calc
    _ = ∑ j ∈ configs, w j.2.1 * (w j.2.2.1 * ∏ e ∈ j.2.2.2, w e) := bij.symm
    _ = ∑ i, (∑ e ∈ first i, w e) * (∑ f ∈ second i, w f) *
        (∑ S ∈ rest i, ∏ g ∈ S, w g) := by
      simp only [configs, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    _ = _ := by
      simp only [rest, first, second, sum_prod_injOn_avoid_fiber]

end PairedChoices

/-- The mass of a single terminal pair is the sum over old forests and their
components. The distinguished component receives one spoke from each endpoint,
and the others receive at most one spoke from any terminal. -/
theorem massOn_terminal_single_pair_spokes [Finite V] {T : Finset V} {L R : Finset E} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ) :
    massOn G w (L ∪ R) (TerminalSinglePair G T a b) =
      ∑ F ∈ L.powerset.filter (IsForest G), (∏ e ∈ F, w e) *
        ∑ C : Component G F,
          (∑ e ∈ R.filter (fun e => G.src e = a ∧ componentOf G F (G.dst e) = C), w e) *
          (∑ f ∈ R.filter (fun f => G.src f = b ∧ componentOf G F (G.dst f) = C), w f) *
            ∏ D ∈ (Finset.univ : Finset (Component G F)).erase C,
              (1 + ∑ g ∈ R.filter (fun g => componentOf G F (G.dst g) = D), w g) := by
  classical
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr => (hL _ hl).1 (hR _ hr).1
  let markedA := R.filter (fun e => G.src e = a)
  let markedB := R.filter (fun e => G.src e = b)
  have disjointMarked : Disjoint markedA markedB := Finset.disjoint_left.mpr fun _ ha' hb' =>
    hab ((Finset.mem_filter.mp ha').2.symm.trans (Finset.mem_filter.mp hb').2)
  have intersectA : R ∩ markedA = markedA := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have intersectB : R ∩ markedB = markedB := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  simp only [massOn, Finset.sum_filter]
  rw [sum_powerset_union_split hdisj]
  apply Finset.sum_congr rfl
  intro F hF
  have hFL := Finset.mem_powerset.mp hF
  let p : E → Component G F := fun e => componentOf G F (G.dst e)
  have event (S : Finset E) (hS : S ∈ R.powerset) :
      (IsForest G (F ∪ S) ∧ TerminalSinglePair G T a b (F ∪ S)) ↔
        IsForest G F ∧ ∃ e ∈ S, ∃ f ∈ S, e ∈ markedA ∧ f ∈ markedB ∧
          p e = p f ∧ Set.InjOn p (S.erase e : Set E) := by
    have hSR := Finset.mem_powerset.mp hS
    rw [isForest_terminal_single_pair_spokes_iff G ha hb hab (fun e he => hL e (hFL he))
      (fun e he => hR e (hSR he))]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨e, he, f, hf, heA, hfB, hpf, hi⟩
      exact ⟨e, he, f, hf, Finset.mem_filter.mpr ⟨hSR he, heA⟩,
        Finset.mem_filter.mpr ⟨hSR hf, hfB⟩, hpf, hi⟩
    · rintro ⟨e, he, f, hf, heA, hfB, hpf, hi⟩
      exact ⟨e, he, f, hf, (Finset.mem_filter.mp heA).2, (Finset.mem_filter.mp hfB).2, hpf, hi⟩
  by_cases hforest : IsForest G F
  · have extensions := sum_prod_one_double_fiber R markedA markedB p w disjointMarked
    simp only [intersectA, intersectB, markedA, markedB, Finset.filter_filter, Finset.sum_filter] at extensions
    rw [ite_eq_left hforest, ← extensions, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hSR := Finset.mem_powerset.mp hS
    have hdisj' : Disjoint F S := Finset.disjoint_left.mpr fun _ hf hs =>
      Finset.disjoint_left.mp hdisj (hFL hf) (hSR hs)
    simp only [event S hS, hforest, true_and, Finset.prod_union hdisj']
    split <;> simp
  · rw [ite_eq_right hforest]
    apply Finset.sum_eq_zero
    intro S hS
    exact ite_eq_right (fun h => hforest ((event S hS).mp h).1)

/-- The single-pair event gives `W` on the full terminal set. -/
theorem mass_terminal_single_pair_eq_W [Fintype E] (T : Finset V) (w : E → ℝ) (a b : V) :
    mass G w (TerminalSinglePair G T a b) = W G w T {a,b} ∅ := by
  classical
  refine mass_congr G w _ _ fun F _ => ?_
  simp only [TerminalSinglePair, Finset.notMem_empty, and_false, or_false,
    Finset.mem_insert, Finset.mem_singleton]
  have eqPattern (x y : V) : (x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔
      (x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
    constructor
    · rintro (rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inl h₁, Or.inr h₂⟩
      · exact Or.inr ⟨Or.inr h₁, Or.inl h₂⟩
    · rintro (rfl | ⟨rfl | rfl, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
  exact ⟨fun h x hx y hy => (h x hx y hy).trans (eqPattern x y),
    fun h x hx y hy => (h x hx y hy).trans (eqPattern x y).symm⟩

/-- The vertex loads contributed by the labels in the supplied spoke set. -/
def spokeVertexLoad {R : Type*} [AddCommMonoid R] (L : Finset E) (w : E → R) (x : V) : R :=
  ∑ e ∈ L.filter (fun e => G.dst e = x), w e

/-- The contribution of one terminal to the vertex loads. -/
def terminalSourceLoad {R : Type*} [AddCommMonoid R] (L : Finset E) (w : E → R) (a x : V) : R :=
  spokeVertexLoad G (L.filter (fun e => G.src e = a)) w x

/-- Regroup the vertex loads by the old component of each label's endpoint. -/
theorem componentLoad_spokeVertexLoad [Fintype V] {R : Type*} [AddCommMonoid R]
    (F L : Finset E) (w : E → R) (C : Component G F) :
    componentLoad G F (spokeVertexLoad G L w) C =
      ∑ e ∈ L.filter (fun e => componentOf G F (G.dst e) = C), w e := by
  classical
  let marked := L.filter (fun e => componentOf G F (G.dst e) = C)
  unfold componentLoad spokeVertexLoad
  calc
    _ = ∑ x : V, ∑ e ∈ marked.filter (fun e => G.dst e = x), w e := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : componentOf G F x = C
      · rw [ite_eq_left hx]
        congr 1
        ext e
        simp only [marked, Finset.mem_filter]
        exact ⟨fun ⟨he, h⟩ => ⟨⟨he, h.symm ▸ hx⟩, h⟩,
          fun ⟨⟨he, _⟩, h⟩ => ⟨he, h⟩⟩
      · rw [ite_eq_right hx]
        symm
        apply Finset.sum_eq_zero
        intro e he
        obtain ⟨hm, hd⟩ := Finset.mem_filter.mp he
        exact (hx (hd ▸ (Finset.mem_filter.mp hm).2)).elim
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ (G.dst e)) w

/-- The total load at a vertex is the sum of its loads from the individual
terminals. -/
theorem sum_terminalSourceLoad_eq_spokeVertexLoad {R : Type*} [AddCommMonoid R]
    (T : Finset V) (L : Finset E) (w : E → R) (hL : ∀ e ∈ L, G.src e ∈ T) (x : V) :
    ∑ a ∈ T, terminalSourceLoad G L w a x = spokeVertexLoad G L w x := by
  classical
  unfold terminalSourceLoad spokeVertexLoad
  simp only [Finset.filter_filter]
  calc
    _ = ∑ a ∈ T, ∑ e ∈ (L.filter (fun e => G.dst e = x)).filter (fun e => G.src e = a), w e := by
      simp only [Finset.filter_filter, and_comm]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun e he => hL e (Finset.mem_filter.mp he).1) w

/-- The discrete terminal partition mass equals the loaded diagonal forest
polynomial of the old edge set. -/
theorem massOn_terminal_discrete_eq_rho [Fintype V] [DecidableEq V]
    {T : Finset V} {L R : Finset E}
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ) :
    massOn G w (L ∪ R) (TerminalDiscrete G T) = rho G L w (spokeVertexLoad G R w) := by
  rw [massOn_terminal_discrete_spokes G hL hR, rho, forestPolynomial_diagonal]
  simp only [componentLoad_spokeVertexLoad]

private theorem bilinear_fiberwise [Fintype V] {C K : Type*} [Fintype C] [CommSemiring K]
    (p : V → C) (u v : V → K) (h : C → K) :
    (∑ x, ∑ y, if p x = p y then u x * h (p x) * v y else 0) =
      ∑ c, (∑ x : V, if p x = c then u x else 0) * (∑ y : V, if p y = c then v y else 0) * h c := by
  classical
  calc
    _ = ∑ c, ∑ x ∈ Finset.univ.filter (fun x => p x = c), ∑ y : V,
        if p x = p y then u x * h (p x) * v y else 0 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (p x)) _
    _ = ∑ c, ∑ x ∈ Finset.univ.filter (fun x => p x = c),
        u x * h c * ∑ y ∈ Finset.univ.filter (fun y => p y = c), v y := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro x hx
      have hp := (Finset.mem_filter.mp hx).2
      simp only [hp, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : p y = c
      · simp [hy]
      · simp [hy, Ne.symm hy]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [← Finset.sum_mul, Finset.sum_filter]
      ac_rfl

/-- The single-pair mass equals the source-load bilinear form with the
unnormalized connection kernel. -/
theorem massOn_terminal_single_pair_eq_bilinear_S [Fintype V] [DecidableEq V]
    {T : Finset V} {L R : Finset E} {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ) :
    massOn G w (L ∪ R) (TerminalSinglePair G T a b) =
      ∑ x, ∑ y, terminalSourceLoad G R w a x * S G L w (spokeVertexLoad G R w) x y *
        terminalSourceLoad G R w b y := by
  classical
  let u := terminalSourceLoad G R w a
  let v := terminalSourceLoad G R w b
  let m := spokeVertexLoad G R w
  let Q := L.powerset.filter (IsForest G)
  have load (F : Finset E) (C : Component G F) (t : V) :
      (∑ e ∈ R.filter (fun e => G.src e = t ∧ componentOf G F (G.dst e) = C), w e) =
        componentLoad G F (terminalSourceLoad G R w t) C := by
    have eqFun : terminalSourceLoad G R w t = spokeVertexLoad G (R.filter (fun e => G.src e = t)) w := by
      funext x
      unfold terminalSourceLoad spokeVertexLoad
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext e
      simp
    rw [eqFun]
    simpa only [Finset.filter_filter] using
      (componentLoad_spokeVertexLoad G F (R.filter (fun e => G.src e = t)) w C).symm
  rw [massOn_terminal_single_pair_spokes G ha hb hab hL hR]
  trans (∑ F ∈ Q, (∏ e ∈ F, w e) * ∑ C,
      componentLoad G F u C * componentLoad G F v C *
        ∏ D ∈ Finset.univ.erase C, (1 + componentLoad G F m D))
  · apply Finset.sum_congr rfl
    intro F _
    congr 1
    apply Finset.sum_congr rfl
    intro C _
    congr 1
    · congr 1
      · convert load F C a using 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter]
      · convert load F C b using 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter]
    · apply Finset.prod_congr rfl
      intro D _
      congr 1
      convert (componentLoad_spokeVertexLoad G F R w D).symm using 1
  · symm
    calc
      _ = ∑ F ∈ Q, ∑ x, ∑ y, u x * (if Conn G F x y then
          (∏ e ∈ F, w e) * componentProductWithout G F m x else 0) * v y := by
        let term (x y : V) (F : Finset E) := u x * (if Conn G F x y then
          (∏ e ∈ F, w e) * componentProductWithout G F m x else 0) * v y
        have swap (x : V) : (∑ y, ∑ F ∈ Q, term x y F) = ∑ F ∈ Q, ∑ y, term x y F := Finset.sum_comm
        simp only [S, Finset.mul_sum, Finset.sum_mul]
        change (∑ x, ∑ y, ∑ F ∈ Q, term x y F) = ∑ F ∈ Q, ∑ x, ∑ y, term x y F
        simp only [swap]
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro F _
        let p := componentOf G F
        let coeff (C : Component G F) := (∏ e ∈ F, w e) *
          ∏ D ∈ Finset.univ.erase C, (1 + componentLoad G F m D)
        calc
          _ = ∑ x, ∑ y, if p x = p y then u x * coeff (p x) * v y else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y _
            have heq : p x = p y ↔ Conn G F x y := componentOf_eq_iff G F
            by_cases h : Conn G F x y <;> simp [heq, h, coeff, p, componentProductWithout]
          _ = ∑ C, componentLoad G F u C * componentLoad G F v C * coeff C :=
            bilinear_fiberwise p u v coeff
          _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro C _
            simp only [coeff, mul_assoc, mul_left_comm]

/-- The ratio of pair mass to discrete mass is the bilinear form for the
normalized connection kernel. -/
theorem terminal_single_pair_ratio_eq_bilinear_kernel [Fintype V] [DecidableEq V]
    {T : Finset V} {L R : Finset E} {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ) :
    massOn G w (L ∪ R) (TerminalSinglePair G T a b) /
      massOn G w (L ∪ R) (TerminalDiscrete G T) =
      ∑ x, ∑ y, terminalSourceLoad G R w a x *
        (S G L w (spokeVertexLoad G R w) x y / rho G L w (spokeVertexLoad G R w)) *
          terminalSourceLoad G R w b y := by
  rw [massOn_terminal_single_pair_eq_bilinear_S G ha hb hab hL hR,
    massOn_terminal_discrete_eq_rho G hL hR]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

/-- The diagonal entry plus the load-weighted row of the unnormalized
connection kernel equals the partition function. -/
theorem sum_S_mul_add_diag_eq_rho [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (L : Finset E) (w : E → R) (m : V → R) (x : V) :
    (∑ y, S G L w m x y * m y) + S G L w m x x = rho G L w m := by
  classical
  rw [rho, forestPolynomial_diagonal]
  simp only [S, Finset.sum_mul, conn_refl G, ite_true]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  let a := ∏ e ∈ F, w e
  let C := componentOf G F x
  let b := componentProductWithout G F m x
  change (∑ y, (if Conn G F x y then a * b else 0) * m y) + a * b =
    a * ∏ D, (1 + componentLoad G F m D)
  have rowsum : (∑ y, (if Conn G F x y then a * b else 0) * m y) =
      a * b * componentLoad G F m C := by
    rw [componentLoad, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have heq : componentOf G F y = C ↔ Conn G F x y := by
      exact (componentOf_eq_iff G F).trans ⟨conn_symm G, conn_symm G⟩
    by_cases h : Conn G F x y <;> simp [h, heq]
  have factor : (∏ D, (1 + componentLoad G F m D)) = (1 + componentLoad G F m C) * b :=
    (Finset.mul_prod_erase Finset.univ (fun D => 1 + componentLoad G F m D) (Finset.mem_univ C)).symm
  rw [rowsum, factor]
  simp only [add_mul, mul_add, one_mul]
  ac_rfl

/-- The normalized kernel satisfies the corresponding row-sum identity. -/
theorem sum_normalized_S_mul_add_diag_eq_one [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x : V) (hρ : rho G L w m ≠ 0) :
    (∑ y, (S G L w m x y / rho G L w m) * m y) + S G L w m x x / rho G L w m = 1 := by
  rw [← div_self hρ, ← sum_S_mul_add_diag_eq_rho G L w m x, add_div]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

/-- The diagonal forest polynomial is the partition function of the network
with the specified new vertex and its available spokes. -/
theorem massOn_union_spokes_eq_rho [Fintype V] [DecidableEq V] {L R : Finset E} {root : V}
    (hL : ∀ e ∈ L, G.src e ≠ root ∧ G.dst e ≠ root) (hR : ∀ e ∈ R, G.src e = root)
    (w : E → ℝ) :
    massOn G w (L ∪ R) (fun _ => True) = rho G L w (spokeVertexLoad G R w) := by
  rw [massOn_union_spokes G hL hR, rho, forestPolynomial_diagonal]
  simp only [componentLoad_spokeVertexLoad]

/-- The two-point mass avoiding the new vertex is the unnormalized kernel. -/
theorem massOn_union_spokes_conn_avoid_root_eq_S [Fintype V] [DecidableEq V]
    {L R : Finset E} {root x y : V}
    (hL : ∀ e ∈ L, G.src e ≠ root ∧ G.dst e ≠ root) (hR : ∀ e ∈ R, G.src e = root)
    (hx : x ≠ root) (w : E → ℝ) :
    massOn G w (L ∪ R) (fun F => Conn G F x y ∧ ¬ Conn G F x root) =
      S G L w (spokeVertexLoad G R w) x y := by
  classical
  rw [massOn_union_spokes_conn_avoid_root G hL hR hx w]
  simp only [S, Finset.sum_filter, componentProductWithout, componentLoad_spokeVertexLoad]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hForest : IsForest G F <;> by_cases hConn : Conn G F x y <;>
    simp [hForest, hConn]

/-- The discrete partition mass equals the loaded diagonal polynomial whenever
the available old labels and spokes exhaust the label type. -/
theorem W_discrete_eq_rho_of_spokes [Fintype V] [DecidableEq V] [Fintype E]
    {T : Finset V} {L R : Finset E} (hcover : L ∪ R = Finset.univ)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ) :
    W G w T ∅ ∅ = rho G L w (spokeVertexLoad G R w) := by
  simpa only [hcover, massOn_univ, mass_terminal_discrete_eq_W] using
    massOn_terminal_discrete_eq_rho G hL hR w

/-- Lemma 3.3's pair ratio, written directly with exact terminal partition
masses and the normalized connection kernel. -/
theorem W_single_pair_ratio_eq_bilinear_of_spokes [Fintype V] [DecidableEq V] [Fintype E]
    {T : Finset V} {L R : Finset E} {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hcover : L ∪ R = Finset.univ)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ) :
    W G w T {a,b} ∅ / W G w T ∅ ∅ =
      ∑ x, ∑ y, terminalSourceLoad G R w a x *
        (S G L w (spokeVertexLoad G R w) x y / rho G L w (spokeVertexLoad G R w)) *
          terminalSourceLoad G R w b y := by
  have hpair : ({a,b} : Finset V) =
      @insert V (Finset V) (@Finset.instInsert V (fun x y => Classical.propDecidable (x = y))) a {b} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hpair]
  simpa only [hcover, massOn_univ, mass_terminal_single_pair_eq_W, mass_terminal_discrete_eq_W] using
    terminal_single_pair_ratio_eq_bilinear_kernel G ha hb hab hL hR w

end ForestCorrelations

end
