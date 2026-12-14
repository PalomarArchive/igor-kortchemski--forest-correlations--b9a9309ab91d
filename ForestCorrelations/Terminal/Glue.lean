module

public import ForestCorrelations.Terminal.GlueAlgebra
public import ForestCorrelations.Forest.MassInsertion
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Tauto

public section

open scoped Classical

namespace ForestCorrelations
namespace Glue

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E)

/-- The equivalence closure of connectivity in the two pieces. -/
def PieceConn (F₁ F₂ : Finset E) : V → V → Prop :=
  Relation.EqvGen (fun x y => Conn G F₁ x y ∨ Conn G F₂ x y)

/-- Connectivity after gluing is the equivalence closure of the two piecewise
connectivity relations. No finiteness or disjointness is needed here. -/
theorem conn_union_iff_pieceConn (F₁ F₂ : Finset E) (x y : V) :
    Conn G (F₁ ∪ F₂) x y ↔ PieceConn G F₁ F₂ x y := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
        obtain ⟨e, he, hlink⟩ := h
        apply Relation.EqvGen.rel
        rcases Finset.mem_union.mp he with he₁ | he₂
        · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e, he₁, hlink⟩)
        · exact Or.inr (Relation.EqvGen.rel _ _ ⟨e, he₂, hlink⟩)
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel _ _ h =>
        exact h.elim (conn_mono G (Finset.subset_union_left))
          (conn_mono G Finset.subset_union_right)
    | refl a => exact conn_refl G _ a
    | symm _ _ _ ih => exact conn_symm G ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact conn_trans G ih₁ ih₂

/-- All terminals are isolated in the trace of the selected edge set. -/
@[expose] def DisconnectedTrace (T : Finset V) (F : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, Conn G F i j ↔ i = j

/-- The only non-singleton terminal block is `{a,b}`; every other terminal is
retained as a singleton. -/
@[expose] def SinglePairTrace (T : Finset V) (a b : V) (F : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, Conn G F i j ↔
    i = j ∨ (i ∈ ({a, b} : Finset V) ∧ j ∈ ({a, b} : Finset V))

/-- Incidence of a vertex with a labelled edge. -/
@[expose] def Endpoint (e : E) (x : V) : Prop := G.src e = x ∨ G.dst e = x

/-- Every vertex incident with labels from both pieces is a terminal. Taking
the ambient label finsets as arguments makes disjointness a separate fact. -/
@[expose] def SharedEndpointsIn (T : Finset V) (L₁ L₂ : Finset E) : Prop :=
  ∀ e ∈ L₁, ∀ f ∈ L₂, ∀ x, Endpoint G e x → Endpoint G f x → x ∈ T

/-- Equivalence closure of the two connectivity relations after restricting
their generating steps to terminals. -/
@[expose] def TerminalPieceConn (T : Finset V) (F₁ F₂ : Finset E) : V → V → Prop :=
  Relation.EqvGen (fun x y =>
    x ∈ T ∧ y ∈ T ∧ (Conn G F₁ x y ∨ Conn G F₂ x y))

/-- The discrete trace is the empty-block `W` predicate. -/
theorem disconnectedTrace_iff (T : Finset V) (F : Finset E) :
    DisconnectedTrace G T F ↔ ∀ i ∈ T, ∀ j ∈ T,
      Conn G F i j ↔ i = j ∨
        (i ∈ (∅ : Finset V) ∧ j ∈ (∅ : Finset V)) ∨
        (i ∈ (∅ : Finset V) ∧ j ∈ (∅ : Finset V)) := by
  simp only [DisconnectedTrace, Finset.notMem_empty, and_false, or_false]

/-- The single-pair trace is the corresponding two-block `W` predicate. -/
theorem singlePairTrace_iff (T : Finset V) (a b : V) (F : Finset E) :
    SinglePairTrace G T a b F ↔ ∀ i ∈ T, ∀ j ∈ T,
      Conn G F i j ↔ i = j ∨ (i ∈ ({a, b} : Finset V) ∧ j ∈ ({a, b} : Finset V)) ∨
        (i ∈ (∅ : Finset V) ∧ j ∈ (∅ : Finset V)) := by
  simp only [SinglePairTrace, Finset.notMem_empty, and_false, or_false]

private def labelGraph (F : Finset E) : SimpleGraph V where
  Adj x y := ∃ e ∈ F, Link G e x y
  symm.symm x y := by
    rintro ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inr h⟩
    · exact ⟨e, he, Or.inl h⟩
  loopless.irrefl x := by
    rintro ⟨e, _, h | h⟩
    · exact G.loopless e (h.1.trans h.2.symm)
    · exact G.loopless e (h.1.trans h.2.symm)

private theorem reachable_of_conn {F : Finset E} {x y : V} (h : Conn G F x y) :
    (labelGraph G F).Reachable x y := by
  induction h with
  | rel _ _ h => exact SimpleGraph.Adj.reachable h
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem conn_of_walk {F : Finset E} {x y : V} :
    (labelGraph G F).Walk x y → Conn G F x y := by
  intro p
  induction p with
  | nil => exact conn_refl G _ _
  | cons h _ ih => exact conn_trans G (Relation.EqvGen.rel _ _ h) ih

private theorem link_endpoint_left {e : E} {x y : V} (h : Link G e x y) :
    G.src e = x ∨ G.dst e = x := by
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

private theorem link_endpoint_right {e : E} {x y : V} (h : Link G e x y) :
    G.src e = y ∨ G.dst e = y := by
  rcases h with h | h
  · exact Or.inr h.2
  · exact Or.inl h.1

private theorem eq_start_of_same_link {e : E} {a c x y : V}
    (hac : Link G e a c) (hxy : Link G e x y) : x = a ∨ y = a := by
  rcases hac with hac | hac <;> rcases hxy with hxy | hxy
  · exact Or.inl (hxy.1.symm.trans hac.1)
  · exact Or.inr (hxy.1.symm.trans hac.1)
  · exact Or.inr (hxy.2.symm.trans hac.2)
  · exact Or.inl (hxy.2.symm.trans hac.2)

private def piece (F₁ F₂ : Finset E) : Bool → Finset E
  | true => F₁
  | false => F₂

/-- Scan a nonempty two-coloured walk. Its colour changes occur at common
endpoints, hence at terminals, and its monochromatic segments generate the
terminal equivalence closure. -/
private theorem terminalPieceConn_scan {T : Finset V} {F₁ F₂ : Finset E} {c : Bool}
    {t x y : V} (f : E) (hf : f ∈ piece F₁ F₂ c) (hfx : Endpoint G f x)
    (hacc : Conn G (piece F₁ F₂ c) t x) (p : (labelGraph G (F₁ ∪ F₂)).Walk x y)
    (hshared : SharedEndpointsIn G T F₁ F₂) (ht : t ∈ T) (hy : y ∈ T) :
    TerminalPieceConn G T F₁ F₂ t y := by
  induction p generalizing t c f with
  | nil =>
      exact Relation.EqvGen.rel _ _ ⟨ht, hy, by
        cases c
        · exact Or.inr hacc
        · exact Or.inl hacc⟩
  | @cons x z y hxy q ih =>
      obtain ⟨e, he, hxz⟩ := hxy
      have hexy : Conn G (piece F₁ F₂ c) x z → Conn G (piece F₁ F₂ c) t z :=
        fun hxz' => conn_trans G hacc hxz'
      cases c with
      | true =>
          by_cases he₁ : e ∈ F₁
          · apply ih (c := true) e he₁ (link_endpoint_right G hxz)
                  (hexy (Relation.EqvGen.rel _ _ ⟨e, he₁, hxz⟩)) ht hy
          · have he₂ : e ∈ F₂ := (Finset.mem_union.mp he).resolve_left he₁
            have hxT : x ∈ T := hshared f hf e he₂ x hfx (link_endpoint_left G hxz)
            apply Relation.EqvGen.trans (y := x)
            · exact Relation.EqvGen.rel _ _ ⟨ht, hxT, Or.inl hacc⟩
            · exact ih (c := false) e he₂ (link_endpoint_right G hxz)
                (Relation.EqvGen.rel _ _ ⟨e, he₂, hxz⟩) hxT hy
      | false =>
          by_cases he₁ : e ∈ F₁
          · have hxT : x ∈ T := hshared e he₁ f hf x (link_endpoint_left G hxz) hfx
            apply Relation.EqvGen.trans (y := x)
            · exact Relation.EqvGen.rel _ _ ⟨ht, hxT, Or.inr hacc⟩
            · exact ih (c := true) e he₁ (link_endpoint_right G hxz)
                (Relation.EqvGen.rel _ _ ⟨e, he₁, hxz⟩) hxT hy
          · have he₂ : e ∈ F₂ := (Finset.mem_union.mp he).resolve_left he₁
            apply ih (c := false) e he₂ (link_endpoint_right G hxz)
                  (hexy (Relation.EqvGen.rel _ _ ⟨e, he₂, hxz⟩)) ht hy

private theorem terminalPieceConn_of_walk {T : Finset V} {F₁ F₂ : Finset E} {x y : V}
    (p : (labelGraph G (F₁ ∪ F₂)).Walk x y)
    (hshared : SharedEndpointsIn G T F₁ F₂) (hx : x ∈ T) (hy : y ∈ T) :
    TerminalPieceConn G T F₁ F₂ x y := by
  cases p with
  | nil => exact Relation.EqvGen.refl x
  | @cons x z y hxy q =>
      obtain ⟨e, he, hxz⟩ := hxy
      by_cases he₁ : e ∈ F₁
      · exact terminalPieceConn_scan G (c := true) e he₁ (link_endpoint_right G hxz)
          (Relation.EqvGen.rel _ _ ⟨e, he₁, hxz⟩) q hshared hx hy
      · have he₂ : e ∈ F₂ := (Finset.mem_union.mp he).resolve_left he₁
        exact terminalPieceConn_scan G (c := false) e he₂ (link_endpoint_right G hxz)
          (Relation.EqvGen.rel _ _ ⟨e, he₂, hxz⟩) q hshared hx hy

private theorem conn_union_of_terminalPieceConn {T : Finset V} {F₁ F₂ : Finset E} {x y : V}
    (h : TerminalPieceConn G T F₁ F₂ x y) : Conn G (F₁ ∪ F₂) x y := by
  induction h with
  | rel _ _ h =>
      exact h.2.2.elim (conn_mono G Finset.subset_union_left)
        (conn_mono G Finset.subset_union_right)
  | refl a => exact conn_refl G _ a
  | symm _ _ _ ih => exact conn_symm G ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact conn_trans G ih₁ ih₂

/-- On terminals, union connectivity is generated precisely by terminal
segments lying wholly in one piece. All intermediate colour changes are
therefore common terminals. -/
theorem conn_union_terminals_iff {T : Finset V} {F₁ F₂ : Finset E} {x y : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hx : x ∈ T) (hy : y ∈ T) :
    Conn G (F₁ ∪ F₂) x y ↔ TerminalPieceConn G T F₁ F₂ x y := by
  constructor
  · intro h
    obtain ⟨p⟩ := reachable_of_conn G h
    exact terminalPieceConn_of_walk G p hshared hx hy
  · exact conn_union_of_terminalPieceConn G

/-- Delete the label on the first step of a simple path. The rest of the path
cannot use that label again, even when parallel labels exist. -/
private theorem conn_erase_of_notMem_support {F : Finset E} (e : E) {a c x y : V}
    (hac : Link G e a c) (p : (labelGraph G F).Walk x y) (ha : a ∉ p.support) :
    Conn G (F.erase e) x y := by
  induction p with
  | nil => exact conn_refl G _ _
  | @cons x d y hxy q ih =>
      obtain ⟨f, hfF, hxd⟩ := hxy
      have ha' : a ≠ x ∧ a ∉ q.support := by
        change a ∉ x :: q.support at ha
        simpa only [List.mem_cons, not_or] using ha
      have hfe : f ≠ e := by
        intro hfe
        subst f
        rcases eq_start_of_same_link G hac hxd with hxa | hda
        · exact ha'.1 hxa.symm
        · exact ha'.2 (hda ▸ q.start_mem_support)
      exact conn_trans G (Relation.EqvGen.rel _ _
        ⟨f, Finset.mem_erase.mpr ⟨hfe, hfF⟩, hxd⟩) (ih ha'.2)

/-- Two paths in disjoint label classes between the same distinct endpoints
create a cycle in the labelled union. -/
theorem not_isForest_union_of_conn_of_ne {F₁ F₂ : Finset E} {a b : V}
    (hdisj : Disjoint F₁ F₂) (hab : a ≠ b)
    (h₁ : Conn G F₁ a b) (h₂ : Conn G F₂ a b) :
    ¬ IsForest G (F₁ ∪ F₂) := by
  obtain ⟨p, hp⟩ := (reachable_of_conn G h₂).exists_isPath
  cases p with
  | nil => exact fun _ => hab rfl
  | @cons a c b hac p =>
      let e := Classical.choose hac
      have he : e ∈ F₂ := (Classical.choose_spec hac).1
      have he₁ : e ∉ F₁ := fun he₁ => (Finset.disjoint_left.mp hdisj he₁) he
      have htail : Conn G ((F₁ ∪ F₂).erase e) c b := by
        apply conn_mono G (F := F₂.erase e)
        · intro f hf
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hf).1,
            Finset.mem_union_right F₁ (Finset.mem_erase.mp hf).2⟩
        · exact conn_erase_of_notMem_support G e (Classical.choose_spec hac).2 p
            ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hp).2
      have hab' : Conn G ((F₁ ∪ F₂).erase e) a b := by
        apply conn_mono G (F := F₁) (hxy := h₁)
        intro f hf
        exact Finset.mem_erase.mpr ⟨fun hfe => he₁ (hfe ▸ hf), Finset.mem_union_left F₂ hf⟩
      have hac' : Conn G ((F₁ ∪ F₂).erase e) a c := conn_trans G hab' (conn_symm G htail)
      intro hforest
      apply hforest e (Finset.mem_union_right F₁ he)
      rcases (Classical.choose_spec hac).2 with h | h
      · simpa only [e, h.1, h.2] using hac'
      · exact conn_symm G (by simpa only [e, h.1, h.2] using hac')

private def pairRel (a b : V) (x y : V) : Prop :=
  x = y ∨ (x ∈ ({a, b} : Finset V) ∧ y ∈ ({a, b} : Finset V))

private theorem pairRel_equivalence (a b : V) : Equivalence (pairRel a b) := by
  constructor
  · exact fun _ => Or.inl rfl
  · rintro x y (rfl | ⟨hx, hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  · rintro x y z (rfl | ⟨hx, hy⟩) hyz
    · exact hyz
    · rcases hyz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

private theorem eq_of_terminalPieceConn {T : Finset V} {F₁ F₂ : Finset E} {x y : V}
    (h₁ : DisconnectedTrace G T F₁) (h₂ : DisconnectedTrace G T F₂)
    (h : TerminalPieceConn G T F₁ F₂ x y) : x = y := by
  induction h with
  | rel x y h =>
      exact h.2.2.elim (fun hc => (h₁ x h.1 y h.2.1).mp hc)
        (fun hc => (h₂ x h.1 y h.2.1).mp hc)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma pair_trace_cases {R : V → V → Prop} (hR : Equivalence R)
    {T : Finset V} {a b : V} (hab : a ≠ b)
    (htrace : ∀ i ∈ T, ∀ j ∈ T, R i j → pairRel a b i j) :
    (∀ i ∈ T, ∀ j ∈ T, R i j ↔ i = j) ∨
      (∀ i ∈ T, ∀ j ∈ T, R i j ↔ pairRel a b i j) := by
  classical
  by_cases habR : R a b
  · refine Or.inr fun i hi j hj => ⟨htrace i hi j hj, ?_⟩
    intro hij
    rcases hij with rfl | ⟨hi', hj'⟩
    · exact hR.refl i
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact hR.refl _
      · exact habR
      · exact hR.symm habR
      · exact hR.refl _
  · refine Or.inl fun i hi j hj => ⟨fun hij => ?_, fun h => h ▸ hR.refl i⟩
    rcases htrace i hi j hj hij with same | ⟨hi', hj'⟩
    · exact same
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · rfl
      · exact (habR hij).elim
      · exact (habR (hR.symm hij)).elim
      · rfl

private theorem piece_trace_cases {T : Finset V} {F U : Finset E} {a b : V}
    (hsub : F ⊆ U) (hab : a ≠ b)
    (htrace : SinglePairTrace G T a b U) :
    DisconnectedTrace G T F ∨ SinglePairTrace G T a b F := by
  apply pair_trace_cases (conn_equivalence G F) hab
  intro i hi j hj hij
  exact (htrace i hi j hj).mp (conn_mono G hsub hij)

/-- In an acyclic union with exactly the block `{a,b}`, one piece supplies
the pair and the other is discrete. Both pieces supplying the same pair is
precisely the excluded repeated-path cycle. -/
theorem singlePairTrace_union_forward {T : Finset V} {F₁ F₂ : Finset E} {a b : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hforest : IsForest G (F₁ ∪ F₂)) (htrace : SinglePairTrace G T a b (F₁ ∪ F₂)) :
    (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂) := by
  rcases piece_trace_cases G (Finset.subset_union_left : F₁ ⊆ F₁ ∪ F₂) hab htrace with
    h₁ | h₁ <;> rcases piece_trace_cases G
      (Finset.subset_union_right : F₂ ⊆ F₁ ∪ F₂) hab htrace with h₂ | h₂
  · have hconn := (htrace a ha b hb).mpr (Or.inr ⟨by simp, by simp⟩)
    exact hab (eq_of_terminalPieceConn G h₁ h₂
      ((conn_union_terminals_iff G hshared ha hb).mp hconn)) |>.elim
  · exact Or.inr ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂⟩
  · exact (not_isForest_union_of_conn_of_ne G hdisj hab
      ((h₁ a ha b hb).mpr (Or.inr ⟨by simp, by simp⟩))
      ((h₂ a ha b hb).mpr (Or.inr ⟨by simp, by simp⟩))) hforest |>.elim

/-- The discrete and exact single-pair sectors are characterized without
dropping any of the other terminals. -/
theorem disconnectedTrace_union_iff {T : Finset V} {F₁ F₂ : Finset E}
    (hshared : SharedEndpointsIn G T F₁ F₂) :
    DisconnectedTrace G T (F₁ ∪ F₂) ↔
      DisconnectedTrace G T F₁ ∧ DisconnectedTrace G T F₂ := by
  constructor
  · intro h
    exact ⟨fun i hi j hj => ⟨fun hc => (h i hi j hj).mp
        (conn_mono G Finset.subset_union_left hc), fun heq => heq ▸ conn_refl G _ _⟩,
      fun i hi j hj => ⟨fun hc => (h i hi j hj).mp
        (conn_mono G Finset.subset_union_right hc), fun heq => heq ▸ conn_refl G _ _⟩⟩
  · rintro ⟨h₁, h₂⟩ i hi j hj
    rw [conn_union_terminals_iff G hshared hi hj]
    exact ⟨eq_of_terminalPieceConn G h₁ h₂, fun h => h ▸ Relation.EqvGen.refl i⟩

/-- Conversely, either presentation of the exact pair sector gives that
sector in the union. This is a trace theorem; acyclicity of the union is a
separate graph compatibility condition. -/
private theorem pairRel_of_terminalPieceConn {T : Finset V} {F₁ F₂ : Finset E} {a b x y : V}
    (h : (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂))
    (hc : TerminalPieceConn G T F₁ F₂ x y) : pairRel a b x y := by
  induction hc with
  | rel x y hstep =>
      rcases h with ⟨hp, hd⟩ | ⟨hd, hp⟩
      · exact hstep.2.2.elim (fun hc => (hp x hstep.1 y hstep.2.1).mp hc)
          (fun hc => (hd x hstep.1 y hstep.2.1).mp hc ▸ Or.inl rfl)
      · exact hstep.2.2.elim (fun hc => (hd x hstep.1 y hstep.2.1).mp hc ▸ Or.inl rfl)
          (fun hc => (hp x hstep.1 y hstep.2.1).mp hc)
  | refl x => exact Or.inl rfl
  | symm _ _ _ ih => exact (pairRel_equivalence a b).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (pairRel_equivalence a b).trans ih₁ ih₂

theorem singlePairTrace_union_backward {T : Finset V} {F₁ F₂ : Finset E} {a b : V}
    (hshared : SharedEndpointsIn G T F₁ F₂)
    (h : (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂)) :
    SinglePairTrace G T a b (F₁ ∪ F₂) := by
  intro i hi j hj
  rw [conn_union_terminals_iff G hshared hi hj]
  constructor
  · exact pairRel_of_terminalPieceConn G h
  · intro hij
    rcases hij with rfl | hij
    · exact Relation.EqvGen.refl i
    · rcases h with ⟨hp, _⟩ | ⟨_, hp⟩
      · exact Relation.EqvGen.rel _ _ ⟨hi, hj, Or.inl ((hp i hi j hj).mpr (Or.inr hij))⟩
      · exact Relation.EqvGen.rel _ _ ⟨hi, hj, Or.inr ((hp i hi j hj).mpr (Or.inr hij))⟩

/-- Exact forest-sector characterization for one pair. The reverse
acyclicity obligation is recorded separately from the trace equivalence. -/
theorem isForest_singlePairTrace_union_forward {T : Finset V} {F₁ F₂ : Finset E} {a b : V}
    (hshared : SharedEndpointsIn G T F₁ F₂) (hdisj : Disjoint F₁ F₂)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (h : IsForest G (F₁ ∪ F₂) ∧ SinglePairTrace G T a b (F₁ ∪ F₂)) :
    (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂) :=
  singlePairTrace_union_forward G hshared hdisj ha hb hab h.1 h.2

omit G in
/-- Disjointness of selected labels follows from disjoint ambient label
finsets. -/
theorem disjoint_of_subset {F₁ F₂ L₁ L₂ : Finset E}
    (h₁ : F₁ ⊆ L₁) (h₂ : F₂ ⊆ L₂) (hdisj : Disjoint L₁ L₂) : Disjoint F₁ F₂ :=
  hdisj.mono h₁ h₂

/-- Common-endpoint compatibility restricts to selected label subsets. -/
theorem sharedEndpointsIn_subset {T : Finset V} {F₁ F₂ L₁ L₂ : Finset E}
    (h₁ : F₁ ⊆ L₁) (h₂ : F₂ ⊆ L₂)
    (hshared : SharedEndpointsIn G T L₁ L₂) : SharedEndpointsIn G T F₁ F₂ := by
  intro e he f hf x hxe hxf
  exact hshared e (h₁ he) f (h₂ hf) x hxe hxf

/-- Ambient-label form of the exact disconnected sector formula. -/
theorem disconnectedTrace_union_of_disjointLabels {T : Finset V} {F₁ F₂ L₁ L₂ : Finset E}
    (h₁ : F₁ ⊆ L₁) (h₂ : F₂ ⊆ L₂) (hshared : SharedEndpointsIn G T L₁ L₂) :
    DisconnectedTrace G T (F₁ ∪ F₂) ↔
      DisconnectedTrace G T F₁ ∧ DisconnectedTrace G T F₂ :=
  disconnectedTrace_union_iff G (sharedEndpointsIn_subset G h₁ h₂ hshared)

/-- Ambient-label form of the forward single-pair rule for forest sectors. -/
theorem singlePairTrace_union_of_disjointLabels {T : Finset V} {F₁ F₂ L₁ L₂ : Finset E} {a b : V}
    (h₁ : F₁ ⊆ L₁) (h₂ : F₂ ⊆ L₂) (hdisj : Disjoint L₁ L₂)
    (hshared : SharedEndpointsIn G T L₁ L₂) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hforest : IsForest G (F₁ ∪ F₂)) (htrace : SinglePairTrace G T a b (F₁ ∪ F₂)) :
    (SinglePairTrace G T a b F₁ ∧ DisconnectedTrace G T F₂) ∨
      (DisconnectedTrace G T F₁ ∧ SinglePairTrace G T a b F₂) :=
  singlePairTrace_union_forward G (sharedEndpointsIn_subset G h₁ h₂ hshared)
    (disjoint_of_subset h₁ h₂ hdisj) ha hb hab hforest htrace

/-- The normalized triple and two-pair gluing laws combine additively. -/
theorem normalized_excess_glue_add
    {d₁ d₂ x₁ x₂ y₁ y₂ z₁ z₂ t₁ t₂ u₁ u₂ : ℝ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    normalizedTriple (d₁ * d₂) (x₁ * d₂ + d₁ * x₂) (y₁ * d₂ + d₁ * y₂)
        (z₁ * d₂ + d₁ * z₂)
        (t₁ * d₂ + d₁ * t₂ + x₁ * y₂ + y₁ * x₂ + x₁ * z₂ + z₁ * x₂ +
          y₁ * z₂ + z₁ * y₂) +
      normalizedTwoPairs (d₁ * d₂) (x₁ * d₂ + d₁ * x₂) (y₁ * d₂ + d₁ * y₂)
        (u₁ * d₂ + d₁ * u₂ + x₁ * y₂ + y₁ * x₂) =
    (normalizedTriple d₁ x₁ y₁ z₁ t₁ + normalizedTwoPairs d₁ x₁ y₁ u₁) +
      (normalizedTriple d₂ x₂ y₂ z₂ t₂ + normalizedTwoPairs d₂ x₂ y₂ u₂) := by
  rw [normalizedTriple_glue hd₁ hd₂, normalizedTwoPairs_glue hd₁ hd₂]
  ac_rfl

end Glue
end ForestCorrelations
