module

public import ForestCorrelations.Kernel.Choices.Embedding
public import ForestCorrelations.Kernel.Choices.Terminals

/-!
# Adjoining a vertex with one virtual spoke per vertex

The new vertex is `none`, and every old vertex and old edge retain their
individual labels. This realizes an arbitrary load as the weight of the
associated virtual spoke.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The extension of a network by one virtual spoke from the new root to
each old vertex. -/
def starExtension : Network (Option V) (E ⊕ V) where
  src := Sum.elim (fun e => some (G.src e)) (fun _ => none)
  dst := Sum.elim (fun e => some (G.dst e)) some
  loopless := by
    rintro (e | x) h
    · exact G.loopless e (Option.some_injective _ h)
    · cases h

/-- The old network embeds in its star extension. -/
def starEmbedding : NetworkEmbedding G (starExtension G) where
  vertex := Function.Embedding.some
  label := ⟨Sum.inl, Sum.inl_injective⟩
  source _ := rfl
  target _ := rfl

/-- Names of the original labels inside the larger type. -/
def oldStarLabels (L : Finset E) : Finset (E ⊕ V) := L.map (starEmbedding G).label

/-- Distinct labels for the virtual spokes. -/
def virtualSpokeEmbedding : V ↪ E ⊕ V := ⟨Sum.inr, Sum.inr_injective⟩

/-- The set of all virtual spokes. -/
def virtualSpokes [Fintype V] : Finset (E ⊕ V) := Finset.univ.map virtualSpokeEmbedding

/-- The combined assignment of old edge weights and new spoke weights. -/
def starWeight {R : Type*} (w : E → R) (m : V → R) : E ⊕ V → R := Sum.elim w m

/-- Extend the loads by zero at the new root. -/
def starLoad {R : Type*} [Zero R] (m : V → R) : Option V → R := fun x => x.elim 0 m

@[simp] theorem starEmbedding_vertex (x : V) : (starEmbedding G).vertex x = some x := rfl
@[simp] theorem starEmbedding_label (e : E) : (starEmbedding G).label e = Sum.inl e := rfl
@[simp] theorem virtualSpokeEmbedding_apply (x : V) : (virtualSpokeEmbedding (E := E)) x = Sum.inr x := rfl

@[simp] theorem starExtension_src_old (e : E) : (starExtension G).src (Sum.inl e) = some (G.src e) := rfl
@[simp] theorem starExtension_dst_old (e : E) : (starExtension G).dst (Sum.inl e) = some (G.dst e) := rfl
@[simp] theorem starExtension_src_spoke (x : V) : (starExtension G).src (Sum.inr x) = none := rfl
@[simp] theorem starExtension_dst_spoke (x : V) : (starExtension G).dst (Sum.inr x) = some x := rfl

@[simp] theorem starWeight_old {R : Type*} (w : E → R) (m : V → R) (e : E) :
    starWeight w m (Sum.inl e) = w e := rfl
@[simp] theorem starWeight_spoke {R : Type*} (w : E → R) (m : V → R) (x : V) :
    starWeight w m (Sum.inr x) = m x := rfl

@[simp] theorem starLoad_none {R : Type*} [Zero R] (m : V → R) : starLoad m none = 0 := rfl
@[simp] theorem starLoad_some {R : Type*} [Zero R] (m : V → R) (x : V) : starLoad m (some x) = m x := rfl

/-- Every old label avoids the virtual root. -/
theorem oldStarLabels_avoid_root {L : Finset E} {e : E ⊕ V} (he : e ∈ oldStarLabels G L) :
    (starExtension G).src e ≠ none ∧ (starExtension G).dst e ≠ none := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
  simp

/-- Every spoke is oriented away from the virtual root. -/
theorem virtualSpokes_source [Fintype V] {e : E ⊕ V} (he : e ∈ (virtualSpokes : Finset (E ⊕ V))) :
    (starExtension G).src e = none := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
  rfl

/-- The virtual spokes produce the specified loads on the old vertices. -/
theorem spokeVertexLoad_virtualSpokes [Fintype V] {R : Type*} [AddCommMonoid R]
    (w : E → R) (m : V → R) :
    spokeVertexLoad (starExtension G) virtualSpokes (starWeight w m) = starLoad m := by
  classical
  funext z
  simp only [spokeVertexLoad, virtualSpokes, Finset.sum_filter, Finset.sum_map,
    virtualSpokeEmbedding_apply, starExtension_dst_spoke, starWeight_spoke]
  cases z with
  | none => simp
  | some x => simp

private theorem starLoad_zeroOutside {R : Type*} [Zero R] (m : V → R) (x : Option V)
    (hx : x ∉ Set.range (starEmbedding G).vertex) : starLoad m x = 0 := by
  cases x with
  | none => rfl
  | some y => exact (hx ⟨y, rfl⟩).elim

/-- Extending by an isolated and unloaded root preserves the denominator. -/
theorem rho_oldStarLabels [Fintype V] [DecidableEq V] (L : Finset E) (w : E → ℝ) (virtualWeights m : V → ℝ) :
    rho (starExtension G) (oldStarLabels G L) (starWeight w virtualWeights) (starLoad m) = rho G L w m := by
  exact (starEmbedding G).rho_map L (fun _ => rfl) (fun _ => rfl) (starLoad_zeroOutside G m)

/-- Extending by an isolated and unloaded root preserves the numerator. -/
theorem S_oldStarLabels [Fintype V] [DecidableEq V] (L : Finset E) (w : E → ℝ) (virtualWeights m : V → ℝ) (x y : V) :
    S (starExtension G) (oldStarLabels G L) (starWeight w virtualWeights) (starLoad m) (some x) (some y) =
      S G L w m x y := by
  exact (starEmbedding G).S_map L (fun _ => rfl) (fun _ => rfl) (starLoad_zeroOutside G m) x y

/-- The loaded denominator is the partition function of the extended network. -/
theorem massOn_oldStarLabels_union_spokes_eq_rho [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) :
    massOn (starExtension G) (starWeight w m) (oldStarLabels G L ∪ virtualSpokes) (fun _ => True) =
      rho G L w m := by
  calc
    _ = rho (starExtension G) (oldStarLabels G L) (starWeight w m)
        (spokeVertexLoad (starExtension G) virtualSpokes (starWeight w m)) := by
      convert massOn_union_spokes_eq_rho (starExtension G) (root := none)
        (fun _ he => oldStarLabels_avoid_root G he) (fun _ he => virtualSpokes_source G he) _ using 1
      congr 1
      ext e
      simp only [Finset.mem_union]
    _ = _ := by rw [spokeVertexLoad_virtualSpokes, rho_oldStarLabels]

/-- The loaded numerator is the extended forest mass in which the old vertices
connect without touching the root. -/
theorem massOn_oldStarLabels_union_spokes_eq_S [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x y : V) :
    massOn (starExtension G) (starWeight w m) (oldStarLabels G L ∪ virtualSpokes)
      (fun F => Conn (starExtension G) F (some x) (some y) ∧
        ¬ Conn (starExtension G) F (some x) none) = S G L w m x y := by
  calc
    _ = S (starExtension G) (oldStarLabels G L) (starWeight w m)
        (spokeVertexLoad (starExtension G) virtualSpokes (starWeight w m)) (some x) (some y) := by
      convert massOn_union_spokes_conn_avoid_root_eq_S (starExtension G) (root := none)
        (fun _ he => oldStarLabels_avoid_root G he) (fun _ he => virtualSpokes_source G he)
        (by simp : (some x : Option V) ≠ none) (starWeight w m) using 1
      congr 1
      ext e
      simp only [Finset.mem_union]
    _ = _ := by rw [spokeVertexLoad_virtualSpokes, S_oldStarLabels]

end ForestCorrelations

end
