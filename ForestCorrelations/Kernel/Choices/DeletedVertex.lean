module

public import ForestCorrelations.Kernel.Choices.VertexRemoval
import Mathlib.Data.Fintype.Card

/-!
# The strictly smaller vertex type in the removal recurrence

The fixed-ambient recurrence retains an isolated and unloaded pivot. The
following embedding comparison removes that vertex from the type as well.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- Vertices of the deleted network. -/
abbrev DeletedVertex (x : V) := {y : V // y ≠ x}

/-- Labels whose two endpoints survive deletion. -/
abbrev DeletedLabel (x : V) := {e : E // G.src e ≠ x ∧ G.dst e ≠ x}

/-- Delete a vertex, retaining every label with both endpoints outside it. -/
def deletedVertexNetwork (x : V) : Network (DeletedVertex x) (DeletedLabel G x) where
  src e := ⟨G.src e.val, e.property.1⟩
  dst e := ⟨G.dst e.val, e.property.2⟩
  loopless e := fun h => G.loopless e.val (congrArg Subtype.val h)

/-- The smaller network embeds in the original network by the subtype maps. -/
def deletedVertexEmbedding (x : V) : NetworkEmbedding (deletedVertexNetwork G x) G where
  vertex := Function.Embedding.subtype _
  label := Function.Embedding.subtype _
  source _ := rfl
  target _ := rfl

/-- The labels available in the deleted network. -/
def deletedVertexLabelSet (L : Finset E) (x : V) : Finset (DeletedLabel G x) :=
  L.subtype (fun e => G.src e ≠ x ∧ G.dst e ≠ x)

@[simp] theorem deletedVertexLabelSet_map (L : Finset E) (x : V) :
    (deletedVertexLabelSet G L x).map (deletedVertexEmbedding G x).label =
      vertexDeletionLabels G L x := Finset.subtype_map _

/-- A deleted network has strictly fewer vertices. -/
theorem deletedVertex_card_lt [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card (DeletedVertex x) < Fintype.card V :=
  Fintype.card_subtype_lt (x := x) (by simp : ¬ x ≠ x)

private theorem removalLoad_zero_outside_deleted_range (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (x z : V) (hz : z ∉ Set.range (deletedVertexEmbedding G x).vertex) :
    vertexRemovalLoad G L w m x z = 0 := by
  have heq : z = x := by
    by_contra! h
    exact hz ⟨⟨z, h⟩, rfl⟩
  subst z
  exact vertexRemovalLoad_eq_zero G L w m x

/-- Omitting the isolated zero-load pivot from the whole vertex type preserves
both the relevant numerator and its denominator. -/
theorem forestKernel_deletedVertex_eq [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x : V) (u v : DeletedVertex x) :
    forestKernel (deletedVertexNetwork G x) (deletedVertexLabelSet G L x)
        (fun e => w e.val) (fun z => vertexRemovalLoad G L w m x z.val) u v =
      forestKernel G (vertexDeletionLabels G L x) w (vertexRemovalLoad G L w m x) u.val v.val := by
  classical
  let embed := deletedVertexEmbedding G x
  have hS := embed.S_map (deletedVertexLabelSet G L x) (w := fun e => w e.val) (w' := w)
    (m := fun z => vertexRemovalLoad G L w m x z.val) (m' := vertexRemovalLoad G L w m x)
    (fun _ => rfl) (fun _ => rfl) (removalLoad_zero_outside_deleted_range G L w m x) u v
  have hρ := embed.rho_map (deletedVertexLabelSet G L x) (w := fun e => w e.val) (w' := w)
    (m := fun z => vertexRemovalLoad G L w m x z.val) (m' := vertexRemovalLoad G L w m x)
    (fun _ => rfl) (fun _ => rfl) (removalLoad_zero_outside_deleted_range G L w m x)
  dsimp only [embed] at hS hρ
  rw [deletedVertexLabelSet_map] at hS hρ
  unfold forestKernel
  exact congrArg₂ (· / ·) hS.symm hρ.symm

/-- The normalized response recurrence with an actual smaller vertex type. -/
theorem forestKernel_vertexRemoval_subtype [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) {x y : V} (hy : y ≠ x)
    (outwards : ∀ e ∈ L, G.dst e ≠ x) (hw : ∀ e, 0 ≤ w e) (hm : ∀ z, 0 ≤ m z) :
    forestKernel G L w m x y = forestKernel G L w m x x *
      ∑ e ∈ (vertexOutgoingLabels G L x).attach, w e.val *
        forestKernel (deletedVertexNetwork G x) (deletedVertexLabelSet G L x)
          (fun f => w f.val) (fun z => vertexRemovalLoad G L w m x z.val)
          ⟨G.dst e.val, vertexOutgoingLabel_dst_ne G e.property⟩ ⟨y, hy⟩ := by
  classical
  rw [forestKernel_vertexRemoval G L w m hy outwards hw hm]
  congr 1
  rw [← Finset.sum_attach (vertexOutgoingLabels G L x)]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  exact (forestKernel_deletedVertex_eq G L w m x
    ⟨G.dst e.val, vertexOutgoingLabel_dst_ne G e.property⟩ ⟨y, hy⟩).symm

end ForestCorrelations

end
