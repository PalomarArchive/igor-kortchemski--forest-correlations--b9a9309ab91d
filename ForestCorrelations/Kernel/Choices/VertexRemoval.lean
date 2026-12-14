module

public import ForestCorrelations.Kernel.Choices.StarExtension
public import ForestCorrelations.Kernel.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Vertex-removal recurrence for the normalized connection kernel

The temporary root realizes arbitrary vertex loads as virtual spoke weights.
To count forests in which the first endpoint avoids that root, remove the
first endpoint from the old labels and treat its incident labels as a second
family of spokes. The remaining graph is kept on the ambient vertex type,
with the removed vertex isolated and unloaded.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- Available labels avoiding a specified vertex. -/
def vertexDeletionLabels (L : Finset E) (x : V) : Finset E :=
  L.filter (fun e => G.src e ≠ x ∧ G.dst e ≠ x)

/-- Available labels oriented out of a specified vertex. -/
def vertexOutgoingLabels (L : Finset E) (x : V) : Finset E :=
  L.filter (fun e => G.src e = x)

/-- An outgoing label's other endpoint survives removal of the source. -/
theorem vertexOutgoingLabel_dst_ne {L : Finset E} {x : V} {e : E}
    (he : e ∈ vertexOutgoingLabels G L x) : G.dst e ≠ x :=
  fun h => G.loopless e ((Finset.mem_filter.mp he).2.trans h.symm)

/-- Keep each remaining load and add the weights of the labels from the
removed vertex. The removed vertex has load zero if the old labels are
oriented outwards at that vertex. -/
def vertexRemovalLoad (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x z : V) : ℝ :=
  spokeVertexLoad G (vertexOutgoingLabels G L x) w z + if z = x then 0 else m z

/-- The removed vertex acquires no load because loop labels are excluded. -/
theorem vertexRemovalLoad_eq_zero (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x : V) :
    vertexRemovalLoad G L w m x x = 0 := by
  classical
  simp only [vertexRemovalLoad, ite_true, add_zero, spokeVertexLoad]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨hl, hd⟩ := Finset.mem_filter.mp he
  have hs := (Finset.mem_filter.mp hl).2
  exact (G.loopless e (hs.trans hd.symm)).elim

/-- The load after removal is zero at the pivot, and is the old load plus
incoming weight from the pivot everywhere else. -/
theorem vertexRemovalLoad_eq_ite (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x z : V) :
    vertexRemovalLoad G L w m x z = if z = x then 0 else
      m z + ∑ e ∈ (vertexOutgoingLabels G L x).filter (fun e => G.dst e = z), w e := by
  classical
  by_cases h : z = x
  · subst z
    simp only [ite_true, vertexRemovalLoad_eq_zero]
  · simp only [vertexRemovalLoad, spokeVertexLoad, h, ite_false, add_comm]

private def remainingVirtualSpokes [Fintype V] (x : V) : Finset (E ⊕ V) :=
  virtualSpokes.erase (Sum.inr x)

private def starLabelUnion (A B : Finset (E ⊕ V)) : Finset (E ⊕ V) :=
  @Union.union _ (@Finset.instUnion _ (fun x y => Classical.propDecidable (x = y))) A B

private def removalStarSpokes [Fintype V] (L : Finset E) (x : V) : Finset (E ⊕ V) :=
  starLabelUnion (oldStarLabels G (vertexOutgoingLabels G L x)) (remainingVirtualSpokes x)

private def removalStarLabels [Fintype V] (L : Finset E) (x : V) : Finset (E ⊕ V) :=
  starLabelUnion (oldStarLabels G (vertexDeletionLabels G L x)) (removalStarSpokes G L x)

private theorem spokeVertexLoad_union {W D : Type*} (H : Network W D) {A B : Finset D}
    (h : Disjoint A B) (w : D → ℝ) (x : W) :
    spokeVertexLoad H (A ∪ B) w x = spokeVertexLoad H A w x + spokeVertexLoad H B w x := by
  classical
  simp only [spokeVertexLoad, Finset.sum_filter]
  exact Finset.sum_union h

private theorem starLabels_delete_cross [Fintype V] (L : Finset E) (x : V)
    (outwards : ∀ e ∈ L, G.dst e ≠ x) :
    (oldStarLabels G L ∪ virtualSpokes) \ {Sum.inr x} =
      removalStarLabels G L x := by
  classical
  ext e
  cases e with
  | inl e =>
    have h : e ∈ L ↔ (e ∈ L ∧ G.src e ≠ x ∧ G.dst e ≠ x) ∨ e ∈ L ∧ G.src e = x := by
      constructor
      · intro he
        by_cases hx : G.src e = x
        · exact Or.inr ⟨he, hx⟩
        · exact Or.inl ⟨he, hx, outwards e he⟩
      · exact fun hz => hz.elim And.left And.left
    simpa [removalStarLabels, removalStarSpokes, starLabelUnion, remainingVirtualSpokes, oldStarLabels, virtualSpokes, vertexDeletionLabels, vertexOutgoingLabels, Finset.mem_map] using h
  | inr y =>
    simp [removalStarLabels, removalStarSpokes, starLabelUnion, remainingVirtualSpokes, oldStarLabels, virtualSpokes, vertexDeletionLabels, vertexOutgoingLabels, Finset.mem_map]

private theorem starLabels_delete_avoids [Fintype V] (L : Finset E) (x : V) :
    ∀ e ∈ oldStarLabels G (vertexDeletionLabels G L x),
      (starExtension G).src e ≠ some x ∧ (starExtension G).dst e ≠ some x := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
  have h := (Finset.mem_filter.mp hf).2
  exact ⟨fun hs => h.1 (Option.some_injective _ hs), fun hd => h.2 (Option.some_injective _ hd)⟩

private theorem starLabels_outgoing_of_vertex (L : Finset E) (x : V) :
    ∀ e ∈ oldStarLabels G (vertexOutgoingLabels G L x),
      (starExtension G).src e = some x ∧ (starExtension G).dst e ≠ none := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
  simp [(Finset.mem_filter.mp hf).2]

private theorem virtualSpokes_with_cross_erased [Fintype V] (x : V) :
    ∀ e ∈ remainingVirtualSpokes (E := E) x,
      (starExtension G).src e = none ∧ (starExtension G).dst e ≠ some x := by
  classical
  intro e he
  obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp he'
  exact ⟨rfl, fun h => hne (congrArg Sum.inr (Option.some_injective _ h))⟩

private theorem combinedStarLoad_eq_vertexRemovalLoad [Fintype V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x : V) :
    spokeVertexLoad (starExtension G)
      (removalStarSpokes G L x) (starWeight w m) =
        starLoad (vertexRemovalLoad G L w m x) := by
  classical
  let T := vertexOutgoingLabels G L x
  have hdisj : Disjoint (oldStarLabels G T) (remainingVirtualSpokes (E := E) x) := by
    refine Finset.disjoint_left.mpr fun e he hs => ?_
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨z, _, heq⟩ := Finset.mem_map.mp (Finset.mem_erase.mp hs).2
    change Sum.inr z = Sum.inl f at heq
    cases heq
  have eraseEq : remainingVirtualSpokes (E := E) x =
      (Finset.univ.erase x).map (virtualSpokeEmbedding (E := E)) :=
    (Finset.map_erase (virtualSpokeEmbedding (E := E)) Finset.univ x).symm
  funext z
  change spokeVertexLoad (starExtension G) (starLabelUnion (oldStarLabels G T) (remainingVirtualSpokes x))
    (starWeight w m) z = _
  have split := spokeVertexLoad_union (starExtension G) hdisj (starWeight w m) z
  change spokeVertexLoad (starExtension G) (starLabelUnion (oldStarLabels G T) (remainingVirtualSpokes x))
    (starWeight w m) z = _ at split
  rw [split, eraseEq]
  simp only [spokeVertexLoad, Finset.sum_filter, oldStarLabels, Finset.sum_map, starEmbedding_label,
    virtualSpokeEmbedding_apply, starExtension_dst_old, starExtension_dst_spoke,
    starWeight_old, starWeight_spoke]
  cases z with
  | none => simp
  | some y =>
    simp only [Option.some.injEq, starLoad_some, vertexRemovalLoad, spokeVertexLoad, Finset.sum_filter]
    congr 1
    by_cases h : y = x
    · subst y
      simp only [ite_true]
      exact Finset.sum_eq_zero fun z hz => ite_eq_right (Finset.mem_erase.mp hz).1
    · rw [ite_eq_right h]
      rw [Finset.sum_eq_single y]
      · simp
      · exact fun z _ hzy => ite_eq_right hzy
      · intro hn
        exact (hn (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).elim

private theorem S_eq_mass_vertexRemoved [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x y : V) (outwards : ∀ e ∈ L, G.dst e ≠ x) :
    S G L w m x y = massOn (starExtension G) (starWeight w m)
      (removalStarLabels G L x)
      (fun F => Conn (starExtension G) F (some y) (some x) ∧
        ¬ Conn (starExtension G) F (some x) none) := by
  classical
  rw [← massOn_oldStarLabels_union_spokes_eq_S]
  have swap : (fun F => Conn (starExtension G) F (some x) (some y) ∧
      ¬ Conn (starExtension G) F (some x) none) =
      (fun F => Conn (starExtension G) F (some y) (some x) ∧
        ¬ Conn (starExtension G) F (some x) none) := by
    funext F
    exact propext (and_congr ⟨conn_symm (starExtension G), conn_symm (starExtension G)⟩ Iff.rfl)
  rw [swap]
  have cross e (he : e ∈ ({Sum.inr x} : Finset (E ⊕ V))) : Link (starExtension G) e (some x) none := by
    obtain rfl := Finset.mem_singleton.mp he
    exact Or.inr ⟨rfl, rfl⟩
  refine (massOn_sdiff_of_separated (starExtension G) _ _ {Sum.inr x} _ cross).trans ?_
  congr 1
  convert starLabels_delete_cross G L x outwards using 1
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff]

/-- The diagonal numerator is the partition function after deleting the
vertex and adding its incident weights to the remaining loads. -/
theorem S_vertexRemoval_diagonal [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x : V) (outwards : ∀ e ∈ L, G.dst e ≠ x) :
    S G L w m x x = rho G (vertexDeletionLabels G L x) w (vertexRemovalLoad G L w m x) := by
  classical
  let H := starExtension G
  let D := oldStarLabels G (vertexDeletionLabels G L x)
  let A := oldStarLabels G (vertexOutgoingLabels G L x)
  let B : Finset (E ⊕ V) := remainingVirtualSpokes x
  let ν := starWeight w m
  rw [S_eq_mass_vertexRemoved G L w m x x outwards]
  calc
    _ = rho H D ν (spokeVertexLoad H (starLabelUnion A B) ν) := by
      rw [rho, forestPolynomial_diagonal]
      have count := massOn_separated_spoke_sources H (L := D) (T₁ := A) (T₂ := B)
        (a := some x) (b := none) (x := some x) (by simp)
        (fun _ he => starLabels_delete_avoids G L x _ he)
        (fun _ he => oldStarLabels_avoid_root G he)
        (fun _ he => starLabels_outgoing_of_vertex G L x _ he)
        (fun _ he => virtualSpokes_with_cross_erased G x _ he) ν
      have hcount : massOn H ν (starLabelUnion D (starLabelUnion A B)) _ = _ := count
      simpa only [ite_true, componentLoad_spokeVertexLoad, removalStarLabels, removalStarSpokes, starLabelUnion] using hcount
    _ = _ := by
      rw [show spokeVertexLoad H (starLabelUnion A B) ν = starLoad (vertexRemovalLoad G L w m x) from
        combinedStarLoad_eq_vertexRemovalLoad G L w m x]
      exact rho_oldStarLabels G _ w m _

/-- The off-diagonal numerator is the sum of the corresponding smaller
numerators, weighted by the labels from the removed vertex. -/
theorem S_vertexRemoval_off_diagonal [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) {x y : V} (hy : y ≠ x)
    (outwards : ∀ e ∈ L, G.dst e ≠ x) :
    S G L w m x y = ∑ e ∈ vertexOutgoingLabels G L x, w e *
      S G (vertexDeletionLabels G L x) w (vertexRemovalLoad G L w m x) (G.dst e) y := by
  classical
  let H := starExtension G
  let D := oldStarLabels G (vertexDeletionLabels G L x)
  let A := oldStarLabels G (vertexOutgoingLabels G L x)
  let B : Finset (E ⊕ V) := remainingVirtualSpokes x
  let ν := starWeight w m
  let m' := spokeVertexLoad H (starLabelUnion A B) ν
  rw [S_eq_mass_vertexRemoved G L w m x y outwards]
  calc
    _ = ∑ e ∈ A, ν e * S H D ν m' (H.dst e) (some y) := by
      have count := massOn_separated_spoke_sources_off_diagonal H (L := D) (T₁ := A) (T₂ := B)
        (a := some x) (b := none) (x := some y) (by simp) (by simpa using hy)
        (fun _ he => starLabels_delete_avoids G L x _ he)
        (fun _ he => oldStarLabels_avoid_root G he)
        (fun _ he => starLabels_outgoing_of_vertex G L x _ he)
        (fun _ he => virtualSpokes_with_cross_erased G x _ he) ν
      change massOn H ν (starLabelUnion D (starLabelUnion A B)) _ = _
      refine count.trans ?_
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      simp only [S, Finset.sum_filter, componentProductWithout,
        show m' = spokeVertexLoad H (starLabelUnion A B) ν from rfl, componentLoad_spokeVertexLoad, starLabelUnion]
      apply Finset.sum_congr rfl
      intro F _
      by_cases h : Conn H F (H.dst e) (some y)
      · rw [(componentOf_eq_iff H F).mpr h]
        simp [h]
      · simp [h]
    _ = _ := by
      have hload : m' = starLoad (vertexRemovalLoad G L w m x) :=
        combinedStarLoad_eq_vertexRemovalLoad G L w m x
      rw [hload]
      change (∑ e ∈ (vertexOutgoingLabels G L x).map (starEmbedding G).label, _ ) = _
      simp only [Finset.sum_map, starEmbedding_label, H, D, ν, starExtension_dst_old, starWeight_old, S_oldStarLabels]

/-- The incident weight update preserves nonnegativity. -/
theorem vertexRemovalLoad_nonneg (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x : V)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ z, 0 ≤ m z) (z : V) :
    0 ≤ vertexRemovalLoad G L w m x z := by
  unfold vertexRemovalLoad spokeVertexLoad
  exact add_nonneg (Finset.sum_nonneg fun e _ => hw e) (by split <;> simp [hm])

/-- The normalized kernel obeys the off-diagonal vertex-removal recurrence.
The smaller edge set contains exactly the labels avoiding the removed
vertex, which remains isolated with load zero in the ambient type. -/
theorem forestKernel_vertexRemoval [Fintype V] [DecidableEq V]
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) {x y : V} (hy : y ≠ x)
    (outwards : ∀ e ∈ L, G.dst e ≠ x) (hw : ∀ e, 0 ≤ w e) (hm : ∀ z, 0 ≤ m z) :
    forestKernel G L w m x y = forestKernel G L w m x x *
      ∑ e ∈ vertexOutgoingLabels G L x, w e *
        forestKernel G (vertexDeletionLabels G L x) w (vertexRemovalLoad G L w m x) (G.dst e) y := by
  classical
  let d := rho G (vertexDeletionLabels G L x) w (vertexRemovalLoad G L w m x)
  let z := rho G L w m
  have hd : d ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_rho G _ _ _ hw
    (vertexRemovalLoad_nonneg G L w m x hw hm))).ne'
  have hz : z ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_rho G _ _ _ hw hm)).ne'
  unfold forestKernel
  rw [S_vertexRemoval_off_diagonal G L w m hy outwards, S_vertexRemoval_diagonal G L w m x outwards]
  let n (e : E) := S G (vertexDeletionLabels G L x) w (vertexRemovalLoad G L w m x) (G.dst e) y
  change (∑ e ∈ vertexOutgoingLabels G L x, w e * n e) / z = d / z *
    ∑ e ∈ vertexOutgoingLabels G L x, w e * (n e / d)
  have hsum : (∑ e ∈ vertexOutgoingLabels G L x, w e * (n e / d)) =
      (∑ e ∈ vertexOutgoingLabels G L x, w e * n e) / d := by
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [hsum]
  field_simp

end ForestCorrelations

end
