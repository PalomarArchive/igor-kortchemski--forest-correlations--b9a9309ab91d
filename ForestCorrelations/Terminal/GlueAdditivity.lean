module

public import ForestCorrelations.Terminal.ComponentAdditivity
public import ForestCorrelations.Terminal.GlueMass

/-!
# Normalized terminal additivity on restricted label sets

The exact gluing formulas are for `massOn`, while the terminal theorems use
`W` on weights restricted to an available label set. This bridge identifies
the sector events and their positive normalizers.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations.Components

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

/-- The restricted block mass is the available-label mass of the exact trace. -/
theorem W_restrictWeight_eq_massOn_blockTrace (L : Finset E) (T A B : Finset V) :
    W G (restrictWeight w L) T A B = massOn G w L (Glue.BlockTrace G T A B) := by
  unfold W Glue.BlockTrace
  exact mass_restrictWeight_eq_massOn G w L _

/-- The separated sector is the discrete terminal trace. -/
theorem W_restrictWeight_eq_massOn_disconnected (L : Finset E) (T : Finset V) :
    W G (restrictWeight w L) T ∅ ∅ = massOn G w L (Glue.DisconnectedTrace G T) := by
  rw [W_restrictWeight_eq_massOn_blockTrace]
  congr 1
  funext F
  exact propext (Glue.disconnectedTrace_iff G T F).symm

/-- The one-pair sector treats all other terminals as singletons. -/
theorem W_restrictWeight_eq_massOn_singlePair (L : Finset E) (T : Finset V) (a b : V) :
    W G (restrictWeight w L) T {a,b} ∅ = massOn G w L (Glue.SinglePairTrace G T a b) := by
  rw [W_restrictWeight_eq_massOn_blockTrace]
  congr 1
  funext F
  exact propext (Glue.singlePairTrace_iff G T a b F).symm

/-- The triple sector treats all other terminals as singletons. -/
theorem W_restrictWeight_eq_massOn_triple (L : Finset E) (T : Finset V) (a b c : V) :
    W G (restrictWeight w L) T {a,b,c} ∅ = massOn G w L (Glue.TripleTrace G T a b c) :=
  W_restrictWeight_eq_massOn_blockTrace G w L T {a,b,c} ∅

/-- The two-pair sector treats all other terminals as singletons. -/
theorem W_restrictWeight_eq_massOn_twoPair (L : Finset E) (T : Finset V) (a b c d : V) :
    W G (restrictWeight w L) T {a,b} {c,d} = massOn G w L (Glue.TwoPairTrace G T a b c d) :=
  W_restrictWeight_eq_massOn_blockTrace G w L T {a,b} {c,d}

/-- The empty forest gives a positive separated mass on every label set. -/
theorem massOn_disconnected_pos (L : Finset E) (T : Finset V) (hw : ∀ e, 0 ≤ w e) :
    0 < massOn G w L (Glue.DisconnectedTrace G T) := by
  rw [← W_restrictWeight_eq_massOn_disconnected G w L T]
  exact separated_mass_pos G (restrictWeight w L) T (restrictWeight_nonneg hw L)

private theorem normalizedN_restrictWeight_eq_sectors (L : Finset E) (T : Finset V) (a b c : V) :
    normalizedN G (restrictWeight w L) T a b c =
      normalizedTriple (massOn G w L (Glue.DisconnectedTrace G T))
        (massOn G w L (Glue.SinglePairTrace G T a b))
        (massOn G w L (Glue.SinglePairTrace G T a c))
        (massOn G w L (Glue.SinglePairTrace G T b c))
        (massOn G w L (Glue.TripleTrace G T a b c)) := by
  unfold normalizedN N normalizedTriple
  simp only [W_restrictWeight_eq_massOn_disconnected, W_restrictWeight_eq_massOn_singlePair,
    W_restrictWeight_eq_massOn_triple]

private theorem normalizedP_restrictWeight_eq_sectors (L : Finset E) (T : Finset V) (a b c d : V) :
    normalizedP G (restrictWeight w L) T a b c d =
      normalizedTwoPairs (massOn G w L (Glue.DisconnectedTrace G T))
        (massOn G w L (Glue.SinglePairTrace G T a b))
        (massOn G w L (Glue.SinglePairTrace G T c d))
        (massOn G w L (Glue.TwoPairTrace G T a b c d)) := by
  unfold normalizedP P normalizedTwoPairs
  simp only [W_restrictWeight_eq_massOn_disconnected, W_restrictWeight_eq_massOn_singlePair,
    W_restrictWeight_eq_massOn_twoPair]

/-- The normalized triple excess is additive under binary gluing along the
common terminals, using total weights restricted to each label set. -/
theorem normalizedN_restrictWeight_union {T : Finset V} {L₁ L₂ : Finset E} {a b c : V}
    (hw : ∀ e, 0 ≤ w e) (hdisj : Disjoint L₁ L₂) (hshared : Glue.SharedEndpointsIn G T L₁ L₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hdist : [a,b,c].Nodup) :
    normalizedN G (restrictWeight w (L₁ ∪ L₂)) T a b c =
      normalizedN G (restrictWeight w L₁) T a b c + normalizedN G (restrictWeight w L₂) T a b c := by
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using hdist
  have htriple := Glue.massOn_triple_union G w hdisj hshared ha hb hc hdist
  dsimp only at htriple
  simp only [normalizedN_restrictWeight_eq_sectors]
  rw [Glue.massOn_disconnected_union G w hdisj hshared,
    Glue.massOn_singlePair_union G w hdisj hshared ha hb hab,
    Glue.massOn_singlePair_union G w hdisj hshared ha hc hac,
    Glue.massOn_singlePair_union G w hdisj hshared hb hc hbc,
    htriple]
  exact normalizedTriple_glue (massOn_disconnected_pos G w L₁ T hw).ne'
    (massOn_disconnected_pos G w L₂ T hw).ne'

/-- The normalized two-pair excess is additive under binary gluing along the
common terminals. -/
theorem normalizedP_restrictWeight_union {T : Finset V} {L₁ L₂ : Finset E} {a b c d : V}
    (hw : ∀ e, 0 ≤ w e) (hdisj : Disjoint L₁ L₂) (hshared : Glue.SharedEndpointsIn G T L₁ L₂)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hdist : [a,b,c,d].Nodup) :
    normalizedP G (restrictWeight w (L₁ ∪ L₂)) T a b c d =
      normalizedP G (restrictWeight w L₁) T a b c d + normalizedP G (restrictWeight w L₂) T a b c d := by
  have hab : a ≠ b := by rintro rfl; simp at hdist
  have hcd : c ≠ d := by rintro rfl; simp at hdist
  have htwoPair := Glue.massOn_twoPair_union G w hdisj hshared ha hb hc hd hdist
  dsimp only at htwoPair
  simp only [normalizedP_restrictWeight_eq_sectors]
  rw [Glue.massOn_disconnected_union G w hdisj hshared,
    Glue.massOn_singlePair_union G w hdisj hshared ha hb hab,
    Glue.massOn_singlePair_union G w hdisj hshared hc hd hcd,
    htwoPair]
  exact normalizedTwoPairs_glue (massOn_disconnected_pos G w L₁ T hw).ne'
    (massOn_disconnected_pos G w L₂ T hw).ne'

/-- The normalized triple excess is the sum of the normalized excesses of the
positive interior pieces when there are no positive interterminal labels. -/
theorem normalizedN_eq_sum_pieceWeight [Fintype V] {T : Finset V} {a b c : V}
    (habc : [a,b,c].Nodup) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hw : ∀ e, 0 ≤ w e) (hinter : NoPositiveInterterminal G w T) :
    normalizedN G w T a b c =
      ∑ C : Component G (positiveLabels G w T), normalizedN G (pieceWeight G w T C) T a b c :=
  normalizedN_eq_sum_pieceWeight_of_binary G w T a b c hw hinter
    (fun _ _ hdisj hs => normalizedN_restrictWeight_union G w hw hdisj hs ha hb hc habc)

/-- The normalized two-pair excess is the sum of the normalized excesses of
the positive interior pieces. -/
theorem normalizedP_eq_sum_pieceWeight [Fintype V] {T : Finset V} {a b c d : V}
    (habcd : [a,b,c,d].Nodup) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hw : ∀ e, 0 ≤ w e) (hinter : NoPositiveInterterminal G w T) :
    normalizedP G w T a b c d =
      ∑ C : Component G (positiveLabels G w T), normalizedP G (pieceWeight G w T C) T a b c d :=
  normalizedP_eq_sum_pieceWeight_of_binary G w T a b c d hw hinter
    (fun _ _ hdisj hs => normalizedP_restrictWeight_union G w hw hdisj hs ha hb hc hd habcd)

end ForestCorrelations.Components

end
