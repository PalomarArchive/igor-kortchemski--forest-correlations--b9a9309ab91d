module

public import ForestCorrelations.Terminal.Forward
public import ForestCorrelations.Terminal.Induction
public import ForestCorrelations.Terminal.GlueAdditivity

public section

namespace ForestCorrelations

open TerminalInduction

universe u v

private theorem zeroDirectWeights_congr {V E : Type*} (G : Network V E)
    (w z : E → ℝ) (T : Finset V)
    (h : ∀ e, G.src e ∉ T ∨ G.dst e ∉ T → w e = z e) :
    zeroDirectWeights G w T = zeroDirectWeights G z T := by
  classical
  funext e
  by_cases hs : G.src e ∈ T
  · by_cases hd : G.dst e ∈ T
    · simp [zeroDirectWeights, hs, hd]
    · simpa [zeroDirectWeights, hd] using h e (Or.inr hd)
  · simpa [zeroDirectWeights, hs] using h e (Or.inl hs)

private theorem nStable : NExcessStableUnderTerminalWeights.{u,v} := by
  intro V E _ G w z T a b c ha hb hc hn h
  rw [← N_zeroDirectWeights_eq G w ha hb hc hn, ← N_zeroDirectWeights_eq G z ha hb hc hn,
    zeroDirectWeights_congr G w z T h]

private theorem pStable : PExcessStableUnderTerminalWeights.{u,v} := by
  intro V E _ G w z T a b c d ha hb hc hd hn h
  rw [← P_zeroDirectWeights_eq G w ha hb hc hd hn, ← P_zeroDirectWeights_eq G z ha hb hc hd hn,
    zeroDirectWeights_congr G w z T h]

private theorem nCorrection : NSpokeCorrection.{u,v} := by
  intro V E _ _ G g _ w hw T a b c ha hb hc hn hinc hout
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using hn
  simpa only [spokePairDelta] using
    spokePairDelta_triple_nonneg_of_spoke G g w hw
      (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩) hinc hout
      (fun h => hab (congrArg Subtype.val h).symm)
      (fun h => hac (congrArg Subtype.val h).symm)
      (fun h => hbc (congrArg Subtype.val h))

private theorem pCorrection : PSpokeCorrection.{u,v} := by
  intro V E _ _ G g _ w hw T a b c d ha hb hc hd hn hinc hout
  obtain ⟨hab, hac, had, _, _, hcd⟩ :
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by simpa [and_assoc] using hn
  simpa only [spokePairDelta] using
    spokePairDelta_twoPair_nonpos_of_spoke G g w hw
      (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩) (d := ⟨d,hd⟩) hinc hout
      (fun h => hab (congrArg Subtype.val h).symm)
      (fun h => hac (congrArg Subtype.val h).symm)
      (fun h => had (congrArg Subtype.val h).symm)
      (fun h => hcd (congrArg Subtype.val h))

private theorem weakTerminalBounds : WeakTerminalBounds.{u,v} :=
  terminalBounds_weak_of_induction nStable pStable nCorrection pCorrection

/-- Weak signs and the exact strictness criteria for the two terminal excesses. -/
theorem terminalBoundsMain : TerminalBounds.{u,v} := by
  classical
  intro V E _ _ G w hw T
  obtain ⟨hnweak, hpweak⟩ := weakTerminalBounds G w hw T
  let z := zeroDirectWeights G w T
  have hz : ∀ e, 0 ≤ z e := zeroDirectWeights_nonneg G w T hw
  have hinter : Components.NoPositiveInterterminal G z T := by
    intro e hpos ⟨hs,hd⟩
    change 0 < zeroDirectWeights G w T e at hpos
    rw [zeroDirectWeights_at_direct G w T hs hd] at hpos
    exact (lt_irrefl _ hpos)
  constructor
  · intro a ha b hb c hc hn
    refine ⟨hnweak a ha b hb c hc hn, ?_, N_pos_of_terminal_witness G weakTerminalBounds ha hb hc hn hw⟩
    intro hpos
    have hposz : 0 < N G z T a b c := by
      change 0 < N G (zeroDirectWeights G w T) T a b c
      rwa [N_zeroDirectWeights_eq G w ha hb hc hn]
    exact (witness_zeroDirectWeights G w T ∅ _).mp
      (Components.witness_of_N_pos_of_additivity hn ha hb hc hz hinter hposz
        (Components.normalizedN_eq_sum_pieceWeight G z hn ha hb hc hz hinter))
  · intro a ha b hb c hc d hd hn
    refine ⟨hpweak a ha b hb c hc d hd hn, ?_, P_pos_of_terminal_witness G weakTerminalBounds ha hb hc hd hn hw⟩
    intro hpos
    have hposz : 0 < P G z T a b c d := by
      change 0 < P G (zeroDirectWeights G w T) T a b c d
      rwa [P_zeroDirectWeights_eq G w ha hb hc hd hn]
    exact (witness_zeroDirectWeights G w T ∅ _).mp
      (Components.witness_of_P_pos_of_additivity hn ha hb hc hd hz hinter hposz
        (Components.normalizedP_eq_sum_pieceWeight G z hn ha hb hc hd hz hinter))

end ForestCorrelations
