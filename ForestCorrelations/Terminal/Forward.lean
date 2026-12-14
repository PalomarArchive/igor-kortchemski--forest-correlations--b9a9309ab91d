module

public import ForestCorrelations.Terminal.SpokeStrict
public import ForestCorrelations.Terminal.SpokeNormalize

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v

/-- Weak triple and two-pair signs for every finite terminal set. -/
def WeakTerminalBounds : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ T : Finset V,
    (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, [a,b,c].Nodup → 0 ≤ N G w T a b c) ∧
    (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, [a,b,c,d].Nodup → 0 ≤ P G w T a b c d)

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
variable (G : Network V E)

omit [Fintype V] [Fintype E] in
private theorem nodup_contract_terminals {T : Finset V} {g : E} {xs : List V}
    (hg : G.src g ∉ T ∨ G.dst g ∉ T) (hxs : ∀ i ∈ xs, i ∈ T) (hn : xs.Nodup) :
    (xs.map (contractVertex G g)).Nodup :=
  hn.map_on (fun _ hx _ hy he => contractVertex_injOn G g hg (hxs _ hx) (hxs _ hy) he)

/-- A positive-component witness gives strictness in the triple bound. -/
theorem N_pos_of_terminal_witness (hweak : WeakTerminalBounds.{u,v})
    {w : E → ℝ} {T : Finset V} {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hn : [a,b,c].Nodup) (hw : ∀ e, 0 ≤ w e)
    (hwit : Witness G w T ∅ {a,b,c}) : 0 < N G w T a b c := by
  classical
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using hn
  have hUT : ({a,b,c} : Finset V) ⊆ T := by
    rintro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  let a' : T := ⟨a, ha⟩
  let b' : T := ⟨b, hb⟩
  let c' : T := ⟨c, hc⟩
  obtain ⟨g, hinc, hout, hpos, hother⟩ :=
    terminalWitness_normalizedSpoke G (a := a') hUT (by simp [a']) w hw hwit
  let _ : Fintype (ContractVertex G g) := Fintype.ofFinite _
  have hB := hother b' (by simp [a', b', Ne.symm hab])
  have hC := hother c' (by simp [a', c', Ne.symm hac])
  have hcor := spokePairDelta_triple_pos_of_spoke G g w hw
    (a := a') (b := b') (c := c') hinc hout
    (fun h => hab (congrArg Subtype.val h).symm)
    (fun h => hac (congrArg Subtype.val h).symm)
    (fun h => hbc (congrArg Subtype.val h)) hB hC
  have hw₀ : ∀ e, 0 ≤ Function.update w g 0 e := by
    intro e
    by_cases h : e = g <;> simp [h, hw]
  have h₀ := (hweak G (Function.update w g 0) hw₀ T).1 a ha b hb c hc hn
  let q := contractVertex G g
  have hn' : [q a,q b,q c].Nodup :=
    nodup_contract_terminals G hout (fun i hi => hUT (by simpa using hi)) hn
  have h₁ := (hweak (contract G g) (fun e => w e.val) (fun e => hw e.val) (T.image q)).1
    (q a) (Finset.mem_image_of_mem q ha) (q b) (Finset.mem_image_of_mem q hb)
    (q c) (Finset.mem_image_of_mem q hc) hn'
  exact N_pos_of_spoke_correction G g w hw ha hb hc hout hpos h₀ h₁ (by simpa only [spokePairDelta] using hcor)

/-- A positive-component witness gives strictness in the two-pair bound. -/
theorem P_pos_of_terminal_witness (hweak : WeakTerminalBounds.{u,v})
    {w : E → ℝ} {T : Finset V} {a b c d : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hd : d ∈ T) (hn : [a,b,c,d].Nodup) (hw : ∀ e, 0 ≤ w e)
    (hwit : Witness G w T ∅ {a,b,c,d}) : 0 < P G w T a b c d := by
  classical
  obtain ⟨hab, hac, had, _, _, hcd⟩ :
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by simpa [and_assoc] using hn
  have hUT : ({a,b,c,d} : Finset V) ⊆ T := by
    rintro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  let a' : T := ⟨a, ha⟩
  let b' : T := ⟨b, hb⟩
  let c' : T := ⟨c, hc⟩
  let d' : T := ⟨d, hd⟩
  obtain ⟨g, hinc, hout, hpos, hother⟩ :=
    terminalWitness_normalizedSpoke G (a := a') hUT (by simp [a']) w hw hwit
  let _ : Fintype (ContractVertex G g) := Fintype.ofFinite _
  have hB := hother b' (by simp [a', b', Ne.symm hab])
  have hC := hother c' (by simp [a', c', Ne.symm hac])
  have hD := hother d' (by simp [a', d', Ne.symm had])
  have hcor := spokePairDelta_twoPair_neg_of_spoke G g w hw
    (a := a') (b := b') (c := c') (d := d') hinc hout
    (fun h => hab (congrArg Subtype.val h).symm)
    (fun h => hac (congrArg Subtype.val h).symm)
    (fun h => had (congrArg Subtype.val h).symm)
    (fun h => hcd (congrArg Subtype.val h)) hB hC hD
  have hw₀ : ∀ e, 0 ≤ Function.update w g 0 e := by
    intro e
    by_cases h : e = g <;> simp [h, hw]
  have h₀ := (hweak G (Function.update w g 0) hw₀ T).2 a ha b hb c hc d hd hn
  let q := contractVertex G g
  have hn' : [q a,q b,q c,q d].Nodup :=
    nodup_contract_terminals G hout (fun i hi => hUT (by simpa using hi)) hn
  have h₁ := (hweak (contract G g) (fun e => w e.val) (fun e => hw e.val) (T.image q)).2
    (q a) (Finset.mem_image_of_mem q ha) (q b) (Finset.mem_image_of_mem q hb)
    (q c) (Finset.mem_image_of_mem q hc) (q d) (Finset.mem_image_of_mem q hd) hn'
  exact P_pos_of_spoke_correction G g w hw ha hb hc hd hout hpos h₀ h₁ (by simpa only [spokePairDelta] using hcor)

end ForestCorrelations
