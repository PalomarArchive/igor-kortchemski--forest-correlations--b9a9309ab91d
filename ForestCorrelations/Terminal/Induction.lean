module

public import ForestCorrelations.Terminal.SpokeStrict
public import ForestCorrelations.Terminal.Isolated
import Mathlib.Tactic.Positivity

/-!
# Interior-vertex induction for the weak terminal bounds

The restoration argument is normalized by the all-separated mass.  The two
correction signs needed for a spoke are parameters of the main theorem: they
are the response-matrix inputs to the induction, rather than assertions proved
here.
-/

public section

namespace ForestCorrelations
namespace TerminalInduction

open scoped Classical

universe u v

private theorem update_zero_nonneg' {E : Type v} (w : E → ℝ) (g : E)
    (hw : ∀ e, 0 ≤ w e) : ∀ e, 0 ≤ Function.update w g 0 e := by
  intro e
  by_cases h : e = g
  · subst e
    simp
  · simp [Function.update_of_ne h, hw e]

/-- Restore a finite set of labels one at a time from their zero-weight
model.  This is deliberately independent of graphs and terminal masses. -/
theorem restore_from_zero {E : Type v}
    (Q : (E → ℝ) → Prop) (S : Finset E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hzero : Q (fun e => if e ∈ S then 0 else w e))
    (hrestore : ∀ (q : E → ℝ) (g : E), g ∈ S → (∀ e, 0 ≤ q e) →
      Q (Function.update q g 0) → Q q) : Q w := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
      simpa using hzero
  | @insert g S hg ih =>
      apply hrestore w g (Finset.mem_insert_self _ _) hw
      apply ih (w := Function.update w g 0) (update_zero_nonneg' w g hw)
      · have heq : (fun e => if e ∈ insert g S then (0 : ℝ) else w e) =
            (fun e => if e ∈ S then 0 else Function.update w g 0 e) := by
          funext e
          by_cases heg : e = g
          · subst e
            simp [hg]
          · by_cases heS : e ∈ S <;> simp [heg, heS]
        rw [← heq]
        exact hzero
      · intro q f hf
        exact hrestore q f (Finset.mem_insert_of_mem hf)

private noncomputable def nRatio {V : Type u} {E : Type v} [Fintype E]
    (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c : V) : ℝ :=
  N G w T a b c / W G w T ∅ ∅

private noncomputable def pRatio {V : Type u} {E : Type v} [Fintype E]
    (G : Network V E) (w : E → ℝ) (T : Finset V) (a b c d : V) : ℝ :=
  P G w T a b c d / W G w T ∅ ∅

private theorem pair_subset {V : Type u} {T : Finset V} {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) : ({a, b} : Finset V) ⊆ T :=
  Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)

private theorem n_update_terminal {V : Type u} {E : Type v} [Fintype E]
    (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T : Finset V) (a b c : V) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hg : G.src g ∉ T ∨ G.dst g ∉ T) (t : ℝ) :
    N G (Function.update w g t) T a b c =
      tripleSpokeExcess
        (W G (Function.update w g 0) T ∅ ∅ + t * spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,b} ∅ + t * spokeContractW G g w T {a,b} ∅)
        (W G (Function.update w g 0) T {a,c} ∅ + t * spokeContractW G g w T {a,c} ∅)
        (W G (Function.update w g 0) T {b,c} ∅ + t * spokeContractW G g w T {b,c} ∅)
        (W G (Function.update w g 0) T {a,b,c} ∅ + t * spokeContractW G g w T {a,b,c} ∅) := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w T ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) hinj t
  have hab := W_update_contract G g w T {a,b} ∅ (pair_subset ha hb) (Finset.empty_subset _) hinj t
  have hac := W_update_contract G g w T {a,c} ∅ (pair_subset ha hc) (Finset.empty_subset _) hinj t
  have hbc := W_update_contract G g w T {b,c} ∅ (pair_subset hb hc) (Finset.empty_subset _) hinj t
  have ht := W_update_contract G g w T {a,b,c} ∅ (Finset.insert_subset ha (pair_subset hb hc)) (Finset.empty_subset _) hinj t
  unfold N
  dsimp only
  rw [hD, hab, hac, hbc, ht]
  simp only [spokeContractW, tripleSpokeExcess, Finset.image_empty]

/-- The checked one-spoke argument, with the full terminal set retained. -/
private theorem nRatio_update_nonneg {V : Type u} {E : Type v} [Fintype E]
    (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (T : Finset V) (a b c : V)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hg : G.src g ∉ T ∨ G.dst g ∉ T) {t : ℝ} (ht : 0 ≤ t)
    (h₀ : 0 ≤ nRatio G (Function.update w g 0) T a b c)
    (h₁ : 0 ≤ tripleSpokeExcess
      (spokeContractW G g w T ∅ ∅) (spokeContractW G g w T {a,b} ∅)
      (spokeContractW G g w T {a,c} ∅) (spokeContractW G g w T {b,c} ∅)
      (spokeContractW G g w T {a,b,c} ∅) / spokeContractW G g w T ∅ ∅)
    (hcorr : 0 ≤ spokeE2
      (spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,b} ∅) (spokeContractW G g w T {a,b} ∅))
      (spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,c} ∅) (spokeContractW G g w T {a,c} ∅))
      (spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {b,c} ∅) (spokeContractW G g w T {b,c} ∅))) :
    0 ≤ nRatio G (Function.update w g t) T a b c := by
  change 0 ≤ N G (Function.update w g t) T a b c /
    W G (Function.update w g t) T ∅ ∅
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w T ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) hinj t
  simp only [Finset.image_empty] at hD
  change W G (Function.update w g t) T ∅ ∅ =
    W G (Function.update w g 0) T ∅ ∅ + t * spokeContractW G g w T ∅ ∅ at hD
  have hD₀ := W_discrete_pos G (Function.update w g 0) (update_zero_nonneg' w g hw) T
  have hD₁ := spokeContractW_discrete_pos G g w hw T
  rw [n_update_terminal G g w T a b c ha hb hc hg t, hD]
  apply tripleSpokeExcess_update_nonneg hD₀ hD₁ ht _ h₁ hcorr
  simpa only [nRatio, N, tripleSpokeExcess] using h₀


/-- The excesses do not change when only labels with two terminal endpoints
are reweighted.  This is an input to the induction, not one of its steps. -/
@[expose] def NExcessStableUnderTerminalWeights : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w z : E → ℝ)
    (T : Finset V) (a b c : V), a ∈ T → b ∈ T → c ∈ T → [a,b,c].Nodup →
    (∀ e, G.src e ∉ T ∨ G.dst e ∉ T → w e = z e) → N G w T a b c = N G z T a b c

/-- Nonnegativity of the explicit correction in the full-terminal-set
`SpokeStep` update. -/
@[expose] def NSpokeCorrection : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (g : E)
    [Fintype (ContractLabel G g)] (w : E → ℝ), (∀ e, 0 ≤ w e) →
    ∀ (T : Finset V) (a b c : V), a ∈ T → b ∈ T → c ∈ T → [a,b,c].Nodup →
    (G.src g = a ∨ G.dst g = a) → (G.src g ∉ T ∨ G.dst g ∉ T) →
    0 ≤ spokeE2
      (spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,b} ∅) (spokeContractW G g w T {a,b} ∅))
      (spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,c} ∅) (spokeContractW G g w T {a,c} ∅))
      (spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {b,c} ∅) (spokeContractW G g w T {b,c} ∅))

private theorem nodup_three {V : Type u} {a b c : V} (habc : [a, b, c].Nodup) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simpa [and_assoc] using habc


/-- Strong induction on the number of nonterminal vertices, with all
positive exterior spokes of the first terminal restored one at a time. -/
private theorem nRatio_nonneg_of_induction (hNtt : NExcessStableUnderTerminalWeights.{u, v})
    (hNcorr : NSpokeCorrection.{u, v}) :
    ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ (T : Finset V),
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, [a, b, c].Nodup → 0 ≤ nRatio G w T a b c := by
  classical
  have aux (n : ℕ) : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ (T : Finset V),
      ((Finset.univ : Finset V) \ T).card = n → ∀ (a) (ha : a ∈ T) (b) (hb : b ∈ T) (c) (hc : c ∈ T),
      [a, b, c].Nodup → 0 ≤ nRatio G w T a b c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ G w hw T hcard a ha b hb c hc habc
      obtain ⟨hab, hac, _⟩ := nodup_three habc
      let S : Finset E := Finset.univ.filter fun g => 0 < w g ∧
        (G.src g = a ∨ G.dst g = a) ∧ (G.src g ∉ T ∨ G.dst g ∉ T)
      apply restore_from_zero (fun q => 0 ≤ nRatio G q T a b c) S w hw
      · let q : E → ℝ := fun e => if e ∈ S then 0 else w e
        let r : E → ℝ := fun e => if G.src e = a ∨ G.dst e = a then 0 else q e
        have hqr : ∀ e, G.src e ∉ T ∨ G.dst e ∉ T → q e = r e := by
          intro e he
          by_cases hinc : G.src e = a ∨ G.dst e = a
          · by_cases heS : e ∈ S
            · simp [q, r, hinc, heS]
            · have hw0 : w e = 0 := by
                by_cases hpos : 0 < w e
                · exact (heS (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hpos, hinc, he⟩)).elim
                · exact le_antisymm (le_of_not_gt hpos) (hw e)
              simp [q, r, hinc, heS, hw0]
          · simp [r, hinc]
        have hrnonneg : ∀ e, 0 ≤ r e := by
          intro e
          by_cases hinc : G.src e = a ∨ G.dst e = a
          · simp [r, hinc]
          · simp only [r, hinc, ite_false]
            by_cases heS : e ∈ S <;> simp [q, heS, hw e]
        have hrzero : ∀ e, G.src e = a ∨ G.dst e = a → r e = 0 := by
          intro e he
          simp [r, he]
        have hNzero : N G q T a b c = 0 := by
          rw [hNtt G q r T a b c ha hb hc habc hqr]
          exact N_zero_of_isolated G r hab hac ha hb hc hrnonneg hrzero
        change 0 ≤ N G q T a b c / W G q T ∅ ∅
        rw [hNzero]
        simp
      · intro q g hg hq hqzero
        obtain ⟨-, _hgw, hinc, hout⟩ := Finset.mem_filter.mp hg
        let _ : Fintype (ContractVertex G g) := Fintype.ofFinite _
        let cv := contractVertex G g
        let cq : ContractLabel G g → ℝ := fun e => q e.val
        have hcq : ∀ e, 0 ≤ cq e := fun e => hq e.val
        have hlt : ((Finset.univ : Finset (ContractVertex G g)) \ T.image cv).card < n := by
          dsimp only [cv]
          have hcardon := card_contract_interior_add_one G g T hout
          omega
        have hinj := contractVertex_injOn G g hout
        have hab' : cv a ≠ cv b := fun he => hab (hinj ha hb he)
        have hac' : cv a ≠ cv c := fun he => hac (hinj ha hc he)
        have hbc' : cv b ≠ cv c := fun he => (nodup_three habc).2.2 (hinj hb hc he)
        have habc' : [cv a, cv b, cv c].Nodup := by simp [hab', hac', hbc']
        have hgraph := ih _ hlt (contract G g) cq hcq (T.image cv) (by apply congrArg Finset.card; ext x; simp)
          (cv a) (Finset.mem_image_of_mem cv ha) (cv b) (Finset.mem_image_of_mem cv hb)
          (cv c) (Finset.mem_image_of_mem cv hc) habc'
        have heq : nRatio (contract G g) cq (T.image cv) (cv a) (cv b) (cv c) =
            tripleSpokeExcess
              (spokeContractW G g q T ∅ ∅) (spokeContractW G g q T {a,b} ∅)
              (spokeContractW G g q T {a,c} ∅) (spokeContractW G g q T {b,c} ∅)
              (spokeContractW G g q T {a,b,c} ∅) / spokeContractW G g q T ∅ ∅ := by
          unfold nRatio
          rw [contracted_triple_excess_eq]
          simp only [spokeContractW, Finset.image_empty, cq, cv]
        have h₁ : 0 ≤ tripleSpokeExcess
            (spokeContractW G g q T ∅ ∅) (spokeContractW G g q T {a,b} ∅)
            (spokeContractW G g q T {a,c} ∅) (spokeContractW G g q T {b,c} ∅)
            (spokeContractW G g q T {a,b,c} ∅) / spokeContractW G g q T ∅ ∅ := by
          rw [← heq]
          exact hgraph
        have hcorr := hNcorr G g q hq T a b c ha hb hc habc hinc hout
        have hstep := nRatio_update_nonneg G g q hq T a b c ha hb hc hout
          (hq g) hqzero h₁ hcorr
        simpa using hstep
  intro V E _ _ G w hw T
  exact aux ((Finset.univ : Finset V) \ T).card G w hw T rfl


private theorem p_update_terminal {V : Type u} {E : Type v} [Fintype E]
    (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T : Finset V) (a b c d : V) (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T) (hg : G.src g ∉ T ∨ G.dst g ∉ T) (t : ℝ) :
    P G (Function.update w g t) T a b c d =
      twoPairSpokeExcess
        (W G (Function.update w g 0) T ∅ ∅ + t * spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,b} ∅ + t * spokeContractW G g w T {a,b} ∅)
        (W G (Function.update w g 0) T {c,d} ∅ + t * spokeContractW G g w T {c,d} ∅)
        (W G (Function.update w g 0) T {a,b} {c,d} +
          t * spokeContractW G g w T {a,b} {c,d}) := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w T ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) hinj t
  have hab := W_update_contract G g w T {a,b} ∅ (pair_subset ha hb) (Finset.empty_subset _) hinj t
  have hcd := W_update_contract G g w T {c,d} ∅ (pair_subset hc hd) (Finset.empty_subset _) hinj t
  have ht := W_update_contract G g w T {a,b} {c,d} (pair_subset ha hb) (pair_subset hc hd) hinj t
  unfold P
  rw [hD, hab, hcd, ht]
  simp only [spokeContractW, twoPairSpokeExcess, Finset.image_empty]

private theorem pRatio_update_nonneg {V : Type u} {E : Type v} [Fintype E]
    (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (T : Finset V) (a b c d : V)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hg : G.src g ∉ T ∨ G.dst g ∉ T) {t : ℝ} (ht : 0 ≤ t)
    (h₀ : 0 ≤ pRatio G (Function.update w g 0) T a b c d)
    (h₁ : 0 ≤ twoPairSpokeExcess
      (spokeContractW G g w T ∅ ∅) (spokeContractW G g w T {a,b} ∅)
      (spokeContractW G g w T {c,d} ∅) (spokeContractW G g w T {a,b} {c,d}) /
      spokeContractW G g w T ∅ ∅)
    (hcorr : spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,b} ∅) (spokeContractW G g w T {a,b} ∅) *
      spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {c,d} ∅) (spokeContractW G g w T {c,d} ∅) ≤ 0) :
    0 ≤ pRatio G (Function.update w g t) T a b c d := by
  change 0 ≤ P G (Function.update w g t) T a b c d / W G (Function.update w g t) T ∅ ∅
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w T ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) hinj t
  simp only [Finset.image_empty] at hD
  change W G (Function.update w g t) T ∅ ∅ =
    W G (Function.update w g 0) T ∅ ∅ + t * spokeContractW G g w T ∅ ∅ at hD
  have hD₀ := W_discrete_pos G (Function.update w g 0) (update_zero_nonneg' w g hw) T
  have hD₁ := spokeContractW_discrete_pos G g w hw T
  rw [p_update_terminal G g w T a b c d ha hb hc hd hg t, hD]
  apply twoPairSpokeExcess_update_nonneg hD₀ hD₁ ht _ h₁ hcorr
  simpa only [pRatio, P, twoPairSpokeExcess] using h₀

/-- The two-pair analogue of terminal-terminal reweighting invariance. -/
@[expose] def PExcessStableUnderTerminalWeights : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w z : E → ℝ)
    (T : Finset V) (a b c d : V), a ∈ T → b ∈ T → c ∈ T → d ∈ T → [a,b,c,d].Nodup →
    (∀ e, G.src e ∉ T ∨ G.dst e ∉ T → w e = z e) →
    P G w T a b c d = P G z T a b c d

/-- The explicit two-pair correction must be nonpositive on every restored
exterior spoke. -/
@[expose] def PSpokeCorrection : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (g : E)
    [Fintype (ContractLabel G g)] (w : E → ℝ), (∀ e, 0 ≤ w e) →
    ∀ (T : Finset V) (a b c d : V), a ∈ T → b ∈ T → c ∈ T → d ∈ T → [a,b,c,d].Nodup →
    (G.src g = a ∨ G.dst g = a) → (G.src g ∉ T ∨ G.dst g ∉ T) →
    spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {a,b} ∅) (spokeContractW G g w T {a,b} ∅) *
      spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
        (W G (Function.update w g 0) T {c,d} ∅) (spokeContractW G g w T {c,d} ∅) ≤ 0

private theorem nodup_four {V : Type u} {a b c d : V} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simpa [and_assoc] using h

private theorem pRatio_nonneg_of_induction (hPtt : PExcessStableUnderTerminalWeights.{u, v})
    (hPcorr : PSpokeCorrection.{u, v}) :
    ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ (T : Finset V),
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      [a, b, c, d].Nodup → 0 ≤ pRatio G w T a b c d := by
  classical
  have aux (n : ℕ) : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ (T : Finset V),
      ((Finset.univ : Finset V) \ T).card = n → ∀ (a) (ha : a ∈ T) (b) (hb : b ∈ T)
      (c) (hc : c ∈ T) (d) (hd : d ∈ T), [a, b, c, d].Nodup →
      0 ≤ pRatio G w T a b c d := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ G w hw T hcard a ha b hb c hc d hd habcd
      obtain ⟨hab, _, _, _, _, _⟩ := nodup_four habcd
      let S : Finset E := Finset.univ.filter fun g => 0 < w g ∧
        (G.src g = a ∨ G.dst g = a) ∧ (G.src g ∉ T ∨ G.dst g ∉ T)
      apply restore_from_zero (fun q => 0 ≤ pRatio G q T a b c d) S w hw
      · let q : E → ℝ := fun e => if e ∈ S then 0 else w e
        let r : E → ℝ := fun e => if G.src e = a ∨ G.dst e = a then 0 else q e
        have hqr : ∀ e, G.src e ∉ T ∨ G.dst e ∉ T → q e = r e := by
          intro e he
          by_cases hinc : G.src e = a ∨ G.dst e = a
          · by_cases heS : e ∈ S
            · simp [q, r, hinc, heS]
            · have hw0 : w e = 0 := by
                by_cases hpos : 0 < w e
                · exact (heS (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hpos, hinc, he⟩)).elim
                · exact le_antisymm (le_of_not_gt hpos) (hw e)
              simp [q, r, hinc, heS, hw0]
          · simp [r, hinc]
        have hrnonneg : ∀ e, 0 ≤ r e := by
          intro e
          by_cases hinc : G.src e = a ∨ G.dst e = a
          · simp [r, hinc]
          · simp only [r, hinc, ite_false]
            by_cases heS : e ∈ S <;> simp [q, heS, hw e]
        have hrzero : ∀ e, G.src e = a ∨ G.dst e = a → r e = 0 := by
          intro e he
          simp [r, he]
        have hPzero : P G q T a b c d = 0 := by
          rw [hPtt G q r T a b c d ha hb hc hd habcd hqr]
          exact P_zero_of_isolated G r hab ha hb hrnonneg hrzero
        change 0 ≤ P G q T a b c d / W G q T ∅ ∅
        rw [hPzero]
        simp
      · intro q g hg hq hqzero
        obtain ⟨-, _hgw, hinc, hout⟩ := Finset.mem_filter.mp hg
        let _ : Fintype (ContractVertex G g) := Fintype.ofFinite _
        let cv := contractVertex G g
        let cq : ContractLabel G g → ℝ := fun e => q e.val
        have hcq : ∀ e, 0 ≤ cq e := fun e => hq e.val
        have hlt : ((Finset.univ : Finset (ContractVertex G g)) \ T.image cv).card < n := by
          dsimp only [cv]
          have hcardon := card_contract_interior_add_one G g T hout
          omega
        have hinj := contractVertex_injOn G g hout
        have hab' : cv a ≠ cv b := fun he => hab (hinj ha hb he)
        have hac' : cv a ≠ cv c := fun he => (nodup_four habcd).2.1 (hinj ha hc he)
        have had' : cv a ≠ cv d := fun he => (nodup_four habcd).2.2.1 (hinj ha hd he)
        have hbc' : cv b ≠ cv c := fun he => (nodup_four habcd).2.2.2.1 (hinj hb hc he)
        have hbd' : cv b ≠ cv d := fun he => (nodup_four habcd).2.2.2.2.1 (hinj hb hd he)
        have hcd' : cv c ≠ cv d := fun he => (nodup_four habcd).2.2.2.2.2 (hinj hc hd he)
        have habcd' : [cv a, cv b, cv c, cv d].Nodup := by
          simp [hab', hac', had', hbc', hbd', hcd']
        have hgraph := ih _ hlt (contract G g) cq hcq (T.image cv) (by apply congrArg Finset.card; ext x; simp)
          (cv a) (Finset.mem_image_of_mem cv ha) (cv b) (Finset.mem_image_of_mem cv hb)
          (cv c) (Finset.mem_image_of_mem cv hc) (cv d) (Finset.mem_image_of_mem cv hd) habcd'
        have heq : pRatio (contract G g) cq (T.image cv) (cv a) (cv b) (cv c) (cv d) =
            twoPairSpokeExcess
              (spokeContractW G g q T ∅ ∅) (spokeContractW G g q T {a,b} ∅)
              (spokeContractW G g q T {c,d} ∅) (spokeContractW G g q T {a,b} {c,d}) /
              spokeContractW G g q T ∅ ∅ := by
          unfold pRatio
          rw [contracted_twoPair_excess_eq]
          simp only [spokeContractW, Finset.image_empty, cq, cv]
        have h₁ : 0 ≤ twoPairSpokeExcess
            (spokeContractW G g q T ∅ ∅) (spokeContractW G g q T {a,b} ∅)
            (spokeContractW G g q T {c,d} ∅) (spokeContractW G g q T {a,b} {c,d}) /
            spokeContractW G g q T ∅ ∅ := by
          rw [← heq]
          exact hgraph
        have hcorr := hPcorr G g q hq T a b c d ha hb hc hd habcd hinc hout
        have hstep := pRatio_update_nonneg G g q hq T a b c d ha hb hc hd hout
          (hq g) hqzero h₁ hcorr
        simpa using hstep
  intro V E _ _ G w hw T
  exact aux ((Finset.univ : Finset V) \ T).card G w hw T rfl

/-- The weak part of Theorem 3.1.  The two hypotheses about terminal-terminal
weights and the two displayed spoke-correction signs are the only additional
inputs. -/
theorem terminalBounds_weak_of_induction
    (hNtt : NExcessStableUnderTerminalWeights.{u, v})
    (hPtt : PExcessStableUnderTerminalWeights.{u, v})
    (hNcorr : NSpokeCorrection.{u, v}) (hPcorr : PSpokeCorrection.{u, v}) :
    ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ T : Finset V,
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, [a,b,c].Nodup → 0 ≤ N G w T a b c) ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, [a,b,c,d].Nodup → 0 ≤ P G w T a b c d) := by
  intro V E _ _ G w hw T
  constructor
  · intro a ha b hb c hc habc
    have hr := nRatio_nonneg_of_induction hNtt hNcorr G w hw T a ha b hb c hc habc
    exact ((div_nonneg_iff.mp hr).resolve_right
      (fun h => (separated_mass_pos G w T hw).not_ge h.2)).1
  · intro a ha b hb c hc d hd habcd
    have hr := pRatio_nonneg_of_induction hPtt hPcorr G w hw T a ha b hb c hc d hd habcd
    exact ((div_nonneg_iff.mp hr).resolve_right
      (fun h => (separated_mass_pos G w T hw).not_ge h.2)).1

end TerminalInduction
end ForestCorrelations
