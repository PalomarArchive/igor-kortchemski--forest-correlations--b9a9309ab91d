module

public import ForestCorrelations.Terminal.GraphSpokeCorrections
public import ForestCorrelations.Terminal.DirectEdge
public import ForestCorrelations.Terminal.SpokeWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transport of spoke corrections

Changing the orientation of a label leaves its terminal partition masses
unchanged. Deleting a direct terminal label can shift a pair ratio by a
constant, which cancels when comparing two weights on the changed spoke.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E)

/-- Change of the normalized pair mass as the spoke weight goes from zero
to one. -/
def spokePairDifference (g : E) (w : E → ℝ) (T : Finset V) (i j : T) : ℝ :=
  spokePairRatio G (Function.update w g 1) T i j -
    spokePairRatio G (Function.update w g 0) T i j

/-- The factor relating each pair difference to its deletion/contraction
delta, written entirely with masses on the original graph. -/
def spokeDifferenceFactor (g : E) (w : E → ℝ) (T : Finset V) : ℝ :=
  (W G (Function.update w g 1) T ∅ ∅ - W G (Function.update w g 0) T ∅ ∅) /
    W G (Function.update w g 1) T ∅ ∅

omit [Fintype E] in
private theorem update_spoke_nonneg (w : E → ℝ) {g : E} (hw : ∀ e, 0 ≤ w e)
    {t : ℝ} (ht : 0 ≤ t) : ∀ e, 0 ≤ Function.update w g t e := by
  intro e
  by_cases h : e = g
  · subst e
    simpa only [Function.update_self] using ht
  · simpa only [Function.update_of_ne h] using hw e

private theorem W_discrete_at_one (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) {T : Finset V} (hg : G.src g ∉ T ∨ G.dst g ∉ T) :
    W G (Function.update w g 1) T ∅ ∅ =
      W G (Function.update w g 0) T ∅ ∅ + spokeContractW G g w T ∅ ∅ := by
  simpa only [one_mul, spokeContractW] using
    W_update_contract G g w T ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
      (contractVertex_injOn G g hg) 1

/-- A nonnegative model has a strictly positive common difference factor. -/
theorem spokeDifferenceFactor_pos (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} (hg : G.src g ∉ T ∨ G.dst g ∉ T) :
    0 < spokeDifferenceFactor G g w T := by
  unfold spokeDifferenceFactor
  rw [W_discrete_at_one G g w hg]
  rw [add_sub_cancel_left]
  exact div_pos (spokeContractW_discrete_pos G g w hw T)
    (add_pos (W_discrete_pos G _ (zero_spoke_weight_nonneg w g hw) T)
      (spokeContractW_discrete_pos G g w hw T))

/-- The same positive factor relates the observed difference to the
deletion/contraction delta for every pair. -/
theorem spokePairDifference_eq_factor_mul_delta (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} (hg : G.src g ∉ T ∨ G.dst g ∉ T)
    (i j : T) :
    spokePairDifference G g w T i j = spokeDifferenceFactor G g w T * spokePairDelta G g w T i j := by
  let d := W G (Function.update w g 0) T ∅ ∅
  let e := spokeContractW G g w T ∅ ∅
  let p := W G (Function.update w g 0) T {i.val, j.val} ∅
  let q := spokeContractW G g w T {i.val, j.val} ∅
  have hd : 0 < d := W_discrete_pos G _ (zero_spoke_weight_nonneg w g hw) T
  have he : 0 < e := spokeContractW_discrete_pos G g w hw T
  have hpq : W G (Function.update w g 1) T {i.val, j.val} ∅ = p + q := by
    have hp : ({i.val, j.val} : Finset V) ⊆ T :=
      Finset.insert_subset i.property (Finset.singleton_subset_iff.mpr j.property)
    simpa only [p, q, one_mul, spokeContractW] using
      W_update_contract G g w T _ ∅ hp (Finset.empty_subset _)
        (contractVertex_injOn G g hg) 1
  unfold spokePairDifference spokePairRatio spokeDifferenceFactor spokePairDelta spokeDelta
  rw [hpq, W_discrete_at_one G g w hg]
  change (p + q) / (d + e) - p / d = ((d + e - d) / (d + e)) * (q / e - p / d)
  rw [add_sub_cancel_left]
  field_simp [hd.ne', he.ne', (add_pos hd he).ne']
  ring

private theorem W_discrete_update_direct (w : E → ℝ) (e : E) (T : Finset V)
    (hs : G.src e ∈ T) (hd : G.dst e ∈ T) :
    W G (Function.update w e 0) T ∅ ∅ = W G w T ∅ ∅ := by
  have h := W_update_direct_of_separated G w e (w e) T ∅ ∅ hs hd (by simp)
  rwa [Function.update_eq_self, eq_comm] at h

private theorem pairRatio_update_direct (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (e : E) {T : Finset V}
    (hs : G.src e ∈ T) (hd : G.dst e ∈ T) (i j : T) :
    spokePairRatio G (Function.update w e 0) T i j =
      spokePairRatio G w T i j - (if Link G e i.val j.val then w e else 0) := by
  unfold spokePairRatio
  rw [← W_discrete_update_direct G w e T hs hd]
  by_cases h : Link G e i.val j.val
  · have hW := W_update_direct_matching_pair G w (w e) i.property j.property h
    rw [Function.update_eq_self] at hW
    have hD := W_discrete_pos G _ (zero_spoke_weight_nonneg w e hw) T
    rw [ite_eq_left h, hW, add_div, mul_div_cancel_right₀ _ hD.ne', add_sub_cancel_right]
  · have hW := W_update_direct_nonmatching_pair G w (w e) hs hd h
    rw [Function.update_eq_self] at hW
    rw [ite_eq_right h, hW, sub_zero]

/-- With one endpoint outside the terminal set, the changed spoke is
different from every direct terminal label. Removing any such label
preserves the two observations used to recover its pair delta. -/
private theorem spokeObservations_delete_direct (g : E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {T : Finset V} (hg : G.src g ∉ T ∨ G.dst g ∉ T)
    (e : E) (hs : G.src e ∈ T) (hd : G.dst e ∈ T) (i j : T) :
    (∀ t, W G (Function.update (Function.update w e 0) g t) T ∅ ∅ =
      W G (Function.update w g t) T ∅ ∅) ∧
    spokePairDifference G g (Function.update w e 0) T i j = spokePairDifference G g w T i j := by
  have heg : e ≠ g := by
    rintro rfl
    exact hg.elim (fun h => h hs) (fun h => h hd)
  refine ⟨fun t => ?_, ?_⟩
  · rw [Function.update_comm heg, W_discrete_update_direct G _ e T hs hd]
  · unfold spokePairDifference
    have shift (t : ℝ) (ht : 0 ≤ t) :
        spokePairRatio G (Function.update (Function.update w e 0) g t) T i j =
          spokePairRatio G (Function.update w g t) T i j -
            (if Link G e i.val j.val then w e else 0) := by
      rw [Function.update_comm heg, pairRatio_update_direct G _
        (update_spoke_nonneg w hw ht) e hs hd, Function.update_of_ne heg]
    rw [shift 1 zero_le_one, shift 0 le_rfl]
    ring

private theorem spokeObservations_zeroDirectWeights (g : E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {T : Finset V} (hg : G.src g ∉ T ∨ G.dst g ∉ T) (i j : T) :
    (∀ t, W G (Function.update (zeroDirectWeights G w T) g t) T ∅ ∅ =
      W G (Function.update w g t) T ∅ ∅) ∧
    spokePairDifference G g (zeroDirectWeights G w T) T i j = spokePairDifference G g w T i j := by
  let D := (Finset.univ : Finset E).filter fun e => G.src e ∈ T ∧ G.dst e ∈ T
  let z := fun (S : Finset E) (e : E) => if e ∈ S then 0 else w e
  have hz (S : Finset E) (e : E) : 0 ≤ z S e := by
    change 0 ≤ if e ∈ S then 0 else w e
    split
    · exact le_rfl
    · exact hw e
  have loop (S : Finset E) (hS : S ⊆ D) :
      (∀ t, W G (Function.update (z S) g t) T ∅ ∅ = W G (Function.update w g t) T ∅ ∅) ∧
      spokePairDifference G g (z S) T i j = spokePairDifference G g w T i j := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert e S he ih =>
      have hupdate : z (insert e S) = Function.update (z S) e 0 := by
        funext f
        by_cases hf : f = e <;> simp [z, hf]
      have heD := (Finset.mem_filter.mp (hS (Finset.mem_insert_self _ _))).2
      obtain ⟨hD, hdiff⟩ := ih ((Finset.subset_insert e S).trans hS)
      obtain ⟨hD', hdiff'⟩ := spokeObservations_delete_direct G g (z S) (hz S)
        hg e heD.1 heD.2 i j
      rw [hupdate, hdiff', hdiff]
      exact ⟨fun t => (hD' t).trans (hD t), rfl⟩
  have hweights : zeroDirectWeights G w T = z D := by
    funext e
    simp [zeroDirectWeights, z, D]
  rw [hweights]
  exact loop D (Finset.Subset.rfl)

/-- Orient the terminal spokes outwards and set direct terminal weights
to zero. Every pair delta at a chosen spoke is preserved by these changes. -/
theorem spokePairDelta_normalize (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} (hg : G.src g ∉ T ∨ G.dst g ∉ T)
    (i j : T) :
    spokePairDelta (orientOutOf G T) g (zeroDirectWeights (orientOutOf G T) w T) T i j =
      spokePairDelta G g w T i j := by
  let H := orientOutOf G T
  let z := zeroDirectWeights H w T
  have hgH : H.src g ∉ T ∨ H.dst g ∉ T := by
    by_cases hs : H.src g ∈ T
    · exact Or.inr fun hd => ((orientOutOf_internal_iff G T g).mp ⟨hs, hd⟩).elim
        fun hs' hd' => hg.elim (fun h => h hs') (fun h => h hd')
    · exact Or.inl hs
  have hW (t : ℝ) (A B : Finset V) :
      W H (Function.update w g t) T A B = W G (Function.update w g t) T A B :=
    W_orientLabels G _ _ _ _ _
  obtain ⟨hD, hp⟩ := spokeObservations_zeroDirectWeights H g w hw hgH i j
  have hF : spokeDifferenceFactor H g z T = spokeDifferenceFactor G g w T := by
    unfold spokeDifferenceFactor
    rw [hD, hD, hW, hW]
  have hpair : spokePairDifference H g z T i j = spokePairDifference G g w T i j := by
    rw [hp]
    unfold spokePairDifference spokePairRatio
    rw [hW, hW, hW, hW]
  rw [spokePairDifference_eq_factor_mul_delta H g z (zeroDirectWeights_nonneg H w T hw) hgH,
    spokePairDifference_eq_factor_mul_delta G g w hw hg, hF] at hpair
  exact mul_left_cancel₀ (spokeDifferenceFactor_pos G g w hw hg).ne' hpair

omit [Fintype E] in
/-- The selected spoke points from its terminal into the interior after
orientation, irrespective of its original direction. -/
theorem orientOutOf_spoke_source {T : Finset V} {g : E} {a : T}
    (ha : G.src g = a.val ∨ G.dst g = a.val) (hg : G.src g ∉ T ∨ G.dst g ∉ T) :
    (orientOutOf G T).src g = a.val ∧ (orientOutOf G T).dst g ∉ T := by
  rcases ha with hs | hd
  · have hsT : G.src g ∈ T := hs ▸ a.property
    have hdT : G.dst g ∉ T := hg.resolve_left (not_not_intro hsT)
    simpa [orientOutOf, orientLabels, hsT] using And.intro hs hdT
  · have hdT : G.dst g ∈ T := hd ▸ a.property
    have hsT : G.src g ∉ T := hg.resolve_right (not_not_intro hdT)
    simpa [orientOutOf, orientLabels, hsT, hdT] using And.intro hd hsT

private theorem normalizedSpokeSplit (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {T : Finset V} {g : E} {a : T} (ha : G.src g = a.val ∨ G.dst g = a.val)
    (hg : G.src g ∉ T ∨ G.dst g ∉ T) :
    let H := orientOutOf G T
    let L := terminalInteriorLabels H T
    let R := terminalSpokeLabels H T
    let z := zeroDirectWeights H w T
    g ∈ R ∧ H.src g = a.val ∧
      (∀ e ∈ L, H.src e ∉ T ∧ H.dst e ∉ T) ∧ (∀ e ∈ R, H.src e ∈ T ∧ H.dst e ∉ T) ∧
      (∀ e, 0 ≤ z e) ∧ (∀ e ∉ L ∪ R, z e = 0) := by
  let H := orientOutOf G T
  obtain ⟨hs, hd⟩ := orientOutOf_spoke_source G ha hg
  refine ⟨?_, hs, ?_, ?_, zeroDirectWeights_nonneg H w T hw, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ a.property, hd⟩
  · exact fun e he => (Finset.mem_filter.mp he).2
  · exact fun e he => (Finset.mem_filter.mp he).2
  · exact zero_outside_interior_and_spokes H T _ (orientOutOf_src_mem G T)
      (fun e => zeroDirectWeights_at_direct H w T (e := e))

/-- A positive source load at a vertex connected to the selected spoke
through positive interior labels in the normalized graph. -/
def normalizedSpokeSourceWitness (g : E) (w : E → ℝ) (T : Finset V) (b : T) : Prop :=
  let H := orientOutOf G T
  let z := zeroDirectWeights H w T
  ∃ x, 0 < spokeSourceFamily H (terminalSpokeLabels H T) (Function.update z g 0) T b x ∧
    Conn H ((terminalInteriorLabels H T).filter (fun e => 0 < z e)) (H.dst g) x

/-- A terminal witness provides a positive spoke and the other source
witnesses needed for the strict correction in the original network. -/
theorem terminalWitness_normalizedSpoke {T U : Finset V} {a : T}
    (hUT : U ⊆ T) (ha : a.val ∈ U) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hW : Witness G w T ∅ U) :
    ∃ g, (G.src g = a.val ∨ G.dst g = a.val) ∧ (G.src g ∉ T ∨ G.dst g ∉ T) ∧
      0 < w g ∧ ∀ b : T, b.val ∈ U.erase a.val → normalizedSpokeSourceWitness G g w T b := by
  let H := orientOutOf G T
  let z := zeroDirectWeights H w T
  have hHz : Witness H z T ∅ U := (witness_zeroDirectWeights H w T ∅ U).mpr
    ((witness_orientLabels G _ w T ∅ U).mpr hW)
  obtain ⟨g, hgR, hgS, hgz, hwit⟩ :=
    terminalWitness_spokes H hUT ha (orientOutOf_src_mem G T) z hHz
  have hgD := (Finset.mem_filter.mp hgR).2.2
  have hgLink : Link H g a.val (H.dst g) := Or.inl ⟨hgS, rfl⟩
  have hgLink' : Link G g a.val (H.dst g) := (link_orientLabels G _ g _ _).mp hgLink
  have hgA : G.src g = a.val ∨ G.dst g = a.val :=
    hgLink'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hgOutside : G.src g ∉ T ∨ G.dst g ∉ T := by
    by_cases h : G.src g ∈ T
    · exact Or.inr fun hd => hgD ((orientOutOf_internal_iff G T g).mpr ⟨h, hd⟩).2
    · exact Or.inl h
  have hgPos : 0 < w g := by
    simpa [z, zeroDirectWeights, hgD] using hgz
  refine ⟨g, hgA, hgOutside, hgPos, ?_⟩
  intro b hb
  obtain ⟨f, hf, hfS, hfPos, hconn⟩ := hwit b.val hb
  have hfg : f ≠ g := by
    rintro rfl
    exact (Finset.mem_erase.mp hb).1 (hfS.symm.trans hgS)
  have hz₀ : ∀ e, 0 ≤ Function.update z g 0 e :=
    zero_spoke_weight_nonneg z g (zeroDirectWeights_nonneg H w T hw)
  have hfPos₀ : 0 < Function.update z g 0 f := by
    simpa only [Function.update_of_ne hfg] using hfPos
  refine ⟨H.dst f, ?_, hconn⟩
  simpa only [spokeSourceFamily, hfS] using
    terminalSourceLoad_pos_of_spoke H (terminalSpokeLabels H T) _ hz₀ hf hfPos₀

variable [Fintype V]

/-- Every spoke at the first of three distinct terminals has a nonnegative
triple correction. -/
theorem spokePairDelta_triple_nonneg_of_spoke (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} {a b c : T}
    (ha : G.src g = a.val ∨ G.dst g = a.val) (hg : G.src g ∉ T ∨ G.dst g ∉ T)
    (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c) :
    0 ≤ spokeE2 (spokePairDelta G g w T a b) (spokePairDelta G g w T a c)
      (spokePairDelta G g w T b c) := by
  let H := orientOutOf G T
  let z := zeroDirectWeights H w T
  obtain ⟨hgR, hs, hL, hR, hz, hzero⟩ := normalizedSpokeSplit G w hw ha hg
  rw [← spokePairDelta_normalize G g w hw hg a b, ← spokePairDelta_normalize G g w hw hg a c,
    ← spokePairDelta_normalize G g w hw hg b c]
  exact spokePairDelta_triple_nonneg H hgR hL hR z hz hzero hs.symm hb hc hbc

/-- Two positive normalized source witnesses make the triple correction
strictly positive in the original graph. -/
theorem spokePairDelta_triple_pos_of_spoke (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} {a b c : T}
    (ha : G.src g = a.val ∨ G.dst g = a.val) (hg : G.src g ∉ T ∨ G.dst g ∉ T)
    (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c)
    (hbx : normalizedSpokeSourceWitness G g w T b)
    (hcx : normalizedSpokeSourceWitness G g w T c) :
    0 < spokeE2 (spokePairDelta G g w T a b) (spokePairDelta G g w T a c)
      (spokePairDelta G g w T b c) := by
  let H := orientOutOf G T
  let z := zeroDirectWeights H w T
  obtain ⟨hgR, hs, hL, hR, hz, hzero⟩ := normalizedSpokeSplit G w hw ha hg
  rw [← spokePairDelta_normalize G g w hw hg a b, ← spokePairDelta_normalize G g w hw hg a c,
    ← spokePairDelta_normalize G g w hw hg b c]
  exact spokePairDelta_triple_pos H hgR hL hR z hz hzero hs.symm hb hc hbc hbx hcx

/-- Every spoke at the first of four distinct terminals has a nonpositive
two-pair correction product. -/
theorem spokePairDelta_twoPair_nonpos_of_spoke (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} {a b c d : T}
    (ha : G.src g = a.val ∨ G.dst g = a.val) (hg : G.src g ∉ T ∨ G.dst g ∉ T)
    (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) (hcd : c ≠ d) :
    spokePairDelta G g w T a b * spokePairDelta G g w T c d ≤ 0 := by
  let H := orientOutOf G T
  let z := zeroDirectWeights H w T
  obtain ⟨hgR, hs, hL, hR, hz, hzero⟩ := normalizedSpokeSplit G w hw ha hg
  rw [← spokePairDelta_normalize G g w hw hg a b, ← spokePairDelta_normalize G g w hw hg c d]
  exact spokePairDelta_twoPair_nonpos H hgR hL hR z hz hzero hs.symm hb hc hd hcd

/-- Three positive normalized source witnesses make the two-pair correction
product strictly negative in the original graph. -/
theorem spokePairDelta_twoPair_neg_of_spoke (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} {a b c d : T}
    (ha : G.src g = a.val ∨ G.dst g = a.val) (hg : G.src g ∉ T ∨ G.dst g ∉ T)
    (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) (hcd : c ≠ d)
    (hbx : normalizedSpokeSourceWitness G g w T b)
    (hcx : normalizedSpokeSourceWitness G g w T c)
    (hdx : normalizedSpokeSourceWitness G g w T d) :
    spokePairDelta G g w T a b * spokePairDelta G g w T c d < 0 := by
  let H := orientOutOf G T
  let z := zeroDirectWeights H w T
  obtain ⟨hgR, hs, hL, hR, hz, hzero⟩ := normalizedSpokeSplit G w hw ha hg
  rw [← spokePairDelta_normalize G g w hw hg a b, ← spokePairDelta_normalize G g w hw hg c d]
  exact spokePairDelta_twoPair_neg H hgR hL hR z hz hzero hs.symm hb hc hd hcd hbx hcx hdx

end ForestCorrelations
