module

public import ForestCorrelations.Kernel.LoadChange
public import ForestCorrelations.Terminal.SpokeDerivatives
public import ForestCorrelations.Terminal.SpokeStep
import ForestCorrelations.Forest.MassInsertion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-!
# Derivatives of terminal pair ratios along a spoke

The available labels are split into interior labels and outward spokes.
Labels outside this split have zero weight, so direct terminal labels may
already have been deleted.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]
variable (G : Network V E)

/-- The normalized single-pair mass. -/
def spokePairRatio (w : E → ℝ) (T : Finset V) (i j : T) : ℝ :=
  W G w T {i.val, j.val} ∅ / W G w T ∅ ∅

/-- The source load of each terminal, indexed by the terminal subtype. -/
def spokeSourceFamily (R : Finset E) (w : E → ℝ) (T : Finset V) (i : T) : V → ℝ :=
  terminalSourceLoad G R w i.val

/-- The terminal response for a change at the destination of a spoke. -/
def graphSpokeResponse (L R : Finset E) (w : E → ℝ) (g : E) (T : Finset V) :
    Matrix T T ℝ :=
  Terminal.ResponseMatrix.responseMatrix
    (kernelResponse G L w (spokeVertexLoad G R w) (G.dst g))
    (spokeSourceFamily G R w T)

/-- A pair ratio uses only the available interior labels and spokes when
the other weights are zero. -/
theorem spokePairRatio_eq_vertexBilinear {T : Finset V} {L R : Finset E} {i j : T}
    (hij : i ≠ j) (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ)
    (hzero : ∀ e ∉ L ∪ R, w e = 0) :
    spokePairRatio G w T i j =
      vertexBilinear (forestKernel G L w (spokeVertexLoad G R w))
        (spokeSourceFamily G R w T i) (spokeSourceFamily G R w T j) := by
  have hp := terminal_single_pair_ratio_eq_bilinear_kernel G i.property j.property
    (fun h => hij (Subtype.ext h)) hL hR w
  rw [massOn_eq_mass_of_zero_outside G w _ _ hzero,
    massOn_eq_mass_of_zero_outside G w _ _ hzero, mass_terminal_single_pair_eq_W,
    mass_terminal_discrete_eq_W] at hp
  have hpair : ({i.val, j.val} : Finset V) =
      @insert V (Finset V) (@Finset.instInsert V (fun x y => Classical.propDecidable (x = y)))
        i.val {j.val} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
  simpa only [spokePairRatio, hpair, vertexBilinear, forestKernel, spokeSourceFamily] using hp

omit [Fintype E] in
private theorem forestKernel_update_weight_notMem (L : Finset E) (w : E → ℝ)
    (m : V → ℝ) {g : E} (hg : g ∉ L) (t : ℝ) :
    forestKernel G L (Function.update w g t) m = forestKernel G L w m := by
  have hprod {F : Finset E} (hF : F ∈ L.powerset.filter (IsForest G)) :
      (∏ e ∈ F, Function.update w g t e) = ∏ e ∈ F, w e := by
    apply Finset.prod_congr rfl
    intro e he
    apply Function.update_of_ne
    rintro rfl
    exact hg (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 he)
  have hS (x y : V) : S G L (Function.update w g t) m x y = S G L w m x y := by
    unfold S
    apply Finset.sum_congr rfl
    intro F hF
    rw [hprod hF]
  have hρ : rho G L (Function.update w g t) m = rho G L w m := by
    unfold rho forestPolynomial
    apply Finset.sum_congr rfl
    intro F hF
    rw [hprod hF]
  funext x y
  rw [forestKernel, forestKernel, hS, hρ]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem update_spoke_weight_zero_outside {L R : Finset E} {g : E} (hg : g ∈ R)
    {w : E → ℝ} (hzero : ∀ e ∉ L ∪ R, w e = 0) (t : ℝ) :
    ∀ e ∉ L ∪ R, Function.update w g t e = 0 := by
  intro e he
  have heg : e ≠ g := fun h => he (h ▸ Finset.mem_union_right L hg)
  rw [Function.update_of_ne heg, hzero e he]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem spokeSourceFamily_update_of_ne {T : Finset V} (R : Finset E) (w : E → ℝ)
    {g : E} (hg : g ∈ R) (t : ℝ) (i : T) (hi : i.val ≠ G.src g) :
    spokeSourceFamily G R (Function.update w g t) T i = spokeSourceFamily G R w T i := by
  rw [spokeSourceFamily, terminalSourceLoad_update G R w hg, ite_eq_right hi, zero_smul, add_zero]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Nonnegative spoke weights give nonnegative loads. -/
theorem spokeVertexLoad_nonneg (R : Finset E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∀ x, 0 ≤ spokeVertexLoad G R w x := fun _ => Finset.sum_nonneg fun e _ => hw e

/-- When neither terminal supplies the spoke, the derivative of the pair
ratio is minus the corresponding response entry. -/
theorem hasDerivAt_graphSpoke_pair_off {T : Finset V} {L R : Finset E} {g : E} (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {i j : T} (hij : i ≠ j) (hi : i.val ≠ G.src g) (hj : j.val ≠ G.src g) :
    HasDerivAt (fun t : ℝ => spokePairRatio G (Function.update w g t) T i j)
      (-graphSpokeResponse G L R w g T i j) (w g) := by
  let m := spokeVertexLoad G R w
  let c := fun t : ℝ => m (G.dst g) + (t - w g)
  have hgL : g ∉ L := fun h => (hL g h).1 (hR g hg).1
  have hρ : rho G L w m ≠ 0 :=
    (zero_lt_one.trans_le (one_le_rho G L w m hw (spokeVertexLoad_nonneg G R hw))).ne'
  let f := fun t : ℝ => vertexBilinear (forestKernel G L w (Function.update m (G.dst g) t))
    (spokeSourceFamily G R w T i) (spokeSourceFamily G R w T j)
  have hf : HasDerivAt f (-graphSpokeResponse G L R w g T i j) (c (w g)) := by
    simpa [f, c, graphSpokeResponse] using
      hasDerivAt_spoke_pair_off G L w m (G.dst g) (spokeSourceFamily G R w T) hij hρ
  have hc : HasDerivAt c 1 (w g) :=
    ((hasDerivAt_id' (w g)).sub_const (w g)).const_add (m (G.dst g))
  have hfun : (fun t : ℝ => spokePairRatio G (Function.update w g t) T i j) = f ∘ c := by
    funext t
    rw [spokePairRatio_eq_vertexBilinear G hij hL hR _ (update_spoke_weight_zero_outside hg hzero t),
      forestKernel_update_weight_notMem G L w _ hgL,
      spokeVertexLoad_update_coordinate G R w hg, spokeSourceFamily_update_of_ne G R w hg t i hi,
      spokeSourceFamily_update_of_ne G R w hg t j hj]
    rfl
  rw [hfun]
  simpa only [mul_one] using hf.comp (w g) hc

/-- When the right terminal supplies the spoke, the derivative of the pair
ratio is the row sum over the terminals other than the source. -/
theorem hasDerivAt_graphSpoke_pair_row {T : Finset V} {L R : Finset E} {g : E} (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {i a : T} (hia : i ≠ a) (ha : a.val = G.src g) :
    HasDerivAt (fun t : ℝ => spokePairRatio G (Function.update w g t) T i a)
      (∑ j ∈ (Finset.univ : Finset T).erase a, graphSpokeResponse G L R w g T i j) (w g) := by
  let m := spokeVertexLoad G R w
  let c := fun t : ℝ => m (G.dst g) + (t - w g)
  let η := spokeSourceFamily G R w T
  have hi : i.val ≠ G.src g := fun h => hia (Subtype.ext (h.trans ha.symm))
  have hgL : g ∉ L := fun h => (hL g h).1 (hR g hg).1
  have hρ : rho G L w m ≠ 0 :=
    (zero_lt_one.trans_le (one_le_rho G L w m hw (spokeVertexLoad_nonneg G R hw))).ne'
  have hm (x : V) : m x = ∑ j : T, η j x := by
    rw [show (∑ j : T, η j x) = ∑ j ∈ T, terminalSourceLoad G R w j x from
      Finset.sum_coe_sort T (fun j => terminalSourceLoad G R w j x)]
    exact (sum_terminalSourceLoad_eq_spokeVertexLoad G T R w (fun e he => (hR e he).1) x).symm
  let f := fun t : ℝ => vertexBilinear (forestKernel G L w (Function.update m (G.dst g) t))
    (η i) (fun x => η a x + if x = G.dst g then t - m (G.dst g) else 0)
  have hf : HasDerivAt f
      (∑ j ∈ (Finset.univ : Finset T).erase a, graphSpokeResponse G L R w g T i j) (c (w g)) := by
    simpa [f, c, graphSpokeResponse, η] using
      hasDerivAt_spoke_pair_row G L w m (G.dst g) η hia hm hρ
  have hc : HasDerivAt c 1 (w g) :=
    ((hasDerivAt_id' (w g)).sub_const (w g)).const_add (m (G.dst g))
  have hfun : (fun t : ℝ => spokePairRatio G (Function.update w g t) T i a) = f ∘ c := by
    funext t
    rw [spokePairRatio_eq_vertexBilinear G hia hL hR _ (update_spoke_weight_zero_outside hg hzero t),
      forestKernel_update_weight_notMem G L w _ hgL,
      spokeVertexLoad_update_coordinate G R w hg, spokeSourceFamily_update_of_ne G R w hg t i hi]
    change vertexBilinear (forestKernel G L w (Function.update m (G.dst g) (c t))) (η i) _ =
      vertexBilinear (forestKernel G L w (Function.update m (G.dst g) (c t))) (η i) _
    congr 1
    funext x
    rw [spokeSourceFamily, terminalSourceLoad_update G R w hg, ite_eq_left ha]
    change terminalSourceLoad G R w a.val x + (t - w g) * spokeDirection G g x =
      terminalSourceLoad G R w a.val x + if x = G.dst g then c t - m (G.dst g) else 0
    by_cases hx : x = G.dst g <;> simp [hx, spokeDirection, c]
  rw [hfun]
  simpa only [mul_one] using hf.comp (w g) hc

/-- The deletion-to-contraction change in the normalized pair mass. -/
def spokePairDelta (g : E) [Fintype (ContractLabel G g)] (w : E → ℝ)
    (T : Finset V) (i j : T) : ℝ :=
  spokeDelta (W G (Function.update w g 0) T ∅ ∅) (spokeContractW G g w T ∅ ∅)
    (W G (Function.update w g 0) T {i.val, j.val} ∅) (spokeContractW G g w T {i.val, j.val} ∅)

/-- The common factor relating the derivative to the change in normalized
pair mass. -/
def spokePairScale (g : E) [Fintype (ContractLabel G g)] (w : E → ℝ) (T : Finset V) : ℝ :=
  W G (Function.update w g 0) T ∅ ∅ / spokeContractW G g w T ∅ ∅

omit [Fintype V] in
theorem spokePairDelta_comm (g : E) [Fintype (ContractLabel G g)] (w : E → ℝ)
    (T : Finset V) (i j : T) : spokePairDelta G g w T i j = spokePairDelta G g w T j i := by
  unfold spokePairDelta
  rw [Finset.pair_comm]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Setting a single spoke weight to zero preserves nonnegativity. -/
theorem zero_spoke_weight_nonneg (w : E → ℝ) (g : E) (hw : ∀ e, 0 ≤ w e) :
    ∀ e, 0 ≤ Function.update w g 0 e := by
  intro e
  by_cases h : e = g
  · subst e
    simpa only [Function.update_self] using (le_refl (0 : ℝ))
  · simpa only [Function.update_of_ne h] using hw e

omit [Fintype V] [DecidableEq V] in
theorem spokePairScale_pos (g : E) [Fintype (ContractLabel G g)] (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (T : Finset V) : 0 < spokePairScale G g w T :=
  div_pos (W_discrete_pos G _ (zero_spoke_weight_nonneg w g hw) T)
    (spokeContractW_discrete_pos G g w hw T)

omit [Fintype V] in
private theorem spokePairDelta_eq_scale_mul_deriv (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} (hdst : G.dst g ∉ T) (i j : T) {r : ℝ}
    (h : HasDerivAt (fun t : ℝ => spokePairRatio G (Function.update w g t) T i j) r 0) :
    spokePairDelta G g w T i j = spokePairScale G g w T * r := by
  let d := W G (Function.update w g 0) T ∅ ∅
  let e := spokeContractW G g w T ∅ ∅
  let b₀ := W G (Function.update w g 0) T {i.val, j.val} ∅
  let b₁ := spokeContractW G g w T {i.val, j.val} ∅
  have hd : 0 < d := W_discrete_pos G _ (zero_spoke_weight_nonneg w g hw) T
  have he : 0 < e := spokeContractW_discrete_pos G g w hw T
  have hinj := contractVertex_injOn G g (Or.inr hdst)
  have hp : ({i.val, j.val} : Finset V) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact i.property
    · rw [Finset.mem_singleton.1 hx]
      exact j.property
  have hb : HasDerivAt (fun t : ℝ => W G (Function.update w g t) T {i.val, j.val} ∅)
      b₁ 0 := by
    simpa only [b₁, spokeContractW] using
      hasDerivAt_W_update_contract G g w T _ _ hp (Finset.empty_subset _) hinj 0
  have hd' : HasDerivAt (fun t : ℝ => W G (Function.update w g t) T ∅ ∅)
      e 0 := by
    simpa only [e, spokeContractW] using
      hasDerivAt_W_update_contract G g w T _ _ (Finset.empty_subset _) (Finset.empty_subset _) hinj 0
  have hr : r = (b₁ * d - b₀ * e) / d ^ 2 := h.unique (hb.div hd' hd.ne')
  unfold spokePairDelta spokeDelta spokePairScale
  change b₁ / e - b₀ / d = (d / e) * r
  rw [hr]
  field_simp [hd.ne', he.ne']

/-- An off-source pair change is minus the response entry times the
common positive factor. -/
theorem spokePairDelta_eq_off {T : Finset V} {L R : Finset E} {g : E}
    [Fintype (ContractLabel G g)] (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {i j : T} (hij : i ≠ j) (hi : i.val ≠ G.src g) (hj : j.val ≠ G.src g) :
    spokePairDelta G g w T i j = spokePairScale G g w T *
      (-graphSpokeResponse G L R (Function.update w g 0) g T i j) := by
  apply spokePairDelta_eq_scale_mul_deriv G g w hw (hR g hg).2 i j
  simpa only [Function.update_idem, Function.update_self] using
    hasDerivAt_graphSpoke_pair_off G hg hL hR (Function.update w g 0)
      (zero_spoke_weight_nonneg w g hw) (update_spoke_weight_zero_outside hg hzero 0) hij hi hj

/-- A pair change at the source is the response row sum times the
common positive factor. -/
theorem spokePairDelta_eq_row {T : Finset V} {L R : Finset E} {g : E}
    [Fintype (ContractLabel G g)] (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {i a : T} (hia : i ≠ a) (ha : a.val = G.src g) :
    spokePairDelta G g w T i a = spokePairScale G g w T *
      (∑ j ∈ (Finset.univ : Finset T).erase a,
        graphSpokeResponse G L R (Function.update w g 0) g T i j) := by
  apply spokePairDelta_eq_scale_mul_deriv G g w hw (hR g hg).2 i a
  simpa only [Function.update_idem, Function.update_self] using
    hasDerivAt_graphSpoke_pair_row G hg hL hR (Function.update w g 0)
      (zero_spoke_weight_nonneg w g hw) (update_spoke_weight_zero_outside hg hzero 0) hia ha

end ForestCorrelations
