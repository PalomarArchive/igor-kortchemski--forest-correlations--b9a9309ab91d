module

public import ForestCorrelations.Terminal.GraphSpoke
import ForestCorrelations.Kernel.ResponseSigns
import all ForestCorrelations.Terminal.ResponseMatrix
import Mathlib.Tactic.Ring

/-!
# Signs of the graph spoke corrections

The response matrix on the terminals other than the spoke's source gives
the two correction signs in the normalized spoke updates.
-/

public section

noncomputable section
open scoped Classical
namespace ForestCorrelations

universe u v k
variable {V : Type u} {E : Type v} {I : Type k} [Fintype V] [DecidableEq V] [Fintype E]
variable (G : Network V E)

open Terminal.ResponseMatrix
open Matrix

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem source_ne_of_ne {T : Finset V} {a i : T} {g : E}
    (hi : i ≠ a) (ha : a.val = G.src g) : i.val ≠ G.src g :=
  fun h => hi (Subtype.ext (h.trans ha.symm))

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem sourceFamily_nonneg (R : Finset E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (T : Finset V) (i : T) (x : V) : 0 ≤ spokeSourceFamily G R w T i x :=
  Finset.sum_nonneg fun e _ => hw e

omit [Fintype E] in
private theorem graphSpokeKernel_properties (L R : Finset E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (g : E) :
    let K := kernelResponse G L w (spokeVertexLoad G R w) (G.dst g)
    K.PosSemidef ∧ (∀ x y, 0 ≤ K x y) := by
  have hm := spokeVertexLoad_nonneg G R hw
  exact ⟨kernelResponse_posSemidef G L w _ (G.dst g) hw,
    kernelResponse_nonneg G L w _ hw hm (G.dst g)⟩

omit [Fintype E] in
private theorem graphSpokeKernel_pos_of_conn {L R : Finset E} {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {g : E} (hgL : g ∉ L) {x y : V}
    (hx : Conn G (L.filter (fun e => 0 < w e)) (G.dst g) x)
    (hy : Conn G (L.filter (fun e => 0 < w e)) (G.dst g) y) :
    0 < kernelResponse G L (Function.update w g 0)
      (spokeVertexLoad G R (Function.update w g 0)) (G.dst g) x y := by
  have hw₀ := zero_spoke_weight_nonneg w g hw
  have hm := spokeVertexLoad_nonneg G R hw₀
  rw [kernelResponse_pos_iff_positive_conn G L _ _ hw₀ hm]
  have hFilter : L.filter (fun e => 0 < Function.update w g 0 e) = L.filter (fun e => 0 < w e) := by
    apply Finset.filter_congr
    intro e he
    have hne : e ≠ g := fun h => hgL (h ▸ he)
    rw [Function.update_of_ne hne]
  rw [hFilter]
  exact ⟨hx, conn_trans G (conn_symm G hx) hy⟩

omit [DecidableEq V] [Fintype E] in
private theorem diagonalCorrection_pos_of_witness {K : Matrix V V ℝ} {η : I → V → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hη : ∀ i x, 0 ≤ η i x) {i : I} {x : V}
    (hx : 0 < η i x) (hxx : 0 < K x x) : 0 < diagonalCorrection K η i i := by
  simp only [diagonalCorrection, ↓reduceIte]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hη i y) (hK y y))
    ⟨x, Finset.mem_univ _, mul_pos hx hxx⟩

omit [DecidableEq V] [Fintype E] in
private theorem responseMatrix_off_pos_of_witness {K : Matrix V V ℝ} {η : I → V → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hη : ∀ i x, 0 ≤ η i x) {i j : I} (hij : i ≠ j)
    {x y : V} (hx : 0 < η i x) (hy : 0 < η j y) (hxy : 0 < K x y) :
    0 < responseMatrix K η i j := by
  rw [responseMatrix, Matrix.add_apply, diagonalCorrection, ite_eq_right hij, add_zero,
    bilinearCompression_apply, dotProduct]
  apply Finset.sum_pos'
  · intro z _
    exact mul_nonneg (hη i z) (Finset.sum_nonneg fun t _ => mul_nonneg (hK z t) (hη j t))
  · refine ⟨x, Finset.mem_univ _, mul_pos hx (Finset.sum_pos' ?_ ?_)⟩
    · exact fun t _ => mul_nonneg (hK x t) (hη j t)
    · exact ⟨y, Finset.mem_univ _, mul_pos hxy hy⟩

omit [DecidableEq V] [Fintype E] in
private theorem responseMatrix_restrict (K : Matrix V V ℝ) (η : I → V → ℝ)
    (S : Finset I) (i j : S) :
    responseMatrix K (fun a : S => η a.val) i j = responseMatrix K η i.val j.val := by
  rw [responseMatrix, responseMatrix, Matrix.add_apply, Matrix.add_apply,
    bilinearCompression_apply, bilinearCompression_apply, diagonalCorrection, diagonalCorrection]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte]
  · rw [ite_eq_right h, ite_eq_right (fun hval => h (Subtype.ext hval))]

omit [DecidableEq V] [Fintype E] in
private theorem secondElementary_erase_nonneg [Fintype I] [DecidableEq I] {K : Matrix V V ℝ} {η : I → V → ℝ}
    (hK : K.PosSemidef) (hK₀ : ∀ x y, 0 ≤ K x y) (hη : ∀ i x, 0 ≤ η i x)
    {a b c : I} (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c) :
    0 ≤ secondElementary (∑ j ∈ (Finset.univ : Finset I).erase a, responseMatrix K η b j)
      (∑ j ∈ (Finset.univ : Finset I).erase a, responseMatrix K η c j)
      (-responseMatrix K η b c) := by
  let S := (Finset.univ : Finset I).erase a
  let b' : S := ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
  let c' : S := ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩
  let η' : S → V → ℝ := fun i => η i.val
  have hη' : ∀ i x, 0 ≤ η' i x := fun i x => hη i.val x
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  simpa only [η', responseMatrix_restrict, b', c', Finset.sum_coe_sort, S] using
    secondElementary_rowSum_nonneg (responseMatrix_posSemidef hK hη')
      (responseMatrix_entry_nonneg hK₀ hη') hbc'

omit [DecidableEq V] [Fintype E] in
private theorem secondElementary_erase_pos [Fintype I] [DecidableEq I] {K : Matrix V V ℝ} {η : I → V → ℝ}
    (hK : K.PosSemidef) (hK₀ : ∀ x y, 0 ≤ K x y) (hη : ∀ i x, 0 ≤ η i x)
    {a b c : I} (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c)
    (hbb : 0 < diagonalCorrection K η b b) (hcc : 0 < diagonalCorrection K η c c) :
    0 < secondElementary (∑ j ∈ (Finset.univ : Finset I).erase a, responseMatrix K η b j)
      (∑ j ∈ (Finset.univ : Finset I).erase a, responseMatrix K η c j)
      (-responseMatrix K η b c) := by
  let S := (Finset.univ : Finset I).erase a
  let b' : S := ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
  let c' : S := ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩
  let η' : S → V → ℝ := fun i => η i.val
  have hη' : ∀ i x, 0 ≤ η' i x := fun i x => hη i.val x
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  have hbb' : 0 < diagonalCorrection K η' b' b' := by
    simpa only [diagonalCorrection, ↓reduceIte, η', b'] using hbb
  have hcc' : 0 < diagonalCorrection K η' c' c' := by
    simpa only [diagonalCorrection, ↓reduceIte, η', c'] using hcc
  simpa only [η', responseMatrix_restrict, b', c', Finset.sum_coe_sort, S] using
    responseMatrix_secondElementary_pos hK hK₀ hη' hbc' hbb' hcc'

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem spokeE2_mul (s x y z : ℝ) :
    spokeE2 (s * x) (s * y) (s * z) = s ^ 2 * secondElementary x y z := by
  unfold spokeE2 secondElementary
  ring

/-- The triple correction is weakly nonnegative for a spoke with nonnegative
background weights. -/
theorem spokePairDelta_triple_nonneg {T : Finset V} {L R : Finset E} {g : E}
    [Fintype (ContractLabel G g)] (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {a b c : T} (ha : a.val = G.src g) (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c) :
    0 ≤ spokeE2 (spokePairDelta G g w T a b) (spokePairDelta G g w T a c)
      (spokePairDelta G g w T b c) := by
  rw [spokePairDelta_comm G g w T a b, spokePairDelta_comm G g w T a c,
    spokePairDelta_eq_row G hg hL hR w hw hzero hb ha,
    spokePairDelta_eq_row G hg hL hR w hw hzero hc ha,
    spokePairDelta_eq_off G hg hL hR w hw hzero hbc
      (source_ne_of_ne G hb ha) (source_ne_of_ne G hc ha), spokeE2_mul]
  have hw₀ := zero_spoke_weight_nonneg w g hw
  obtain ⟨hK, hK₀⟩ := graphSpokeKernel_properties G L R hw₀ g
  exact mul_nonneg (sq_nonneg _) (secondElementary_erase_nonneg hK hK₀
    (sourceFamily_nonneg G R hw₀ T) hb hc hbc)

/-- Two positive source loads on the component reached by the changed
spoke make the triple correction strictly positive. -/
theorem spokePairDelta_triple_pos {T : Finset V} {L R : Finset E} {g : E}
    [Fintype (ContractLabel G g)] (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {a b c : T} (ha : a.val = G.src g) (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c)
    (hbx : ∃ x, 0 < spokeSourceFamily G R (Function.update w g 0) T b x ∧
      Conn G (L.filter (fun e => 0 < w e)) (G.dst g) x)
    (hcy : ∃ y, 0 < spokeSourceFamily G R (Function.update w g 0) T c y ∧
      Conn G (L.filter (fun e => 0 < w e)) (G.dst g) y) :
    0 < spokeE2 (spokePairDelta G g w T a b) (spokePairDelta G g w T a c)
      (spokePairDelta G g w T b c) := by
  rw [spokePairDelta_comm G g w T a b, spokePairDelta_comm G g w T a c,
    spokePairDelta_eq_row G hg hL hR w hw hzero hb ha,
    spokePairDelta_eq_row G hg hL hR w hw hzero hc ha,
    spokePairDelta_eq_off G hg hL hR w hw hzero hbc
      (source_ne_of_ne G hb ha) (source_ne_of_ne G hc ha), spokeE2_mul]
  have hw₀ := zero_spoke_weight_nonneg w g hw
  obtain ⟨hK, hK₀⟩ := graphSpokeKernel_properties G L R hw₀ g
  obtain ⟨x, hx, hxC⟩ := hbx
  obtain ⟨y, hy, hyC⟩ := hcy
  have hgL : g ∉ L := fun he => (hL g he).1 (hR g hg).1
  have hη := sourceFamily_nonneg G R hw₀ T
  have hxx := graphSpokeKernel_pos_of_conn (R := R) G hw hgL hxC hxC
  have hyy := graphSpokeKernel_pos_of_conn (R := R) G hw hgL hyC hyC
  exact mul_pos (pow_pos (spokePairScale_pos G g w hw T) _)
    (secondElementary_erase_pos hK hK₀ hη hb hc hbc
      (diagonalCorrection_pos_of_witness hK₀ hη hx hxx)
      (diagonalCorrection_pos_of_witness hK₀ hη hy hyy))

/-- The two-pair correction product is weakly nonpositive for a spoke
with nonnegative background weights. -/
theorem spokePairDelta_twoPair_nonpos {T : Finset V} {L R : Finset E} {g : E}
    [Fintype (ContractLabel G g)] (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {a b c d : T} (ha : a.val = G.src g) (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) (hcd : c ≠ d) :
    spokePairDelta G g w T a b * spokePairDelta G g w T c d ≤ 0 := by
  rw [spokePairDelta_comm G g w T a b, spokePairDelta_eq_row G hg hL hR w hw hzero hb ha,
    spokePairDelta_eq_off G hg hL hR w hw hzero hcd
      (source_ne_of_ne G hc ha) (source_ne_of_ne G hd ha)]
  have hw₀ := zero_spoke_weight_nonneg w g hw
  have hK₀ := (graphSpokeKernel_properties G L R hw₀ g).2
  have hQ (i j : T) : 0 ≤ graphSpokeResponse G L R (Function.update w g 0) g T i j :=
    responseMatrix_entry_nonneg hK₀ (sourceFamily_nonneg G R hw₀ T) i j
  have hs := (spokePairScale_pos G g w hw T).le
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (Finset.sum_nonneg fun j _ => hQ b j))
    (mul_nonpos_of_nonneg_of_nonpos hs (neg_nonpos.mpr (hQ c d)))

/-- Three positive source loads on the component reached by the changed
spoke make the two-pair correction product strictly negative. -/
theorem spokePairDelta_twoPair_neg {T : Finset V} {L R : Finset E} {g : E}
    [Fintype (ContractLabel G g)] (hg : g ∈ R)
    (hL : ∀ e ∈ L, G.src e ∉ T ∧ G.dst e ∉ T)
    (hR : ∀ e ∈ R, G.src e ∈ T ∧ G.dst e ∉ T)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hzero : ∀ e ∉ L ∪ R, w e = 0)
    {a b c d : T} (ha : a.val = G.src g) (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) (hcd : c ≠ d)
    (hbx : ∃ x, 0 < spokeSourceFamily G R (Function.update w g 0) T b x ∧
      Conn G (L.filter (fun e => 0 < w e)) (G.dst g) x)
    (hcy : ∃ y, 0 < spokeSourceFamily G R (Function.update w g 0) T c y ∧
      Conn G (L.filter (fun e => 0 < w e)) (G.dst g) y)
    (hdz : ∃ z, 0 < spokeSourceFamily G R (Function.update w g 0) T d z ∧
      Conn G (L.filter (fun e => 0 < w e)) (G.dst g) z) :
    spokePairDelta G g w T a b * spokePairDelta G g w T c d < 0 := by
  rw [spokePairDelta_comm G g w T a b, spokePairDelta_eq_row G hg hL hR w hw hzero hb ha,
    spokePairDelta_eq_off G hg hL hR w hw hzero hcd
      (source_ne_of_ne G hc ha) (source_ne_of_ne G hd ha)]
  have hw₀ := zero_spoke_weight_nonneg w g hw
  have hK₀ := (graphSpokeKernel_properties G L R hw₀ g).2
  have hη := sourceFamily_nonneg G R hw₀ T
  have hQ (i j : T) : 0 ≤ graphSpokeResponse G L R (Function.update w g 0) g T i j :=
    responseMatrix_entry_nonneg hK₀ hη i j
  obtain ⟨x, hx, hxC⟩ := hbx
  obtain ⟨y, hy, hyC⟩ := hcy
  obtain ⟨z, hz, hzC⟩ := hdz
  have hgL : g ∉ L := fun he => (hL g he).1 (hR g hg).1
  have hxx := graphSpokeKernel_pos_of_conn (R := R) G hw hgL hxC hxC
  have hyz := graphSpokeKernel_pos_of_conn (R := R) G hw hgL hyC hzC
  have hbb : 0 < graphSpokeResponse G L R (Function.update w g 0) g T b b :=
    add_pos_of_nonneg_of_pos (bilinearCompression_entry_nonneg hK₀ hη b b)
      (diagonalCorrection_pos_of_witness hK₀ hη hx hxx)
  have hcd' : 0 < graphSpokeResponse G L R (Function.update w g 0) g T c d :=
    responseMatrix_off_pos_of_witness hK₀ hη hcd hy hz hyz
  have hrow : 0 < ∑ j ∈ (Finset.univ : Finset T).erase a,
      graphSpokeResponse G L R (Function.update w g 0) g T b j :=
    Finset.sum_pos' (fun j _ => hQ b j) ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, hbb⟩
  have hs := spokePairScale_pos G g w hw T
  exact mul_neg_of_pos_of_neg (mul_pos hs hrow) (mul_neg_of_pos_of_neg hs (neg_lt_zero.mpr hcd'))

end ForestCorrelations
