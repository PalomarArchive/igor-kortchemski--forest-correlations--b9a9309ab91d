module

public import ForestCorrelations.Kernel.Gradient
public import ForestCorrelations.Kernel.Choices.VertexRemoval
public import ForestCorrelations.Kernel.ResponseRow
public import ForestCorrelations.Forest.Orientation
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith

/-! # Entrywise signs for the load response under the vertex-removal identity -/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
variable (G : Network V E)

omit [Fintype V] [DecidableEq V] in
private def orientationComponentEquiv (pivot : V) (F : Finset E) :
    Component (orientAt G pivot) F ≃ Component G F := by
  let f : Component (orientAt G pivot) F → Component G F :=
    Quotient.lift (fun i => componentOf G F i) fun i j h =>
      (componentOf_eq_iff G F).mpr ((conn_orientAt G pivot F i j).mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro C D
    obtain ⟨i, rfl⟩ := componentOf_surjective (orientAt G pivot) F C
    obtain ⟨j, rfl⟩ := componentOf_surjective (orientAt G pivot) F D
    change componentOf G F i = componentOf G F j → _
    simp only [componentOf_eq_iff, conn_orientAt, imp_self]
  · intro C
    obtain ⟨i, rfl⟩ := componentOf_surjective G F C
    exact ⟨componentOf (orientAt G pivot) F i, rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem orientationComponentEquiv_apply (pivot : V) (F : Finset E) (x : V) :
    orientationComponentEquiv G pivot F (componentOf (orientAt G pivot) F x) = componentOf G F x := rfl

omit [DecidableEq V] in
private theorem componentLoad_orientAt (pivot : V) (F : Finset E) (m : V → ℝ)
    (C : Component (orientAt G pivot) F) :
    componentLoad (orientAt G pivot) F m C = componentLoad G F m (orientationComponentEquiv G pivot F C) := by
  unfold componentLoad
  apply Finset.sum_congr rfl
  intro i _
  rw [← orientationComponentEquiv_apply G pivot F i, Equiv.apply_eq_iff_eq]

private theorem erasedProd_eq_ite {ι : Type*} [Fintype ι] (a : ι) (f : ι → ℝ) :
    (∏ i ∈ (Finset.univ : Finset ι).erase a, f i) = ∏ i : ι, if i ≠ a then f i else 1 := by
  classical
  have hset : Finset.univ.erase a = (Finset.univ : Finset ι).filter (· ≠ a) := by
    ext i
    simp
  rw [hset, Finset.prod_filter]

private theorem componentProductWithout_orientAt (pivot : V) (F : Finset E) (m : V → ℝ) (x : V) :
    componentProductWithout (orientAt G pivot) F m x = componentProductWithout G F m x := by
  classical
  let q := orientationComponentEquiv G pivot F
  rw [componentProductWithout, componentProductWithout,
    erasedProd_eq_ite (componentOf (orientAt G pivot) F x) (fun C => 1 + componentLoad (orientAt G pivot) F m C),
    erasedProd_eq_ite (componentOf G F x) (fun C => 1 + componentLoad G F m C)]
  calc
    _ = ∏ C, (fun D => if D ≠ componentOf G F x then 1 + componentLoad G F m D else 1) (q C) := by
      apply Finset.prod_congr rfl
      intro C _
      rw [componentLoad_orientAt]
      change (if C ≠ componentOf (orientAt G pivot) F x then 1 + componentLoad G F m (q C) else 1) =
        (if q C ≠ componentOf G F x then 1 + componentLoad G F m (q C) else 1)
      rw [← orientationComponentEquiv_apply G pivot F x]
      exact if_congr (not_congr (q.apply_eq_iff_eq).symm) rfl rfl
    _ = _ := q.prod_comp (fun D => if D ≠ componentOf G F x then 1 + componentLoad G F m D else 1)

omit [Fintype V] [DecidableEq V] in
private theorem orientationForest_filter (pivot : V) (L : Finset E) :
    L.powerset.filter (IsForest (orientAt G pivot)) = L.powerset.filter (IsForest G) := by
  ext F
  simp only [Finset.mem_filter, isForest_orientAt]

/-- Every load denominator is unchanged by orienting the pivot's incident labels outwards. -/
theorem rho_orientAt (pivot : V) (L : Finset E) (w : E → ℝ) (m : V → ℝ) :
    rho (orientAt G pivot) L w m = rho G L w m := by
  simp only [rho, forestPolynomial_diagonal, orientationForest_filter]
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  simp only [componentLoad_orientAt]
  exact (orientationComponentEquiv G pivot F).prod_comp (fun C => 1 + componentLoad G F m C)

/-- Connectivity numerators are unchanged under the same change of orientations. -/
theorem S_orientAt (pivot : V) (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x y : V) :
    S (orientAt G pivot) L w m x y = S G L w m x y := by
  simp only [S, orientationForest_filter, conn_orientAt, componentProductWithout_orientAt]

@[simp] theorem forestKernel_orientAt (pivot : V) (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (x y : V) : forestKernel (orientAt G pivot) L w m x y = forestKernel G L w m x y := by
  rw [forestKernel, forestKernel, S_orientAt, rho_orientAt]

/-- Responses at the nonzero denominators used by the probability law are orientation invariant. -/
theorem kernelResponse_orientAt (pivot : V) (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u x y : V) (hρ : rho G L w m ≠ 0) :
    kernelResponse (orientAt G pivot) L w m u x y = kernelResponse G L w m u x y := by
  have hO : rho (orientAt G pivot) L w m ≠ 0 := by rwa [rho_orientAt]
  have h := hasDerivAt_forestKernel_update (orientAt G pivot) L w m u x y hO
  simp only [forestKernel_orientAt] at h
  exact neg_injective (h.unique (hasDerivAt_forestKernel_update G L w m u x y hρ))

/-- The exact vertex-removal kernel identity for an outward-oriented pivot. -/
def OutwardKernelRemoval : Prop :=
  ∀ (H : Network V E) (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x y : V),
    (∀ e ∈ L, H.dst e ≠ x) → y ≠ x → (∀ e, 0 ≤ w e) → (∀ i, 0 ≤ m i) →
    forestKernel H L w m x y =
      forestKernel H L w m x x * ∑ e ∈ vertexOutgoingLabels H L x,
        w e * forestKernel H (vertexDeletionLabels H L x) w (vertexRemovalLoad H L w m x) (H.dst e) y

private theorem rho_ne_zero_of_nonneg (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) : rho G L w m ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (one_le_rho G L w m hw hm)).ne'

private theorem forestKernel_nonneg (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (x y : V) :
    0 ≤ forestKernel G L w m x y :=
  div_nonneg (S_nonneg G L w m hw hm x y) (le_trans zero_le_one (one_le_rho G L w m hw hm))

private def moveKernelLoad (m : V → ℝ) (u : V) (t : ℝ) : V → ℝ :=
  Function.update m u (m u + t)

omit [Fintype V] in
@[simp] private theorem moveKernelLoad_zero (m : V → ℝ) (u : V) : moveKernelLoad m u 0 = m := by
  simp [moveKernelLoad]

omit [Fintype V] in
private theorem moveKernelLoad_nonneg (m : V → ℝ) (u : V) (t : ℝ)
    (hm : ∀ i, 0 ≤ m i) (ht : 0 ≤ t) (z : V) : 0 ≤ moveKernelLoad m u t z := by
  by_cases h : z = u
  · subst z
    simpa [moveKernelLoad] using add_nonneg (hm u) ht
  · simp [moveKernelLoad, h, hm]

omit [Fintype V] in
private theorem vertexRemovalLoad_move (L : Finset E) (w : E → ℝ) (x u : V) (m : V → ℝ) (t : ℝ) :
    vertexRemovalLoad G L w (moveKernelLoad m u t) x =
      if u = x then vertexRemovalLoad G L w m x else moveKernelLoad (vertexRemovalLoad G L w m x) u t := by
  by_cases hu : u = x
  · subst u
    funext z
    by_cases hz : z = x <;> simp [vertexRemovalLoad, moveKernelLoad, hz]
  · funext z
    by_cases hzu : z = u
    · subst z
      simp [vertexRemovalLoad, moveKernelLoad, hu, add_assoc]
    · by_cases hzx : z = x
      · subst z; simp [vertexRemovalLoad, moveKernelLoad, hu, Ne.symm hu]
      · simp [vertexRemovalLoad, moveKernelLoad, hu, hzu, hzx]

private theorem hasDerivAt_forestKernel_move (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u x y : V) (hρ : rho G L w m ≠ 0) :
    HasDerivAt (fun t : ℝ => forestKernel G L w (moveKernelLoad m u t) x y)
      (-kernelResponse G L w m u x y) 0 := by
  let f := fun t : ℝ => forestKernel G L w (Function.update m u t) x y
  let g := fun t : ℝ => m u + t
  have hf : HasDerivAt f (-kernelResponse G L w m u x y) (g 0) := by
    simpa [g] using hasDerivAt_forestKernel_update G L w m u x y hρ
  have hg : HasDerivAt g 1 0 := (hasDerivAt_id' 0).const_add (m u)
  simpa only [mul_one, Function.comp_def, f, g, moveKernelLoad] using hf.comp 0 hg

/-- Differentiate the outward vertex-removal identity along the nonnegative
half-line, so zero starting loads require no extension of the identity. -/
theorem kernelResponse_outward_recurrence (hrec : OutwardKernelRemoval (V := V) (E := E))
    (L : Finset E) (w : E → ℝ) (m : V → ℝ) (u x y : V)
    (hout : ∀ e ∈ L, G.dst e ≠ x) (hy : y ≠ x) (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) :
    kernelResponse G L w m u x y =
      let L₀ := vertexDeletionLabels G L x
      let m₀ := vertexRemovalLoad G L w m x
      let T := vertexOutgoingLabels G L x
      kernelResponse G L w m u x x * (∑ e ∈ T, w e * forestKernel G L₀ w m₀ (G.dst e) y) +
        forestKernel G L w m x x * ∑ e ∈ T, w e *
          (if u = x then 0 else kernelResponse G L₀ w m₀ u (G.dst e) y) := by
  let L₀ := vertexDeletionLabels G L x
  let m₀ := vertexRemovalLoad G L w m x
  let T := vertexOutgoingLabels G L x
  let D := fun t => forestKernel G L w (moveKernelLoad m u t) x x
  let A := fun t => ∑ e ∈ T, w e * forestKernel G L₀ w (vertexRemovalLoad G L w (moveKernelLoad m u t) x) (G.dst e) y
  let r := fun e => if u = x then 0 else kernelResponse G L₀ w m₀ u (G.dst e) y
  have hρ := rho_ne_zero_of_nonneg G L w m hw hm
  have hρ₀ := rho_ne_zero_of_nonneg G L₀ w m₀ hw (vertexRemovalLoad_nonneg G L w m x hw hm)
  have hD : HasDerivAt D (-kernelResponse G L w m u x x) 0 := hasDerivAt_forestKernel_move G L w m u x x hρ
  have hterms (e : E) :
      HasDerivAt (fun t => forestKernel G L₀ w
        (vertexRemovalLoad G L w (moveKernelLoad m u t) x) (G.dst e) y) (-(r e)) 0 := by
    simp only [vertexRemovalLoad_move, r]
    by_cases h : u = x
    · simpa only [ite_eq_left h, neg_zero] using hasDerivAt_const (0 : ℝ)
        (forestKernel G L₀ w m₀ (G.dst e) y)
    · simpa only [ite_eq_right h] using hasDerivAt_forestKernel_move G L₀ w m₀ u (G.dst e) y hρ₀
  have hA : HasDerivAt A (-(∑ e ∈ T, w e * r e)) 0 := by
    have hsum := HasDerivAt.fun_sum (u := T) fun e _ => (hterms e).const_mul (w e)
    simpa only [A, mul_neg, Finset.sum_neg_distrib] using hsum
  have hproduct := HasDerivAt.mul hD hA
  have hproduct' := hproduct.hasDerivWithinAt (s := Set.Ici 0)
  have hrecAt (t : ℝ) (ht : t ∈ Set.Ici 0) :
      forestKernel G L w (moveKernelLoad m u t) x y = D t * A t :=
    hrec G L w (moveKernelLoad m u t) x y hout hy hw (moveKernelLoad_nonneg m u t hm ht)
  have hright := hproduct'.congr_of_mem hrecAt (Set.self_mem_Ici : (0 : ℝ) ∈ Set.Ici 0)
  have hleft := (hasDerivAt_forestKernel_move G L w m u x y hρ).hasDerivWithinAt (s := Set.Ici 0)
  have hdiff := (hleft.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hright.derivWithin (uniqueDiffWithinAt_Ici _))
  simp only [D, A, moveKernelLoad_zero] at hdiff
  change kernelResponse G L w m u x y = _ * (∑ e ∈ T, w e * forestKernel G L₀ w m₀ (G.dst e) y) +
    forestKernel G L w m x x * ∑ e ∈ T, w e * r e
  linarith

omit [Fintype V] [DecidableEq V] in
private theorem conn_eq_of_unincident {L : Finset E} {x y : V}
    (hL : ∀ e ∈ L, G.src e ≠ x ∧ G.dst e ≠ x) (hxy : Conn G L x y) : x = y := by
  have hInvariance (a b : V) (hab : Conn G L a b) : a = x ↔ b = x := by
    induction hab with
    | rel a b h =>
      obtain ⟨e, he, hab⟩ := h
      obtain ⟨hs, hd⟩ := hL e he
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hs, hd]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ((hInvariance x y hxy).mp rfl).symm

/-- If no available label touches the pivot, every off-diagonal entry in that
row has zero numerator and zero response. -/
theorem kernelResponse_zero_of_unincident (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u x y : V) (hy : y ≠ x) (hL : ∀ e ∈ L, G.src e ≠ x ∧ G.dst e ≠ x) :
    kernelResponse G L w m u x y = 0 := by
  have hnot (F : Finset E) (hF : F ∈ L.powerset.filter (IsForest G)) : ¬ Conn G F x y :=
    fun h => hy ((conn_eq_of_unincident G
      (fun e he => hL e ((Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) he)) h).symm)
  have hS : S G L w m x y = 0 := by
    apply Finset.sum_eq_zero
    intro F hF
    simp [hnot F hF]
  have hs : numeratorSlope G L w m u x y = 0 := by
    apply Finset.sum_eq_zero
    intro F hF
    simp [hnot F hF]
  simp [kernelResponse, hS, hs]

omit [Fintype V] [DecidableEq V] in
private theorem mem_outgoing_iff {L : Finset E} {x : V} {e : E} :
    e ∈ vertexOutgoingLabels G L x ↔ e ∈ L ∧ G.src e = x := Finset.mem_filter

omit [Fintype V] [DecidableEq V] in
private theorem mem_deletion_iff {L : Finset E} {x : V} {e : E} :
    e ∈ vertexDeletionLabels G L x ↔ e ∈ L ∧ G.src e ≠ x ∧ G.dst e ≠ x := Finset.mem_filter

/-- Entrywise nonnegativity and the common-component strict positivity of the
load response, by induction on the number of available labelled edges. -/
theorem kernelResponse_nonneg_and_pos_of_outwardRemoval
    (hrec : OutwardKernelRemoval (V := V) (E := E)) (L : Finset E) (w : E → ℝ)
    (m : V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (u x y : V) :
    0 ≤ kernelResponse G L w m u x y ∧
      (Conn G (L.filter (fun e => 0 < w e)) u x →
       Conn G (L.filter (fun e => 0 < w e)) x y →
       0 < kernelResponse G L w m u x y) := by
  classical
  have aux (n : ℕ) : ∀ (H : Network V E) (I : Finset E), I.card = n →
      ∀ (w : E → ℝ) (m : V → ℝ), (∀ e, 0 ≤ w e) → (∀ i, 0 ≤ m i) → ∀ u x y : V,
      0 ≤ kernelResponse H I w m u x y ∧
        (Conn H (I.filter (fun e => 0 < w e)) u x →
         Conn H (I.filter (fun e => 0 < w e)) x y →
         0 < kernelResponse H I w m u x y) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H I hcard w m hw hm u x y
      by_cases hy : y = x
      · subst y
        exact ⟨le_trans (sq_nonneg _) (kernelResponse_diagonal_ge_forestKernel_sq H I w m u x hw hm),
          fun hux _ => kernelResponse_diagonal_pos_of_positive_conn H I w m u x hw hm hux⟩
      · let J := orientAt H x
        let I₀ := vertexDeletionLabels J I x
        let T := vertexOutgoingLabels J I x
        let m₀ := vertexRemovalLoad J I w m x
        let P := I.filter fun e => 0 < w e
        have hρ := rho_ne_zero_of_nonneg H I w m hw hm
        have hO : ∀ e ∈ I, J.dst e ≠ x := fun e _ => orientAt_dst_ne H x e
        have hK : kernelResponse J I w m u x y = kernelResponse H I w m u x y :=
          kernelResponse_orientAt H x I w m u x y hρ
        change 0 ≤ kernelResponse H I w m u x y ∧
          (Conn H P u x → Conn H P x y → 0 < kernelResponse H I w m u x y)
        rw [← hK, ← conn_orientAt H x P u x, ← conn_orientAt H x P x y]
        change 0 ≤ kernelResponse J I w m u x y ∧
          (Conn J P u x → Conn J P x y → 0 < kernelResponse J I w m u x y)
        by_cases hT : T.Nonempty
        · obtain ⟨e, he⟩ := hT
          have he' : e ∈ I ∧ J.src e = x := (mem_outgoing_iff J).mp he
          have hsmall : I₀.card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun f hf => ((mem_deletion_iff J).mp hf).1, ?_⟩
            intro hEq
            have he0 : e ∈ I₀ := hEq ▸ he'.1
            exact ((mem_deletion_iff J).mp he0).2.1 he'.2
          have hm₀ : ∀ z, 0 ≤ m₀ z := vertexRemovalLoad_nonneg J I w m x hw hm
          let A := ∑ e ∈ T, w e * forestKernel J I₀ w m₀ (J.dst e) y
          let D := forestKernel J I w m x x
          let B := ∑ e ∈ T, w e * (if u = x then 0 else kernelResponse J I₀ w m₀ u (J.dst e) y)
          have hA : 0 ≤ A := Finset.sum_nonneg fun e _ =>
            mul_nonneg (hw e) (forestKernel_nonneg J I₀ w m₀ hw hm₀ _ _)
          have hD : 0 ≤ D := forestKernel_nonneg J I w m hw hm x x
          have hB : 0 ≤ B := by
            apply Finset.sum_nonneg
            intro e _
            apply mul_nonneg (hw e)
            split
            · exact le_rfl
            · exact (ih _ hsmall J I₀ rfl w m₀ hw hm₀ u (J.dst e) y).1
          have hrecK : kernelResponse J I w m u x y = kernelResponse J I w m u x x * A + D * B :=
            kernelResponse_outward_recurrence J hrec I w m u x y hO hy hw hm
          rw [hrecK]
          refine ⟨add_nonneg (mul_nonneg ?_ hA) (mul_nonneg hD hB), ?_⟩
          · exact le_trans (sq_nonneg _) (kernelResponse_diagonal_ge_forestKernel_sq J I w m u x hw hm)
          · intro hux hxy
            have hxy_pos := (forestKernel_pos_iff_positive_conn J I hw hm x y).mpr hxy
            have hrecM : forestKernel J I w m x y = D * A := hrec J I w m x y hO hy hw hm
            have hA_pos := pos_of_mul_pos_right (hrecM ▸ hxy_pos) hD
            have hdiag := kernelResponse_diagonal_pos_of_positive_conn J I w m u x hw hm hux
            exact add_pos_of_pos_of_nonneg (mul_pos hdiag hA_pos) (mul_nonneg hD hB)
        · have hNo : ∀ e ∈ I, J.src e ≠ x ∧ J.dst e ≠ x := by
            intro e he
            refine ⟨fun hsrc => hT ⟨e, (mem_outgoing_iff J).mpr ⟨he, hsrc⟩⟩, hO e he⟩
          rw [kernelResponse_zero_of_unincident J I w m u x y hy hNo]
          refine ⟨le_rfl, ?_⟩
          intro _ hxy
          have hxy' : Conn J I x y := conn_mono J (Finset.filter_subset _ _) hxy
          exact (hy (conn_eq_of_unincident J hNo hxy').symm).elim
  exact aux L.card G L rfl w m hw hm u x y

/-- If the two observed vertices are in distinct positive components, the
response entry vanishes. Every forest term connecting them has zero weight. -/
theorem kernelResponse_zero_of_not_positive_conn (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u x y : V) (hw : ∀ e, 0 ≤ w e) (hxy : ¬ Conn G (L.filter (fun e => 0 < w e)) x y) :
    kernelResponse G L w m u x y = 0 := by
  classical
  have hz (F : Finset E) (hF : F ∈ L.powerset.filter (IsForest G)) (h : Conn G F x y) :
      ∏ e ∈ F, w e = 0 := by
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hzero : ∃ e ∈ F, w e = 0 := by
      by_contra! hpos
      apply hxy
      refine conn_mono G (fun e he => Finset.mem_filter.mpr ⟨hsub he, ?_⟩) h
      exact lt_of_le_of_ne (hw e) (Ne.symm (hpos e he))
    obtain ⟨e, he, he0⟩ := hzero
    exact Finset.prod_eq_zero he he0
  have hS : S G L w m x y = 0 := by
    apply Finset.sum_eq_zero
    intro F hF
    by_cases h : Conn G F x y <;> simp [h, hz F hF]
  have hs : numeratorSlope G L w m u x y = 0 := by
    apply Finset.sum_eq_zero
    intro F hF
    by_cases h : Conn G F x y <;> simp [h, hz F hF]
  simp [kernelResponse, hS, hs]

/-- The differentiated row sum and positive semidefiniteness give the converse
strictness statement without a separate component factorization. -/
theorem kernelResponse_pos_iff_of_outwardRemoval_of_row
    (hrec : OutwardKernelRemoval (V := V) (E := E)) (L : Finset E) (w : E → ℝ)
    (m : V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (u x y : V)
    (hrow : Matrix.mulVec (kernelResponse G L w m u) m x +
      kernelResponse G L w m u x x = forestKernel G L w m x u) :
    0 < kernelResponse G L w m u x y ↔
      Conn G (L.filter (fun e => 0 < w e)) u x ∧ Conn G (L.filter (fun e => 0 < w e)) x y := by
  constructor
  · intro hpos
    have hweak (a b : V) : 0 ≤ kernelResponse G L w m u a b :=
      (kernelResponse_nonneg_and_pos_of_outwardRemoval G hrec L w m hw hm u a b).1
    have hdiag : 0 < kernelResponse G L w m u x x := by
      by_contra! hle
      have hzero := le_antisymm hle (hweak x x)
      have hsq := Kernel.ResponseAlgebra.offDiagonal_sq_le_of_posSemidef
        (kernelResponse_posSemidef G L w m u hw) x y
      rw [hzero, zero_mul] at hsq
      exact (not_le_of_gt (sq_pos_of_pos hpos)) hsq
    have hsum : 0 ≤ Matrix.mulVec (kernelResponse G L w m u) m x := by
      change 0 ≤ ∑ j : V, kernelResponse G L w m u x j * m j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hweak x j) (hm j)
    have hkernel : 0 < forestKernel G L w m x u :=
      hrow ▸ add_pos_of_nonneg_of_pos hsum hdiag
    refine ⟨conn_symm G ((forestKernel_pos_iff_positive_conn G L hw hm x u).mp hkernel), ?_⟩
    by_contra hneg
    exact hpos.ne' (kernelResponse_zero_of_not_positive_conn G L w m u x y hw hneg)
  · rintro ⟨hux, hxy⟩
    exact (kernelResponse_nonneg_and_pos_of_outwardRemoval G hrec L w m hw hm u x y).2 hux hxy

/-- After vertex-removal recursion is supplied, the response is strictly
positive exactly on common positive components. -/
theorem kernelResponse_pos_iff_of_outwardRemoval
    (hrec : OutwardKernelRemoval (V := V) (E := E)) (L : Finset E) (w : E → ℝ)
    (m : V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (u x y : V) :
    0 < kernelResponse G L w m u x y ↔
      Conn G (L.filter (fun e => 0 < w e)) u x ∧ Conn G (L.filter (fun e => 0 < w e)) x y := by
  apply kernelResponse_pos_iff_of_outwardRemoval_of_row G hrec L w m hw hm u x y
  exact (forestKernel_eq_response_mul_add_diag G L w m u x (rho_ne_zero_of_nonneg G L w m hw hm)).symm
/-- The vertex-removal identity obtained by counting the two families of spokes. -/
theorem outwardKernelRemoval : OutwardKernelRemoval (V := V) (E := E) := by
  intro H L w m x y hout hy hw hm
  exact forestKernel_vertexRemoval H L w m hy hout hw hm

/-- Every entry of the load response is nonnegative. -/
theorem kernelResponse_nonneg (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (u x y : V) :
    0 ≤ kernelResponse G L w m u x y :=
  (kernelResponse_nonneg_and_pos_of_outwardRemoval G outwardKernelRemoval L w m hw hm u x y).1

/-- The load response is strictly positive exactly on a common positive component. -/
theorem kernelResponse_pos_iff_positive_conn (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (u x y : V) :
    0 < kernelResponse G L w m u x y ↔
      Conn G (L.filter (fun e => 0 < w e)) u x ∧ Conn G (L.filter (fun e => 0 < w e)) x y :=
  kernelResponse_pos_iff_of_outwardRemoval G outwardKernelRemoval L w m hw hm u x y

/-- Proposition 2.6. For a change in one load, the negative response is
positive semidefinite and entrywise nonnegative, and an entry is strictly
positive exactly when the three vertices are in the same positive component. -/
theorem kernelResponse_properties (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (u : V) :
    (kernelResponse G L w m u).PosSemidef ∧
      (∀ x y, HasDerivAt (fun t : ℝ => forestKernel G L w (Function.update m u t) x y)
        (-kernelResponse G L w m u x y) (m u)) ∧
      (∀ x y, 0 ≤ kernelResponse G L w m u x y) ∧
      (∀ x y, 0 < kernelResponse G L w m u x y ↔
        Conn G (L.filter (fun e => 0 < w e)) u x ∧ Conn G (L.filter (fun e => 0 < w e)) x y) :=
  ⟨kernelResponse_posSemidef G L w m u hw,
    fun x y => hasDerivAt_forestKernel_update G L w m u x y (rho_ne_zero_of_nonneg G L w m hw hm),
    kernelResponse_nonneg G L w m hw hm u,
    kernelResponse_pos_iff_positive_conn G L w m hw hm u⟩

end ForestCorrelations

end
