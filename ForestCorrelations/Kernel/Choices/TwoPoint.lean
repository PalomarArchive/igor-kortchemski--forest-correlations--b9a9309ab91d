module

public import ForestCorrelations.Kernel.Choices

/-!
# Two-point numerator for a network with spokes

A pair of old vertices connects without reaching the new vertex exactly when
it connects in the old forest and its common component receives no spoke.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The event that two old vertices connect and avoid the root leaves their
common component untouched by the selected spokes. -/
theorem conn_union_spokes_avoid_root_iff {F S : Finset E} {root x y : V}
    (hF : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root) (hS : ∀ e ∈ S, G.src e = root)
    (hx : x ≠ root) :
    (Conn G (F ∪ S) x y ∧ ¬ Conn G (F ∪ S) x root) ↔
      Conn G F x y ∧ ∀ e ∈ S, componentOf G F (G.dst e) ≠ componentOf G F x := by
  have hroot : Conn G (F ∪ S) x root ↔ SpokeAttached G F S root x := by
    rw [conn_union_spokes_iff G hF hS]
    constructor
    · rintro (hc | ⟨ha, _⟩)
      · exact Or.inl ((conn_root_iff_of_avoids G hF hc).mpr rfl)
      · exact ha
    · exact fun ha => Or.inr ⟨ha, Or.inl rfl⟩
  rw [hroot]
  constructor
  · rintro ⟨hxy, ha⟩
    refine ⟨?_, fun e he hc => ha (Or.inr ⟨e, he, (componentOf_eq_iff G F).mp hc⟩)⟩
    exact ((conn_union_spokes_iff G hF hS).mp hxy).elim id (fun h => (ha h.1).elim)
  · rintro ⟨hxy, ha⟩
    refine ⟨conn_mono G Finset.subset_union_left hxy, ?_⟩
    rintro (heq | ⟨e, he, hc⟩)
    · exact hx heq
    · exact ha e he ((componentOf_eq_iff G F).mpr hc)

section FiberOmission

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- If one fiber is required to remain untouched, its factor is omitted. -/
theorem sum_prod_injOn_avoid_fiber (L : Finset E) (p : E → ι) (omitIndex : ι) (w : E → R) :
    ∑ S ∈ L.powerset.filter (fun (S : Finset E) => Set.InjOn p (S : Set E) ∧
      ∀ e ∈ S, p e ≠ omitIndex), ∏ e ∈ S, w e =
      ∏ i ∈ (Finset.univ : Finset ι).erase omitIndex, (1 + ∑ e ∈ L.filter (fun e => p e = i), w e) := by
  classical
  let rest := L.filter (fun e => p e ≠ omitIndex)
  have hfilter : L.powerset.filter (fun (S : Finset E) => Set.InjOn p (S : Set E) ∧
      ∀ e ∈ S, p e ≠ omitIndex) = rest.powerset.filter
        (fun (S : Finset E) => Set.InjOn p (S : Set E)) := by
    ext S
    simp only [rest, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hL, hInj, hnot⟩
      exact ⟨fun _ he => Finset.mem_filter.mpr ⟨hL he, hnot _ he⟩, hInj⟩
    · rintro ⟨hL, hInj⟩
      exact ⟨fun _ he => (Finset.mem_filter.mp (hL he)).1, hInj,
        fun _ he => (Finset.mem_filter.mp (hL he)).2⟩
  rw [hfilter, sum_prod_injOn_eq_prod_fibers]
  let factor (i : ι) := 1 + ∑ e ∈ rest.filter (fun e => p e = i), w e
  change (∏ i, factor i) = _
  have hfom : factor omitIndex = 1 := by
    have h : rest.filter (fun e => p e = omitIndex) = ∅ := by
      ext e
      simp [rest]
    simp [factor, h]
  rw [← Finset.mul_prod_erase Finset.univ factor (Finset.mem_univ omitIndex), hfom, one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  have hne := (Finset.mem_erase.mp hi).1
  have h : rest.filter (fun e => p e = i) = L.filter (fun e => p e = i) := by
    ext e
    simp only [rest, Finset.mem_filter]
    exact ⟨fun ⟨⟨he, _⟩, h⟩ => ⟨he, h⟩,
      fun ⟨he, h⟩ => ⟨⟨he, h.trans_ne hne⟩, h⟩⟩
  simp [factor, h]

end FiberOmission

/-- The unnormalized probability that `x` connects to `y` but does not
connect to the added vertex, as a forest sum over the old network. -/
theorem massOn_union_spokes_conn_avoid_root [Finite V] {L T : Finset E} {root x y : V}
    (hL : ∀ e ∈ L, G.src e ≠ root ∧ G.dst e ≠ root) (hT : ∀ e ∈ T, G.src e = root)
    (hx : x ≠ root) (w : E → ℝ) :
    massOn G w (L ∪ T) (fun F => Conn G F x y ∧ ¬ Conn G F x root) =
      ∑ F ∈ L.powerset.filter (fun F => IsForest G F ∧ Conn G F x y),
        (∏ e ∈ F, w e) *
          ∏ C ∈ (Finset.univ : Finset (Component G F)).erase (componentOf G F x),
            (1 + ∑ e ∈ T.filter (fun e => componentOf G F (G.dst e) = C), w e) := by
  classical
  have hdisj : Disjoint L T := Finset.disjoint_left.mpr fun _ hl ht =>
    (hL _ hl).1 (hT _ ht)
  simp only [massOn, Finset.sum_filter]
  rw [sum_powerset_union_split hdisj]
  apply Finset.sum_congr rfl
  intro F hF
  have hFL := Finset.mem_powerset.mp hF
  have avoids : ∀ e ∈ F, G.src e ≠ root ∧ G.dst e ≠ root := fun e he => hL e (hFL he)
  let p : E → Component G F := fun e => componentOf G F (G.dst e)
  have event (S : Finset E) (hS : S ∈ T.powerset) :
      (IsForest G (F ∪ S) ∧ (Conn G (F ∪ S) x y ∧ ¬Conn G (F ∪ S) x root)) ↔
        (IsForest G F ∧ Conn G F x y) ∧
          Set.InjOn p (S : Set E) ∧ ∀ e ∈ S, p e ≠ componentOf G F x := by
    have hST := Finset.mem_powerset.mp hS
    rw [isForest_union_spokes_iff G avoids (fun e he => hT e (hST he)),
      conn_union_spokes_avoid_root_iff G avoids (fun e he => hT e (hST he)) hx]
    exact and_and_and_comm
  by_cases hbase : IsForest G F ∧ Conn G F x y
  · have extensions := sum_prod_injOn_avoid_fiber T p (componentOf G F x) w
    simp only [Finset.sum_filter] at extensions
    rw [ite_eq_left hbase, ← extensions, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hST := Finset.mem_powerset.mp hS
    have hdisj' : Disjoint F S := Finset.disjoint_left.mpr fun _ hf hs =>
      Finset.disjoint_left.mp hdisj (hFL hf) (hST hs)
    simp only [event S hS, hbase, true_and, Finset.prod_union hdisj']
    split <;> simp
  · rw [ite_eq_right hbase]
    apply Finset.sum_eq_zero
    intro S hS
    have hnot := fun h => hbase ((event S hS).mp h).1
    exact ite_eq_right hnot

end ForestCorrelations

end
