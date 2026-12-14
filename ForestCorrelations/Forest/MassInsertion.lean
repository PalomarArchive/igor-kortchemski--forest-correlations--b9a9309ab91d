module

public import ForestCorrelations.Forest.Insertion
public import ForestCorrelations.Forest.Mass
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E) (w : E → ℝ)

/-- The mass restricted to forests using only labels in `L`. -/
def massOn (L : Finset E) (A : Finset E → Prop) : ℝ :=
  ∑ F ∈ L.powerset, if IsForest G F ∧ A F then ∏ e ∈ F, w e else 0

theorem massOn_univ [Fintype E] (A : Finset E → Prop) : massOn G w Finset.univ A = mass G w A := by
  classical
  simp only [massOn, mass, Finset.sum_filter]

/-- Labels of weight zero can be dropped from the available set for any event. -/
theorem massOn_eq_mass_of_zero_outside [Fintype E] (L : Finset E) (A : Finset E → Prop)
    (hzero : ∀ e ∉ L, w e = 0) : massOn G w L A = mass G w A := by
  classical
  unfold massOn mass
  simp only [Finset.sum_filter]
  apply Finset.sum_subset
  · intro F hF
    exact Finset.mem_powerset.mpr (Finset.subset_univ F)
  · intro F _ hF
    have hex : ∃ e ∈ F, e ∉ L := by
      by_contra! h
      exact hF (Finset.mem_powerset.mpr h)
    obtain ⟨e, he, heL⟩ := hex
    simp [Finset.prod_eq_zero he (hzero e heL)]

theorem massOn_insert (L : Finset E) (e : E) (he : e ∉ L) (A : Finset E → Prop) :
    massOn G w (insert e L) A = massOn G w L A + w e *
      massOn G w L (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ A (insert e F)) := by
  classical
  have hnot (F : Finset E) (hF : F ∈ L.powerset) : e ∉ F :=
    fun hm => he ((Finset.mem_powerset.mp hF) hm)
  have disjoint : Disjoint L.powerset (L.powerset.image (insert e)) := by
    refine Finset.disjoint_left.mpr ?_
    intro F hF hFi
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hFi
    exact hnot _ hF (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (insert e : Finset E → Finset E) L.powerset := by
    intro F hF J hJ h
    simpa only [Finset.erase_insert (hnot F hF), Finset.erase_insert (hnot J hJ)] using
      congrArg (fun K : Finset E => K.erase e) h
  simp only [massOn]
  rw [Finset.powerset_insert, Finset.sum_union disjoint, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro F hF
  simp only [isForest_insert_iff G (hnot F hF), and_assoc]
  split
  · rw [Finset.prod_insert (hnot F hF)]
  · simp

end ForestCorrelations
