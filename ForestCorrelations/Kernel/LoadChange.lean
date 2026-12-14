module

public import ForestCorrelations.Kernel.Choices.Terminals
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E)

/-- The unit change in the load at a spoke's destination. -/
@[expose] noncomputable def spokeDirection (e : E) (x : V) : ℝ := if x = G.dst e then 1 else 0

theorem spokeVertexLoad_update (T : Finset E) (w : E → ℝ)
    {e : E} (he : e ∈ T) (t : ℝ) :
    spokeVertexLoad G T (Function.update w e t) =
      spokeVertexLoad G T w + (t - w e) • spokeDirection G e := by
  classical
  ext x
  change (∑ f ∈ T.filter (fun f => G.dst f = x), Function.update w e t f) =
    (∑ f ∈ T.filter (fun f => G.dst f = x), w f) +
      (t - w e) * spokeDirection G e x
  let J := T.filter (fun f => G.dst f = x)
  have hnot (K : Finset E) (hk : e ∉ K) :
      (∑ f ∈ K, Function.update w e t f) = ∑ f ∈ K, w f := by
    apply Finset.sum_congr rfl
    intro f hf
    have hne : f ≠ e := by
      rintro rfl
      exact hk hf
    rw [Function.update_of_ne hne]
  change (∑ f ∈ J, Function.update w e t f) =
    (∑ f ∈ J, w f) + (t - w e) * spokeDirection G e x
  by_cases hx : x = G.dst e
  · have hJ : e ∈ J := Finset.mem_filter.mpr ⟨he, hx.symm⟩
    rw [← Finset.sum_erase_add J (Function.update w e t) hJ,
      ← Finset.sum_erase_add J w hJ, hnot _ (Finset.notMem_erase _ _)]
    simp [hx, spokeDirection]
  · have hJ : e ∉ J := fun h => hx (Finset.mem_filter.mp h).2.symm
    rw [hnot J hJ]
    simp [spokeDirection, hx]

/-- Changing a label outside the spoke set leaves the loads unchanged. -/
theorem spokeVertexLoad_update_notMem (T : Finset E) (w : E → ℝ)
    {e : E} (he : e ∉ T) (t : ℝ) :
    spokeVertexLoad G T (Function.update w e t) = spokeVertexLoad G T w := by
  classical
  ext x
  unfold spokeVertexLoad
  apply Finset.sum_congr rfl
  intro f hf
  have hne : f ≠ e := by
    rintro rfl
    exact he (Finset.mem_filter.mp hf).1
  rw [Function.update_of_ne hne]

theorem terminalSourceLoad_update (T : Finset E) (w : E → ℝ)
    {e : E} (he : e ∈ T) (t : ℝ) (i : V) :
    terminalSourceLoad G T (Function.update w e t) i =
      terminalSourceLoad G T w i +
        (if i = G.src e then t - w e else 0) • spokeDirection G e := by
  classical
  unfold terminalSourceLoad
  by_cases hi : i = G.src e
  · rw [ite_eq_left hi, spokeVertexLoad_update G _ w (Finset.mem_filter.mpr ⟨he, hi.symm⟩)]
  · have hnot : e ∉ T.filter (fun f => G.src f = i) := fun h =>
      hi (Finset.mem_filter.mp h).2.symm
    rw [ite_eq_right hi, spokeVertexLoad_update_notMem G _ w hnot, zero_smul, add_zero]

theorem spokeVertexLoad_update_coordinate [DecidableEq V] (T : Finset E) (w : E → ℝ)
    {e : E} (he : e ∈ T) (t : ℝ) :
    spokeVertexLoad G T (Function.update w e t) =
      Function.update (spokeVertexLoad G T w) (G.dst e)
        (spokeVertexLoad G T w (G.dst e) + (t - w e)) := by
  rw [spokeVertexLoad_update G T w he]
  ext x
  by_cases hx : x = G.dst e
  · subst x
    simp [spokeDirection]
  · simp [spokeDirection, hx]

end ForestCorrelations
