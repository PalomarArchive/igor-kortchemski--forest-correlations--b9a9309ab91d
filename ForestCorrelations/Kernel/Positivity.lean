module

public import ForestCorrelations.Kernel.Diagonal
public import ForestCorrelations.Forest.Positive
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
variable (G : Network V E)

/-- The kernel obtained by normalizing the component numerator. -/
def forestKernel (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x y : V) : ℝ :=
  S G L w m x y / rho G L w m

theorem componentProductWithout_pos (F : Finset E) {m : V → ℝ}
    (hm : ∀ i, 0 ≤ m i) (x : V) : 0 < componentProductWithout G F m x := by
  classical
  apply Finset.prod_pos
  intro C _
  have hC : 0 ≤ componentLoad G F m C := by
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [hm]
  exact add_pos_of_pos_of_nonneg zero_lt_one hC

/-- A positive kernel numerator is exactly a positive-weight connection
using labels from the available set. -/
theorem S_pos_iff_positive_conn (L : Finset E) {w : E → ℝ} {m : V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (x y : V) :
    0 < S G L w m x y ↔ Conn G (L.filter (fun e => 0 < w e)) x y := by
  classical
  unfold S
  rw [Finset.sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨F, hF, hs⟩
      by_cases hxy : Conn G F x y
      · simp only [ite_eq_left hxy] at hs
        have hprod := pos_of_mul_pos_left hs (componentProductWithout_pos G F hm x).le
        refine conn_mono G (fun e he => Finset.mem_filter.mpr ⟨?_, ?_⟩) hxy
        · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) he
        · refine lt_of_le_of_ne (hw e) fun he' => ?_
          exact hprod.ne' (Finset.prod_eq_zero he he'.symm)
      · simp [hxy] at hs
    · intro hxy
      obtain ⟨F, hsub, hF, hspan⟩ := exists_spanning_forest G (L.filter (fun e => 0 < w e))
      have hFmem : F ∈ L.powerset.filter (IsForest G) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans (Finset.filter_subset _ _)), hF⟩
      refine ⟨F, hFmem, ?_⟩
      rw [ite_eq_left ((hspan x y).mpr hxy)]
      exact mul_pos (Finset.prod_pos fun e he => (Finset.mem_filter.mp (hsub he)).2)
        (componentProductWithout_pos G F hm x)
  · intro F _
    split
    · exact mul_nonneg (Finset.prod_nonneg fun e _ => hw e)
        (componentProductWithout_pos G F hm x).le
    · exact le_rfl

theorem forestKernel_pos_iff_positive_conn (L : Finset E) {w : E → ℝ} {m : V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ i, 0 ≤ m i) (x y : V) :
    0 < forestKernel G L w m x y ↔ Conn G (L.filter (fun e => 0 < w e)) x y := by
  unfold forestKernel
  rw [lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_rho G L w m hw hm)), zero_mul,
    S_pos_iff_positive_conn G L hw hm]

end ForestCorrelations
