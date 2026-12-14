module

public import ForestCorrelations.Forest.Positive
public import ForestCorrelations.Terminal.ThreeSectors
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Nodup

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

theorem prob_congr (A B : Finset E → Prop)
    (h : ∀ F, IsForest G F → (A F ↔ B F)) : prob G w A = prob G w B := by
  unfold prob
  rw [mass_congr G w A B h]

theorem τ_symm (a b : V) : τ G w a b = τ G w b a := by
  apply prob_congr
  intro F _
  exact ⟨conn_symm G, conn_symm G⟩

theorem τ_self (hw : ∀ e, 0 ≤ w e) (a : V) : τ G w a a = 1 := by
  unfold τ prob
  rw [mass_congr G w _ (fun _ => True) (fun F _ => iff_true_intro (conn_refl G F a))]
  exact div_self (total_mass_pos G w hw).ne'

/-- The probability inequality in Theorem 1.1 when some vertices coincide. -/
theorem association_repeated (hw : ∀ e, 0 ≤ w e) {a b c : V}
    (h : ¬ [a, b, c].Nodup) :
    τ G w a b * τ G w a c ≤ prob G w (fun F => Conn G F a b ∧ Conn G F a c) := by
  classical
  by_cases hab : a = b
  · subst b
    rw [τ_self G w hw, one_mul]
    apply le_of_eq
    refine prob_congr G w _ _ fun F _ => ?_
    exact ⟨fun h => ⟨conn_refl G F a, h⟩, And.right⟩
  by_cases hac : a = c
  · subst c
    rw [τ_self G w hw, mul_one]
    apply le_of_eq
    refine prob_congr G w _ _ fun F _ => ?_
    exact ⟨fun h => ⟨h, conn_refl G F a⟩, And.left⟩
  have hbc : b = c := by
    by_contra hb
    exact h (by simp [hab, hac, hb])
  subst c
  have hdiag : prob G w (fun F => Conn G F a b ∧ Conn G F a b) = τ G w a b :=
    prob_congr G w _ _ fun _ _ => and_self_iff
  rw [hdiag]
  calc
    τ G w a b * τ G w a b ≤ τ G w a b * 1 :=
      mul_le_mul_of_nonneg_left (prob_le_one G w hw _) (prob_nonneg G w hw _)
    _ = τ G w a b := mul_one _

/-- The two-point conclusion of Theorem 1.1 follows from the joint-event bound. -/
theorem two_point_of_association (hw : ∀ e, 0 ≤ w e) {a b c : V}
    (h : τ G w a b * τ G w a c ≤ prob G w (fun F => Conn G F a b ∧ Conn G F a c)) :
    τ G w b a * τ G w a c ≤ τ G w b c := by
  rw [τ_symm G w b a]
  exact h.trans (prob_mono G w hw fun _ _ hF => conn_trans G (conn_symm G hF.1) hF.2)

/-- Theorem 1.1 reduces to the two inequalities for distinct vertices. -/
theorem association_of_distinct
    (h : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ a b c : V, [a,b,c].Nodup →
      let joint := prob G w (fun F => Conn G F a b ∧ Conn G F a c)
      τ G w a b * τ G w a c ≤ joint ∧
        (τ G w a b * τ G w a c < joint ↔ Witness G w {a} {b,c} {a})) :
    Association.{u, v} := by
  classical
  intro V E _ _ G w hw a b c
  by_cases habc : [a,b,c].Nodup
  · obtain ⟨hle, hstrict⟩ := h G w hw a b c habc
    exact ⟨hle, fun _ => hstrict, two_point_of_association G w hw hle⟩
  · have hle := association_repeated G w hw habc
    exact ⟨hle, fun h => (habc h).elim, two_point_of_association G w hw hle⟩

end ForestCorrelations
