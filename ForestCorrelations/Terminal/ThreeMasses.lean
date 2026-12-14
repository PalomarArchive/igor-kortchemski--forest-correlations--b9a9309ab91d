module

public import ForestCorrelations.Terminal.Association
import Mathlib.Tactic.Tauto

public section

namespace ForestCorrelations

open scoped Classical

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E)

/-- Agreement of equivalence relations on three terminals is decided by
agreement on the three unordered pairs. -/
theorem eqv_agree_three {R Q : V → V → Prop} (hR : Equivalence R) (hQ : Equivalence Q)
    (a b c : V) :
    (∀ i ∈ ({a,b,c} : Finset V), ∀ j ∈ ({a,b,c} : Finset V), R i j ↔ Q i j) ↔
    ((R a b ↔ Q a b) ∧ (R a c ↔ Q a c) ∧ (R b c ↔ Q b c)) := by
  constructor
  · intro h
    exact ⟨h a (by simp) b (by simp), h a (by simp) c (by simp), h b (by simp) c (by simp)⟩
  · rintro ⟨hab, hac, hbc⟩ i hi j hj
    have symR (x y : V) : R x y ↔ R y x := ⟨hR.symm, hR.symm⟩
    have symQ (x y : V) : Q x y ↔ Q y x := ⟨hQ.symm, hQ.symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact iff_of_true (hR.refl _) (hQ.refl _)
    · exact hab
    · exact hac
    · exact (symR _ _).trans (hab.trans (symQ _ _))
    · exact iff_of_true (hR.refl _) (hQ.refl _)
    · exact hbc
    · exact (symR _ _).trans (hac.trans (symQ _ _))
    · exact (symR _ _).trans (hbc.trans (symQ _ _))
    · exact iff_of_true (hR.refl _) (hQ.refl _)

def sameBlock (A : Finset V) (x y : V) : Prop := x = y ∨ x ∈ A ∧ y ∈ A

omit G in
private theorem sameBlock_equivalence (A : Finset V) : Equivalence (sameBlock A) := by
  constructor
  · exact fun _ => Or.inl rfl
  · rintro x y (rfl | ⟨hx, hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  · rintro x y z (rfl | ⟨hx, hy⟩) hyz
    · exact hyz
    · rcases hyz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

variable [Fintype E] (w : E → ℝ)

/-- The five terminal partition masses on exactly three vertices are the
sector masses of their three connection events. -/
theorem three_masses {a b c : V} (habc : [a,b,c].Nodup) :
    let T : Finset V := {a,b,c}
    let A := fun F => Conn G F a b
    let B := fun F => Conn G F a c
    let C := fun F => Conn G F b c
    W G w T ∅ ∅ = mass G w (fun F => ¬ A F ∧ ¬ B F ∧ ¬ C F) ∧
      W G w T {a,b} ∅ = mass G w (fun F => A F ∧ ¬ B F ∧ ¬ C F) ∧
      W G w T {a,c} ∅ = mass G w (fun F => ¬ A F ∧ B F ∧ ¬ C F) ∧
      W G w T {b,c} ∅ = mass G w (fun F => ¬ A F ∧ ¬ B F ∧ C F) ∧
      W G w T {a,b,c} ∅ = mass G w (fun F => A F ∧ B F ∧ C F) := by
  classical
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using habc
  obtain ⟨hab, hac, hbc⟩ := hne
  have reduce (U : Finset V) (F : Finset E) :
      (∀ i ∈ ({a,b,c} : Finset V), ∀ j ∈ ({a,b,c} : Finset V),
        Conn G F i j ↔ i = j ∨ (i ∈ U ∧ j ∈ U) ∨ (i ∈ (∅ : Finset V) ∧ j ∈ (∅ : Finset V))) ↔
      ((Conn G F a b ↔ sameBlock U a b) ∧ (Conn G F a c ↔ sameBlock U a c) ∧
        (Conn G F b c ↔ sameBlock U b c)) := by
    simpa only [Finset.notMem_empty, and_false, or_false, sameBlock] using
      eqv_agree_three (conn_equivalence G F) (sameBlock_equivalence U) a b c
  dsimp only [W]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply mass_congr <;> intro F _ <;> rw [reduce] <;>
    simp [sameBlock, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

omit [Fintype E] w in
theorem conn_empty_iff (a b : V) : Conn G (∅ : Finset E) a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => obtain ⟨_, he, _⟩ := h; exact (Finset.notMem_empty _ he).elim
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact conn_refl G ∅ _

/-- The non-strict part of association for three distinct vertices follows
from the nonnegative excess of their exact terminal partitions. -/
theorem association_distinct_of_nonneg_excess {a b c : V} (hw : ∀ e, 0 ≤ w e)
    (habc : [a,b,c].Nodup) (hN : 0 ≤ N G w {a,b,c} a b c) :
    τ G w a b * τ G w a c ≤ prob G w (fun F => Conn G F a b ∧ Conn G F a c) := by
  classical
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using habc
  obtain ⟨hd, hx, hy, hz, ht⟩ := three_masses G w habc
  unfold N at hN
  dsimp only at hN
  rw [hd, hx, hy, hz, ht] at hN
  exact triple_probability_of_excess G w _ _ _ hw
    (fun _ h₁ h₂ => conn_trans G (conn_symm G h₁) h₂)
    (fun _ h₁ h₂ => conn_trans G h₁ h₂)
    (fun _ h₁ h₂ => conn_trans G h₁ (conn_symm G h₂))
    ⟨fun h => hab ((conn_empty_iff G _ _).mp h), fun h => hac ((conn_empty_iff G _ _).mp h),
      fun h => hbc ((conn_empty_iff G _ _).mp h)⟩ hN

end ForestCorrelations
