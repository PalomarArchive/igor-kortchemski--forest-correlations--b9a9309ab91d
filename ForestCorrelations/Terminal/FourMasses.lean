module

public import ForestCorrelations.Terminal.ThreeMasses
public import ForestCorrelations.Terminal.PositiveWitness
import Mathlib.Tactic.Tauto

public section

namespace ForestCorrelations.FourMasses

open scoped Classical

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

private def block (A : Finset V) (x y : V) : Prop := x = y ∨ x ∈ A ∧ y ∈ A

private theorem sameBlock_equiv (A : Finset V) :
    Equivalence (block A) := by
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

private theorem sameBlock_symm_iff {A : Finset V} {x y : V} :
    block A x y ↔ block A y x :=
  ⟨(sameBlock_equiv A).symm, (sameBlock_equiv A).symm⟩

/-- An exact partition with `d` isolated is a three-terminal exact partition
together with the three avoidance conditions. -/
private theorem W_insert_isolated (T U : Finset V) (d : V)
    (hdT : d ∉ T) (hdU : d ∉ U) :
    ForestCorrelations.W G w (insert d T) U ∅ =
      ForestCorrelations.mass G w (fun F =>
        (∀ i ∈ T, ¬ ForestCorrelations.Conn G F d i) ∧
          ∀ i ∈ T, ∀ j ∈ T, ForestCorrelations.Conn G F i j ↔
            block U i j) := by
  apply ForestCorrelations.mass_congr
  intro F _
  simp only [block,
    Finset.notMem_empty, and_false, or_false]
  constructor
  · intro h
    have hcross : ∀ i ∈ T, ¬ ForestCorrelations.Conn G F d i := by
      intro i hi hdi
      have hbad := (h d (Finset.mem_insert_self _ _) i
        (Finset.mem_insert_of_mem hi)).mp hdi
      rcases hbad with hEq | ⟨_, _⟩
      · exact hdT (hEq ▸ hi)
      · exact hdU (by assumption)
    refine ⟨hcross, fun i hi j hj => h i (Finset.mem_insert_of_mem hi)
      j (Finset.mem_insert_of_mem hj)⟩
  · rintro ⟨hcross, h⟩ i hi j hj
    simp only [Finset.mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact iff_of_true (ForestCorrelations.conn_refl G F _) (Or.inl rfl)
    · apply iff_of_false (hcross j hj)
      rintro (hEq | hmem)
      · exact hdT (hEq ▸ hj)
      · exact hdU hmem.1
    · apply iff_of_false (fun hij => hcross i hi (ForestCorrelations.conn_symm G hij))
      rintro (hEq | hmem)
      · exact hdT (hEq ▸ hi)
      · exact hdU hmem.2
    · exact h i hi j hj

/-- The three exact partitions in the presence of an avoided fourth
terminal, parameterized by their nontrivial block. -/
private theorem avoiding_three_W {a b c d : V} (U : Finset V)
    (habc : [a,b,c].Nodup) (hd : d ∉ ({a,b,c} : Finset V)) (hdU : d ∉ U) :
    ForestCorrelations.W G w (insert d {a,b,c}) U ∅ =
      ForestCorrelations.mass G w (fun F =>
        (¬ ForestCorrelations.Conn G F d a ∧ ¬ ForestCorrelations.Conn G F d b ∧
          ¬ ForestCorrelations.Conn G F d c) ∧
        (ForestCorrelations.Conn G F a b ↔ block U a b) ∧
        (ForestCorrelations.Conn G F a c ↔ block U a c) ∧
        (ForestCorrelations.Conn G F b c ↔ block U b c)) := by
  rw [W_insert_isolated G w {a,b,c} U d hd hdU]
  apply ForestCorrelations.mass_congr
  intro F _
  apply and_congr
  · constructor
    · intro h
      exact ⟨h a (by simp), h b (by simp), h c (by simp)⟩
    · rintro ⟨ha, hb, hc⟩ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
  · simpa only [block, Finset.notMem_empty, and_false,
      or_false] using ForestCorrelations.eqv_agree_three
      (ForestCorrelations.conn_equivalence G F) (sameBlock_equiv U) a b c

private theorem four_eq_three (a b c d : V) :
    ({a,b,c,d} : Finset V) = insert d {a,b,c} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The five exact terminal masses after conditioning on avoidance of `d`. -/
theorem A_sector_masses {a b c d : V} (habc : [a,b,c].Nodup)
    (hd : d ∉ ({a,b,c} : Finset V)) :
    let K := fun F => ¬ ForestCorrelations.Conn G F d a ∧
      ¬ ForestCorrelations.Conn G F d b ∧ ¬ ForestCorrelations.Conn G F d c
    let ab := fun F => ForestCorrelations.Conn G F a b
    let ac := fun F => ForestCorrelations.Conn G F a c
    let bc := fun F => ForestCorrelations.Conn G F b c
    ForestCorrelations.W G w {a,b,c,d} ∅ ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ¬ ab F ∧ ¬ ac F ∧ ¬ bc F) ∧
      ForestCorrelations.W G w {a,b,c,d} {a,b} ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ab F ∧ ¬ ac F ∧ ¬ bc F) ∧
      ForestCorrelations.W G w {a,b,c,d} {a,c} ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ¬ ab F ∧ ac F ∧ ¬ bc F) ∧
      ForestCorrelations.W G w {a,b,c,d} {b,c} ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ¬ ab F ∧ ¬ ac F ∧ bc F) ∧
      ForestCorrelations.W G w {a,b,c,d} {a,b,c} ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ab F ∧ ac F ∧ bc F) := by
  dsimp only
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    simpa [and_assoc] using habc
  have hda : d ≠ a := by simpa using fun h => hd (by simp [h])
  have hdb : d ≠ b := by simpa using fun h => hd (by simp [h])
  have hdc : d ≠ c := by simpa using fun h => hd (by simp [h])
  rw [four_eq_three]
  have hD := avoiding_three_W G w (d := d) (∅ : Finset V) habc hd (by simp)
  have hX := avoiding_three_W G w (d := d) ({a,b} : Finset V) habc hd (by simp [hda, hdb])
  have hY := avoiding_three_W G w (d := d) ({a,c} : Finset V) habc hd (by simp [hda, hdc])
  have hZ := avoiding_three_W G w (d := d) ({b,c} : Finset V) habc hd (by simp [hdb, hdc])
  have hT := avoiding_three_W G w (d := d) ({a,b,c} : Finset V) habc hd (by simp [hda, hdb, hdc])
  simp only [block, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, and_false, or_false, hab, hac, hbc,
    Ne.symm hab, Ne.symm hac, Ne.symm hbc,
    false_and, false_or, true_and, iff_true, iff_false] at hD hX hY hZ hT
  exact ⟨hD, hX, hY, hZ, hT⟩

/-- A conditioning event splits into the four sectors of any two connection
events. This is purely a finite set partition identity. -/
theorem two_pair_masses_for_conditioning (K A B : Finset E → Prop) :
    let d := ForestCorrelations.mass G w (fun F => K F ∧ ¬ A F ∧ ¬ B F)
    let x := ForestCorrelations.mass G w (fun F => K F ∧ A F ∧ ¬ B F)
    let y := ForestCorrelations.mass G w (fun F => K F ∧ ¬ A F ∧ B F)
    let t := ForestCorrelations.mass G w (fun F => K F ∧ A F ∧ B F)
    ForestCorrelations.mass G w K = d + x + y + t ∧
      ForestCorrelations.mass G w (fun F => A F ∧ K F) = x + t ∧
      ForestCorrelations.mass G w (fun F => B F ∧ K F) = y + t ∧
      ForestCorrelations.mass G w (fun F => (A F ∧ B F) ∧ K F) = t := by
  let D := fun F => K F ∧ ¬ A F ∧ ¬ B F
  let X := fun F => K F ∧ A F ∧ ¬ B F
  let Y := fun F => K F ∧ ¬ A F ∧ B F
  let T := fun F => K F ∧ A F ∧ B F
  let d := ForestCorrelations.mass G w D
  let x := ForestCorrelations.mass G w X
  let y := ForestCorrelations.mass G w Y
  let t := ForestCorrelations.mass G w T
  have htotal : ForestCorrelations.mass G w K = d + x + y + t := by
    calc
      _ = ForestCorrelations.mass G w (fun F => ((D F ∨ X F) ∨ Y F) ∨ T F) := by
        apply ForestCorrelations.mass_congr
        intro F _
        dsimp only [D, X, Y, T]
        tauto
      _ = d + x + y + t := by
        repeat rw [ForestCorrelations.mass_or_disjoint G w]
        all_goals
          intro F _
          dsimp only [D, X, Y, T]
          tauto
  have hmA : ForestCorrelations.mass G w (fun F => A F ∧ K F) = x + t := by
    calc
      _ = ForestCorrelations.mass G w (fun F => X F ∨ T F) := by
        apply ForestCorrelations.mass_congr
        intro F _
        dsimp only [X, T]
        tauto
      _ = x + t := ForestCorrelations.mass_or_disjoint G w X T (by
        intro F _ hX hT
        exact hX.2.2 hT.2.2)
  have hmB : ForestCorrelations.mass G w (fun F => B F ∧ K F) = y + t := by
    calc
      _ = ForestCorrelations.mass G w (fun F => Y F ∨ T F) := by
        apply ForestCorrelations.mass_congr
        intro F _
        dsimp only [Y, T]
        tauto
      _ = y + t := ForestCorrelations.mass_or_disjoint G w Y T (by
        intro F _ hY hT
        exact hY.2.1 hT.2.1)
  have hmAB : ForestCorrelations.mass G w (fun F => (A F ∧ B F) ∧ K F) = t := by
    apply ForestCorrelations.mass_congr
    intro F _
    dsimp only [T]
    tauto
  exact ⟨htotal, hmA, hmB, hmAB⟩

omit [Fintype E] in
/-- Under separation of the two pairs, an exact partition is determined by
its blocks on `a,b` and `c,d` and the absence of the four cross connections. -/
private theorem exact_two_pair_iff {a b c d : V} (F : Finset E)
    (A B : Finset V) (hA : A ⊆ {a,b}) (hB : B ⊆ {c,d})
    (habc : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∀ i ∈ ({a,b,c,d} : Finset V), ∀ j ∈ ({a,b,c,d} : Finset V),
      ForestCorrelations.Conn G F i j ↔ i = j ∨
        (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)) ↔
      ((¬ ForestCorrelations.Conn G F a c ∧ ¬ ForestCorrelations.Conn G F a d ∧
        ¬ ForestCorrelations.Conn G F b c ∧ ¬ ForestCorrelations.Conn G F b d) ∧
        (ForestCorrelations.Conn G F a b ↔ block A a b) ∧
        (ForestCorrelations.Conn G F c d ↔ block B c d)) := by
  have haB : a ∉ B := fun h => by have := hB h; simp [hac, had] at this
  have hbB : b ∉ B := fun h => by have := hB h; simp [hbc, hbd] at this
  have hcA : c ∉ A := fun h => by have := hA h; simp [Ne.symm hac, Ne.symm hbc] at this
  have hdA : d ∉ A := fun h => by have := hA h; simp [Ne.symm had, Ne.symm hbd] at this
  simp only [block]
  constructor
  · intro h
    have cross {x y : V} (hx : x ∈ ({a,b} : Finset V))
        (hy : y ∈ ({c,d} : Finset V)) (hxy : x ≠ y) :
        ¬ ForestCorrelations.Conn G F x y := by
      intro hconn
      have hbad := (h x (by
          rcases Finset.mem_insert.mp hx with h | h
          · subst x; simp
          · have hxb : x = b := Finset.mem_singleton.mp h
            subst x; simp) y (by
          rcases Finset.mem_insert.mp hy with h | h
          · subst y; simp
          · have hyd : y = d := Finset.mem_singleton.mp h
            subst y; simp)).mp hconn
      have hxB : x ∉ B := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hyA : y ∉ A := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      simp [hxy, hyA, hxB] at hbad
    have hac' : ¬ ForestCorrelations.Conn G F a c := cross (by simp) (by simp) hac
    have had' : ¬ ForestCorrelations.Conn G F a d := cross (by simp) (by simp) had
    have hbc' : ¬ ForestCorrelations.Conn G F b c := cross (by simp) (by simp) hbc
    have hbd' : ¬ ForestCorrelations.Conn G F b d := cross (by simp) (by simp) hbd
    refine ⟨⟨hac', had', hbc', hbd'⟩, ?_, ?_⟩
    · simpa only [haB, hbB, and_false, or_false] using h a (by simp) b (by simp)
    · simpa only [hcA, hdA, false_and, false_or] using h c (by simp) d (by simp)
  · rintro ⟨⟨hacF, hadF, hbcF, hbdF⟩, habF, hcdF⟩
    have hbaF : ForestCorrelations.Conn G F b a ↔
        b = a ∨ (b ∈ A ∧ a ∈ A) := by
      constructor
      · intro h
        rcases habF.mp (ForestCorrelations.conn_symm G h) with hEq | hmem
        · exact Or.inl hEq.symm
        · exact Or.inr ⟨hmem.2, hmem.1⟩
      · intro h
        apply ForestCorrelations.conn_symm G
        apply habF.mpr
        rcases h with hEq | hmem
        · exact Or.inl hEq.symm
        · exact Or.inr ⟨hmem.2, hmem.1⟩
    have hdcF : ForestCorrelations.Conn G F d c ↔
        d = c ∨ (d ∈ B ∧ c ∈ B) := by
      constructor
      · intro h
        rcases hcdF.mp (ForestCorrelations.conn_symm G h) with hEq | hmem
        · exact Or.inl hEq.symm
        · exact Or.inr ⟨hmem.2, hmem.1⟩
      · intro h
        apply ForestCorrelations.conn_symm G
        apply hcdF.mpr
        rcases h with hEq | hmem
        · exact Or.inl hEq.symm
        · exact Or.inr ⟨hmem.2, hmem.1⟩
    have hcaF : ¬ ForestCorrelations.Conn G F c a := fun h => hacF (ForestCorrelations.conn_symm G h)
    have hdaF : ¬ ForestCorrelations.Conn G F d a := fun h => hadF (ForestCorrelations.conn_symm G h)
    have hcbF : ¬ ForestCorrelations.Conn G F c b := fun h => hbcF (ForestCorrelations.conn_symm G h)
    have hdbF : ¬ ForestCorrelations.Conn G F d b := fun h => hbdF (ForestCorrelations.conn_symm G h)
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp [ForestCorrelations.conn_refl, habc, hac, had, hbc, hbd, hcd, Ne.symm habc, Ne.symm hac, Ne.symm had,
        Ne.symm hbc, Ne.symm hbd, Ne.symm hcd, haB, hbB, hcA, hdA,
        habF, hbaF, hcdF, hdcF, hacF, hadF, hbcF, hbdF, hcaF, hdaF, hcbF, hdbF]

private theorem W_comm_blocks (T A B : Finset V) :
    ForestCorrelations.W G w T A B = ForestCorrelations.W G w T B A := by
  apply ForestCorrelations.mass_congr
  intro F _
  constructor <;> intro h i hi j hj
  · rw [h i hi j hj]
    tauto
  · rw [h i hi j hj]
    tauto

/-- The exact two-pair sector decomposition on the conditioning event B. -/
theorem B_sector_masses {a b c d : V} (habcd : [a,b,c,d].Nodup) :
    let K := fun F => ¬ ForestCorrelations.Conn G F a c ∧
      ¬ ForestCorrelations.Conn G F a d ∧ ¬ ForestCorrelations.Conn G F b c ∧
      ¬ ForestCorrelations.Conn G F b d
    let ab := fun F => ForestCorrelations.Conn G F a b
    let cd := fun F => ForestCorrelations.Conn G F c d
    ForestCorrelations.W G w {a,b,c,d} ∅ ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ¬ ab F ∧ ¬ cd F) ∧
      ForestCorrelations.W G w {a,b,c,d} {a,b} ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ab F ∧ ¬ cd F) ∧
      ForestCorrelations.W G w {a,b,c,d} {c,d} ∅ =
        ForestCorrelations.mass G w (fun F => K F ∧ ¬ ab F ∧ cd F) ∧
      ForestCorrelations.W G w {a,b,c,d} {a,b} {c,d} =
        ForestCorrelations.mass G w (fun F => K F ∧ ab F ∧ cd F) := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using habcd
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have reduce (A B : Finset V) (hA : A ⊆ {a,b}) (hB : B ⊆ {c,d}) :
      ForestCorrelations.W G w {a,b,c,d} A B =
        ForestCorrelations.mass G w (fun F =>
          (¬ ForestCorrelations.Conn G F a c ∧ ¬ ForestCorrelations.Conn G F a d ∧
            ¬ ForestCorrelations.Conn G F b c ∧ ¬ ForestCorrelations.Conn G F b d) ∧
          (ForestCorrelations.Conn G F a b ↔ block A a b) ∧
          (ForestCorrelations.Conn G F c d ↔ block B c d)) := by
    apply ForestCorrelations.mass_congr
    intro F _
    exact exact_two_pair_iff G F A B hA hB hab hac had hbc hbd hcd
  have hD := reduce ∅ ∅ (by simp) (by simp)
  have hX := reduce {a,b} ∅ (by simp) (by simp)
  have hY := reduce ∅ {c,d} (by simp) (by simp)
  rw [W_comm_blocks] at hY
  have hT := reduce {a,b} {c,d} (by simp) (by simp)
  simp only [block, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, and_false, or_false, hab, hcd, Ne.symm hab, Ne.symm hcd,
    false_or, true_and, iff_true, iff_false] at hD hX hY hT
  exact ⟨hD, hX, hY, hT⟩

/-- Both conditioning events have strictly positive mass. -/
theorem conditioning_masses_pos {a b c d : V} (hw : ∀ e, 0 ≤ w e)
    (habcd : [a,b,c,d].Nodup) :
    let A := fun F => ¬ ForestCorrelations.Conn G F d a ∧
      ¬ ForestCorrelations.Conn G F d b ∧ ¬ ForestCorrelations.Conn G F d c
    let B := fun F => ¬ ForestCorrelations.Conn G F a c ∧
      ¬ ForestCorrelations.Conn G F a d ∧ ¬ ForestCorrelations.Conn G F b c ∧
      ¬ ForestCorrelations.Conn G F b d
    0 < ForestCorrelations.mass G w A ∧ 0 < ForestCorrelations.mass G w B := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using habcd
  obtain ⟨_, hac, had, hbc, hbd, hcd⟩ := hne
  have hda : d ≠ a := had.symm
  have hdb : d ≠ b := hbd.symm
  have hdc : d ≠ c := hcd.symm
  have hA : (¬ ForestCorrelations.Conn G (∅ : Finset E) d a ∧
      ¬ ForestCorrelations.Conn G (∅ : Finset E) d b ∧
      ¬ ForestCorrelations.Conn G (∅ : Finset E) d c) := by
    simp [ForestCorrelations.conn_empty_iff, hda, hdb, hdc]
  have hB : (¬ ForestCorrelations.Conn G (∅ : Finset E) a c ∧
      ¬ ForestCorrelations.Conn G (∅ : Finset E) a d ∧
      ¬ ForestCorrelations.Conn G (∅ : Finset E) b c ∧
      ¬ ForestCorrelations.Conn G (∅ : Finset E) b d) := by
    simp [ForestCorrelations.conn_empty_iff, hac, had, hbc, hbd]
  exact ⟨lt_of_lt_of_le zero_lt_one (ForestCorrelations.one_le_mass G w hw hA),
    lt_of_lt_of_le zero_lt_one (ForestCorrelations.one_le_mass G w hw hB)⟩


private theorem empty_mass_pos (hw : ∀ e, 0 ≤ w e) (P : Finset E → Prop)
    (hP : P ∅) : 0 < ForestCorrelations.mass G w P :=
  lt_of_lt_of_le zero_lt_one (ForestCorrelations.one_le_mass G w hw hP)

/-- On B, the pair covariance has the opposite sign to the two-pair excess;
strictness is exactly positivity of that excess. -/
theorem B_covariance_of_excess {a b c d : V} (hw : ∀ e, 0 ≤ w e)
    (habcd : [a,b,c,d].Nodup)
    (hP : 0 ≤ ForestCorrelations.P G w {a,b,c,d} a b c d ∧
      (0 < ForestCorrelations.P G w {a,b,c,d} a b c d ↔
        ForestCorrelations.Witness G w {a,b,c,d} ∅ {a,b,c,d})) :
    let K := fun F => ¬ ForestCorrelations.Conn G F a c ∧
      ¬ ForestCorrelations.Conn G F a d ∧ ¬ ForestCorrelations.Conn G F b c ∧
      ¬ ForestCorrelations.Conn G F b d
    let ab := fun F => ForestCorrelations.Conn G F a b
    let cd := fun F => ForestCorrelations.Conn G F c d
    ForestCorrelations.given G w (fun F => ab F ∧ cd F) K ≤
        ForestCorrelations.given G w ab K * ForestCorrelations.given G w cd K ∧
      (ForestCorrelations.given G w (fun F => ab F ∧ cd F) K <
        ForestCorrelations.given G w ab K * ForestCorrelations.given G w cd K ↔
        ForestCorrelations.Witness G w {a,b,c,d} ∅ {a,b,c,d}) := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using habcd
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  obtain ⟨hD, hX, hY, hT⟩ := B_sector_masses G w habcd
  obtain ⟨htotal, hmab, hmcd, hmjoint⟩ := two_pair_masses_for_conditioning G w
    (fun F => ¬ ForestCorrelations.Conn G F a c ∧ ¬ ForestCorrelations.Conn G F a d ∧
      ¬ ForestCorrelations.Conn G F b c ∧ ¬ ForestCorrelations.Conn G F b d)
    (fun F => ForestCorrelations.Conn G F a b) (fun F => ForestCorrelations.Conn G F c d)
  dsimp only at hD hX hY hT
  rw [← hD, ← hX, ← hY, ← hT] at htotal
  rw [← hX, ← hT] at hmab
  rw [← hY, ← hT] at hmcd
  rw [← hT] at hmjoint
  have hDpos : 0 < ForestCorrelations.W G w {a,b,c,d} ∅ ∅ := by
    rw [hD]
    apply empty_mass_pos G w hw
    simp [ForestCorrelations.conn_empty_iff, hab, hac, had, hbc, hbd, hcd]
  have hnonneg (A B : Finset V) : 0 ≤ ForestCorrelations.W G w {a,b,c,d} A B :=
    ForestCorrelations.mass_nonneg G w hw _
  have hcomp := ForestCorrelations.two_pairs_comparison hDpos (hnonneg {a,b} ∅)
    (hnonneg {c,d} ∅) (hnonneg {a,b} {c,d})
  constructor
  · unfold ForestCorrelations.given
    rw [htotal, hmab, hmcd, hmjoint]
    exact hcomp.1.mpr hP.1
  · unfold ForestCorrelations.given
    rw [htotal, hmab, hmcd, hmjoint]
    exact hcomp.2.trans hP.2

/-- A positive B--C sector under A is precisely positive reachability of
`b,c` after deleting both `a` and `d`. -/
theorem A_pair_bc_pos_iff_reach {a b c d : V} (habc : [a,b,c].Nodup)
    (habcd : [a,b,c,d].Nodup) (hw : ∀ e, 0 ≤ w e) :
    0 < ForestCorrelations.W G w {a,b,c,d} {b,c} ∅ ↔
      ForestCorrelations.Reach G w {a,d} b c := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using habcd
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have hd : d ∉ ({a,b,c} : Finset V) := by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  obtain ⟨_, _, _, hZ, _⟩ := A_sector_masses G w habc hd
  rw [hZ, ForestCorrelations.mass_pos_iff G w hw]
  constructor
  · rintro ⟨F, _, ⟨⟨hda, hdb, _⟩, habF, _, hbcF⟩, hwF⟩
    refine ForestCorrelations.reach_of_positive_conn_avoiding G w hwF ?_ hbcF
      (ForestCorrelations.conn_refl G F b)
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact fun h => habF (ForestCorrelations.conn_symm G h)
    · exact fun h => hdb (ForestCorrelations.conn_symm G h)
  · intro hreach
    obtain ⟨F, hF, hwF, hisolated, hconn⟩ :=
      ForestCorrelations.exists_positive_forest_outside G w {a,d}
    refine ⟨F, hF, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, (hconn b c hreach.1 hreach.2.1).mpr hreach⟩, hwF⟩
    · exact fun h => had (hisolated d a (by simp) h).symm
    · exact fun h => hbd (hisolated d b (by simp) h).symm
    · exact fun h => hcd (hisolated d c (by simp) h).symm
    · exact fun h => hab (hisolated a b (by simp) h)
    · exact fun h => hac (hisolated a c (by simp) h)

/-- A positive joined three-terminal sector under A is precisely positive
connectivity of `a,b,c` after deleting `d`. -/
theorem A_triple_pos_iff_reach {a b c d : V} (habc : [a,b,c].Nodup)
    (habcd : [a,b,c,d].Nodup) (hw : ∀ e, 0 ≤ w e) :
    0 < ForestCorrelations.W G w {a,b,c,d} {a,b,c} ∅ ↔
      ForestCorrelations.Reach G w {d} a b ∧ ForestCorrelations.Reach G w {d} a c := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using habcd
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have hd : d ∉ ({a,b,c} : Finset V) := by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  obtain ⟨_, _, _, _, hT⟩ := A_sector_masses G w habc hd
  rw [hT, ForestCorrelations.mass_pos_iff G w hw]
  constructor
  · rintro ⟨F, _, ⟨⟨hda, _, _⟩, habF, hacF, _⟩, hwF⟩
    have hS : ∀ z ∈ ({d} : Finset V), ¬ ForestCorrelations.Conn G F a z := by
      intro z hz
      have hzd : z = d := Finset.mem_singleton.mp hz
      subst z
      exact fun h => hda (ForestCorrelations.conn_symm G h)
    exact ⟨ForestCorrelations.reach_of_positive_conn_avoiding G w hwF hS habF
      (ForestCorrelations.conn_refl G F a),
      ForestCorrelations.reach_of_positive_conn_avoiding G w hwF hS hacF
        (ForestCorrelations.conn_refl G F a)⟩
  · rintro ⟨habR, hacR⟩
    obtain ⟨F, hF, hwF, hisolated, hconn⟩ :=
      ForestCorrelations.exists_positive_forest_outside G w {d}
    have habF := (hconn a b habR.1 habR.2.1).mpr habR
    have hacF := (hconn a c hacR.1 hacR.2.1).mpr hacR
    refine ⟨F, hF, ⟨⟨?_, ?_, ?_⟩, habF, hacF,
      ForestCorrelations.conn_trans G (ForestCorrelations.conn_symm G habF) hacF⟩, hwF⟩
    · exact fun h => had (hisolated d a (by simp) h).symm
    · exact fun h => hbd (hisolated d b (by simp) h).symm
    · exact fun h => hcd (hisolated d c (by simp) h).symm

/-- The strict A bridge: the component witness is equivalent to positivity of
the joined three-terminal sector and the separated B--C sector. -/
theorem A_witness_iff_masses {a b c d : V} (habc : [a,b,c].Nodup)
    (habcd : [a,b,c,d].Nodup) (hw : ∀ e, 0 ≤ w e) :
    ForestCorrelations.Witness G w {a,d} {b,c} {a} ↔
      0 < ForestCorrelations.W G w {a,b,c,d} {a,b,c} ∅ ∧
        0 < ForestCorrelations.W G w {a,b,c,d} {b,c} ∅ := by
  rw [A_triple_pos_iff_reach G w habc habcd hw, A_pair_bc_pos_iff_reach G w habc habcd hw]
  have had : a ≠ d := by
    have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      simpa [and_assoc] using habcd
    exact hne.2.2.1
  rw [ForestCorrelations.witness_pair_adjacent_iff G w (S := {d}) (a := a)
    (b := b) (c := c) (by simp [had])]
  constructor
  · rintro ⟨hbcR, hbaR⟩
    have habR := ForestCorrelations.reach_symm G w hbaR
    exact ⟨⟨habR, ForestCorrelations.reach_trans G w habR
      (ForestCorrelations.reach_mono_deleted G w (Finset.subset_insert a {d}) hbcR)⟩, hbcR⟩
  · rintro ⟨⟨habR, _⟩, hbcR⟩
    exact ⟨hbcR, ForestCorrelations.reach_symm G w habR⟩

/-- On A, the covariance is nonnegative from the triple excess and is strict
exactly at the stated avoiding-component witness. -/
theorem A_covariance_of_excess {a b c d : V} (hw : ∀ e, 0 ≤ w e)
    (habc : [a,b,c].Nodup) (habcd : [a,b,c,d].Nodup)
    (hN : 0 ≤ ForestCorrelations.N G w {a,b,c,d} a b c ∧
      (0 < ForestCorrelations.N G w {a,b,c,d} a b c ↔
        ForestCorrelations.Witness G w {a,b,c,d} ∅ {a,b,c})) :
    let K := fun F => ¬ ForestCorrelations.Conn G F d a ∧
      ¬ ForestCorrelations.Conn G F d b ∧ ¬ ForestCorrelations.Conn G F d c
    let ab := fun F => ForestCorrelations.Conn G F a b
    let ac := fun F => ForestCorrelations.Conn G F a c
    ForestCorrelations.given G w ab K * ForestCorrelations.given G w ac K ≤
        ForestCorrelations.given G w (fun F => ab F ∧ ac F) K ∧
      (ForestCorrelations.given G w ab K * ForestCorrelations.given G w ac K <
        ForestCorrelations.given G w (fun F => ab F ∧ ac F) K ↔
        ForestCorrelations.Witness G w {a,d} {b,c} {a}) := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using habcd
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have hd : d ∉ ({a,b,c} : Finset V) := by simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  obtain ⟨hD, hX, hY, hZ, hT⟩ := A_sector_masses G w habc hd
  obtain ⟨htotal, hmab, hmac, hmjoint⟩ := ForestCorrelations.triple_masses_for_conditioning G w
    (fun F => ¬ ForestCorrelations.Conn G F d a ∧ ¬ ForestCorrelations.Conn G F d b ∧
      ¬ ForestCorrelations.Conn G F d c)
    (fun F => ForestCorrelations.Conn G F a b) (fun F => ForestCorrelations.Conn G F a c)
    (fun F => ForestCorrelations.Conn G F b c)
    (fun _ h₁ h₂ => ForestCorrelations.conn_trans G (ForestCorrelations.conn_symm G h₁) h₂)
    (fun _ h₁ h₂ => ForestCorrelations.conn_trans G h₁ h₂)
    (fun _ h₁ h₂ => ForestCorrelations.conn_trans G h₁ (ForestCorrelations.conn_symm G h₂))
  dsimp only at hD hX hY hZ hT
  rw [← hD, ← hX, ← hY, ← hZ, ← hT] at htotal
  rw [← hX, ← hT] at hmab
  rw [← hY, ← hT] at hmac
  rw [← hT] at hmjoint
  have hDpos : 0 < ForestCorrelations.W G w {a,b,c,d} ∅ ∅ := by
    rw [hD]
    apply empty_mass_pos G w hw
    simp [ForestCorrelations.conn_empty_iff, hab, hac, hbc, Ne.symm had, Ne.symm hbd,
      Ne.symm hcd]
  have hnonneg (A : Finset V) : 0 ≤ ForestCorrelations.W G w {a,b,c,d} A ∅ :=
    ForestCorrelations.mass_nonneg G w hw _
  have hTnonneg : 0 ≤ ForestCorrelations.W G w {a,b,c,d} {a,b,c} ∅ := hnonneg _
  have hzero (hzeroZ : ForestCorrelations.W G w {a,b,c,d} {b,c} ∅ = 0) :
      ForestCorrelations.N G w {a,b,c,d} a b c = 0 := by
    apply le_antisymm _ hN.1
    apply le_of_not_gt
    intro hpos
    obtain ⟨x, hx, hcontains, htouch⟩ := hN.2.mp hpos
    have hwit : ForestCorrelations.Witness G w {a,b,c,d} ∅ {b,c} := by
      refine ⟨x, hx, hcontains, fun v hv => htouch v ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    have hr := ForestCorrelations.reach_from_shared_component G w
      (S := {a,d}) (T := {a,b,c,d}) (by simp)
      (by simp [Ne.symm hab, hbd]) (by simp [Ne.symm hac, hcd]) hwit
    exact ((A_pair_bc_pos_iff_reach G w habc habcd hw).mpr hr).ne' hzeroZ
  have hcomp := ForestCorrelations.triple_covariance_nonneg hDpos (hnonneg {a,b})
    (hnonneg {a,c}) (hnonneg {b,c}) hTnonneg hN.1
  have hstrict := ForestCorrelations.triple_covariance_pos_iff hDpos (hnonneg {a,b})
    (hnonneg {a,c}) (hnonneg {b,c}) hTnonneg hN.1 hzero
  constructor
  · unfold ForestCorrelations.given
    rw [htotal, hmab, hmac, hmjoint]
    exact hcomp
  · unfold ForestCorrelations.given
    rw [htotal, hmab, hmac, hmjoint]
    exact hstrict.trans (A_witness_iff_masses G w habc habcd hw).symm

end ForestCorrelations.FourMasses
