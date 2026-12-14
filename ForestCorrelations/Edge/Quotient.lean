module

public import ForestCorrelations.Forest.Contract
public import ForestCorrelations.Terminal.ThreeMasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The quotient in the disjoint-edge estimate

After contracting one label, the exact sectors of its two endpoints and the
other two vertices are compared with the sectors of the original four vertices.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E) (f : E)

private theorem conn_swap (F : Finset E) (x y : V) : Conn G F x y ↔ Conn G F y x :=
  ⟨conn_symm G, conn_symm G⟩

/-- The two ways of using the contracted edge to connect the outside pair. -/
theorem conn_insert_ends_iff (F : Finset E) (a b : V) :
    Conn G (insert f F) a b ↔ Conn G F a b ∨
      (Conn G F a (G.src f) ∧ Conn G F b (G.dst f)) ∨
      (Conn G F a (G.dst f) ∧ Conn G F b (G.src f)) := by
  rw [conn_insert, InsertionConn, conn_swap G F (G.dst f) b, conn_swap G F (G.src f) b]

/-- Connections to the contracted vertex are exactly connections to one of
the two original endpoints. -/
theorem conn_insert_to_end_iff (F : Finset E) (a : V) :
    Conn G (insert f F) a (G.src f) ↔
      Conn G F a (G.src f) ∨ Conn G F a (G.dst f) := by
  rw [conn_insert_ends_iff]
  have h := conn_refl G F (G.src f)
  tauto

private theorem eqv_agree_four {R Q : V → V → Prop} (hR : Equivalence R) (hQ : Equivalence Q)
    (a b c d : V) :
    (∀ i ∈ ({a,b,c,d} : Finset V), ∀ j ∈ ({a,b,c,d} : Finset V), R i j ↔ Q i j) ↔
      ((R a b ↔ Q a b) ∧ (R a c ↔ Q a c) ∧ (R a d ↔ Q a d) ∧
        (R b c ↔ Q b c) ∧ (R b d ↔ Q b d) ∧ (R c d ↔ Q c d)) := by
  constructor
  · intro h
    exact ⟨h a (by simp) b (by simp), h a (by simp) c (by simp), h a (by simp) d (by simp),
      h b (by simp) c (by simp), h b (by simp) d (by simp), h c (by simp) d (by simp)⟩
  · rintro ⟨hab, hac, had, hbc, hbd, hcd⟩ i hi j hj
    have symR (x y : V) : R x y ↔ R y x := ⟨hR.symm, hR.symm⟩
    have symQ (x y : V) : Q x y ↔ Q y x := ⟨hQ.symm, hQ.symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first
      | exact iff_of_true (hR.refl _) (hQ.refl _)
      | assumption
      | exact (symR _ _).trans (Iff.trans (by assumption) (symQ _ _))

omit G in
private theorem singleBlock_equivalence (U : Finset V) :
    Equivalence (fun x y => x = y ∨ x ∈ U ∧ y ∈ U) := by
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

private theorem W_eq_mass_four_single [Fintype E] (w : E → ℝ) {a b c d : V}
    (h : [a,b,c,d].Nodup) (U : Finset V) :
    W G w {a,b,c,d} U ∅ = mass G w (fun F =>
      (Conn G F a b ↔ a ∈ U ∧ b ∈ U) ∧ (Conn G F a c ↔ a ∈ U ∧ c ∈ U) ∧
      (Conn G F a d ↔ a ∈ U ∧ d ∈ U) ∧ (Conn G F b c ↔ b ∈ U ∧ c ∈ U) ∧
      (Conn G F b d ↔ b ∈ U ∧ d ∈ U) ∧ (Conn G F c d ↔ c ∈ U ∧ d ∈ U)) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using h
  apply mass_congr
  intro F _
  simpa only [Finset.notMem_empty, and_false, or_false, false_or, hab, hac, had, hbc, hbd, hcd] using
    eqv_agree_four (conn_equivalence G F) (singleBlock_equivalence U) a b c d

/-- Six pairwise connection indicators for the single-block sectors on four
terminals. The variables appear in the order `ab`, `ac`, `ad`, `bc`, `bd`, `cd`. -/
theorem four_single_sector_masses [Fintype E] (w : E → ℝ) {a b c d : V}
    (h : [a,b,c,d].Nodup) :
    let T : Finset V := {a,b,c,d}
    W G w T ∅ ∅ = mass G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧
      ¬ Conn G F a d ∧ ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d) ∧
    W G w T {a,b} ∅ = mass G w (fun F => Conn G F a b ∧ ¬ Conn G F a c ∧
      ¬ Conn G F a d ∧ ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d) ∧
    W G w T {a,c} ∅ = mass G w (fun F => ¬ Conn G F a b ∧ Conn G F a c ∧
      ¬ Conn G F a d ∧ ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d) ∧
    W G w T {a,d} ∅ = mass G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧
      Conn G F a d ∧ ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d) ∧
    W G w T {b,c} ∅ = mass G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧
      ¬ Conn G F a d ∧ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d) ∧
    W G w T {b,d} ∅ = mass G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧
      ¬ Conn G F a d ∧ ¬ Conn G F b c ∧ Conn G F b d ∧ ¬ Conn G F c d) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [W_eq_mass_four_single G w h] <;>
    simp [hab, hac, had, hbc, hbd, hcd, Ne.symm hab, Ne.symm hac, Ne.symm had,
      Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]

/-- Contracting an edge disjoint from two distinguished vertices leaves
three distinct terminal images. -/
theorem quotient_triple_nodup {a b : V} (h : [a,b,G.src f,G.dst f].Nodup) :
    [contractVertex G f a, contractVertex G f b, contractVertex G f (G.src f)].Nodup := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ : a ≠ b ∧ a ≠ G.src f ∧ a ≠ G.dst f ∧
      b ≠ G.src f ∧ b ≠ G.dst f ∧ G.src f ≠ G.dst f := by simpa [and_assoc] using h
  have hinj := contractVertex_injOn G f (T := {a,b,G.src f}) (Or.inr (by
    simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]))
  have ha : a ∈ ({a,b,G.src f} : Finset V) := by simp
  have hb : b ∈ ({a,b,G.src f} : Finset V) := by simp
  have hc : G.src f ∈ ({a,b,G.src f} : Finset V) := by simp
  have hab' : contractVertex G f a ≠ contractVertex G f b := fun he => hab (hinj ha hb he)
  have hac' : contractVertex G f a ≠ contractVertex G f (G.src f) := fun he => hac (hinj ha hc he)
  have hbc' : contractVertex G f b ≠ contractVertex G f (G.src f) := fun he => hbc (hinj hb hc he)
  have hac'' : contractVertex G f a ≠ contractVertex G f (G.dst f) := by simpa using hac'
  have hbc'' : contractVertex G f b ≠ contractVertex G f (G.dst f) := by simpa using hbc'
  simp [hab', hac'', hbc'']


private theorem quotient_sector_propositions (x y z p q r : Prop)
    (hyz : y → z → r) (hpq : p → q → r)
    (hxy : x → y → p) (hxz : x → z → q) :
    let X := x ∨ (y ∧ q) ∨ (z ∧ p)
    let Y := y ∨ z
    let Z := p ∨ q
    ((¬ r ∧ ¬ X ∧ ¬ Y ∧ ¬ Z) ↔ (¬ x ∧ ¬ y ∧ ¬ z ∧ ¬ p ∧ ¬ q ∧ ¬ r)) ∧
    ((¬ r ∧ X ∧ ¬ Y ∧ ¬ Z) ↔ (x ∧ ¬ y ∧ ¬ z ∧ ¬ p ∧ ¬ q ∧ ¬ r)) ∧
    ((¬ r ∧ ¬ X ∧ Y ∧ ¬ Z) ↔
      (¬ x ∧ y ∧ ¬ z ∧ ¬ p ∧ ¬ q ∧ ¬ r) ∨ (¬ x ∧ ¬ y ∧ z ∧ ¬ p ∧ ¬ q ∧ ¬ r)) ∧
    ((¬ r ∧ ¬ X ∧ ¬ Y ∧ Z) ↔
      (¬ x ∧ ¬ y ∧ ¬ z ∧ p ∧ ¬ q ∧ ¬ r) ∨ (¬ x ∧ ¬ y ∧ ¬ z ∧ ¬ p ∧ q ∧ ¬ r)) ∧
    ((¬ r ∧ X ∧ Y ∧ Z) ↔
      (x ∧ y ∧ ¬ z ∧ p ∧ ¬ q ∧ ¬ r) ∨ (x ∧ ¬ y ∧ z ∧ ¬ p ∧ q ∧ ¬ r) ∨
        (¬ x ∧ y ∧ ¬ z ∧ ¬ p ∧ q ∧ ¬ r) ∨ (¬ x ∧ ¬ y ∧ z ∧ p ∧ ¬ q ∧ ¬ r)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear hyz hpq hxy hxz
    tauto
  · clear hyz hpq hxy hxz
    tauto
  · clear hpq hxy hxz
    tauto
  · clear hyz hxy hxz
    tauto
  · constructor
    · rintro ⟨hr, hx | ⟨hy, hq⟩ | ⟨hz, hp⟩, hY, _⟩
      · rcases hY with hy | hz
        · have hp := hxy hx hy
          exact Or.inl ⟨hx, hy, fun hz => hr (hyz hy hz), hp, fun hq => hr (hpq hp hq), hr⟩
        · have hq := hxz hx hz
          exact Or.inr (Or.inl ⟨hx, fun hy => hr (hyz hy hz), hz, fun hp => hr (hpq hp hq), hq, hr⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨fun hx => hr (hpq (hxy hx hy) hq), hy,
          fun hz => hr (hyz hy hz), fun hp => hr (hpq hp hq), hq, hr⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨fun hx => hr (hpq hp (hxz hx hz)),
          fun hy => hr (hyz hy hz), hz, hp, fun hq => hr (hpq hp hq), hr⟩))
    · rintro (⟨hx, hy, _, hp, _, hr⟩ | ⟨hx, _, hz, _, hq, hr⟩ |
        ⟨_, hy, _, _, hq, hr⟩ | ⟨_, _, hz, hp, _, hr⟩)
      · exact ⟨hr, Or.inl hx, Or.inl hy, Or.inl hp⟩
      · exact ⟨hr, Or.inl hx, Or.inr hz, Or.inr hq⟩
      · exact ⟨hr, Or.inr (Or.inl ⟨hy, hq⟩), Or.inl hy, Or.inr hq⟩
      · exact ⟨hr, Or.inr (Or.inr ⟨hz, hp⟩), Or.inr hz, Or.inl hp⟩

/-- Pullback of all five quotient sectors under the condition separating the
contracted endpoints. In the last case the original trace is either one triple
and one singleton or two disjoint cross pairs. -/
theorem quotient_sector_events (F : Finset E) (a b : V) :
    let c := G.src f
    let d := G.dst f
    let x := Conn G F a b
    let y := Conn G F a c
    let z := Conn G F a d
    let p := Conn G F b c
    let q := Conn G F b d
    let r := Conn G F c d
    let X := Conn G (insert f F) a b
    let Y := Conn G (insert f F) a c
    let Z := Conn G (insert f F) b c
    ((¬ r ∧ ¬ X ∧ ¬ Y ∧ ¬ Z) ↔ (¬ x ∧ ¬ y ∧ ¬ z ∧ ¬ p ∧ ¬ q ∧ ¬ r)) ∧
    ((¬ r ∧ X ∧ ¬ Y ∧ ¬ Z) ↔ (x ∧ ¬ y ∧ ¬ z ∧ ¬ p ∧ ¬ q ∧ ¬ r)) ∧
    ((¬ r ∧ ¬ X ∧ Y ∧ ¬ Z) ↔
      (¬ x ∧ y ∧ ¬ z ∧ ¬ p ∧ ¬ q ∧ ¬ r) ∨ (¬ x ∧ ¬ y ∧ z ∧ ¬ p ∧ ¬ q ∧ ¬ r)) ∧
    ((¬ r ∧ ¬ X ∧ ¬ Y ∧ Z) ↔
      (¬ x ∧ ¬ y ∧ ¬ z ∧ p ∧ ¬ q ∧ ¬ r) ∨ (¬ x ∧ ¬ y ∧ ¬ z ∧ ¬ p ∧ q ∧ ¬ r)) ∧
    ((¬ r ∧ X ∧ Y ∧ Z) ↔
      (x ∧ y ∧ ¬ z ∧ p ∧ ¬ q ∧ ¬ r) ∨ (x ∧ ¬ y ∧ z ∧ ¬ p ∧ q ∧ ¬ r) ∨
        (¬ x ∧ y ∧ ¬ z ∧ ¬ p ∧ q ∧ ¬ r) ∨ (¬ x ∧ ¬ y ∧ z ∧ p ∧ ¬ q ∧ ¬ r)) := by
  dsimp only
  rw [conn_insert_ends_iff, conn_insert_to_end_iff, conn_insert_to_end_iff]
  have hac_ad : Conn G F a (G.src f) → Conn G F a (G.dst f) → Conn G F (G.src f) (G.dst f) :=
    fun hy hz => conn_trans G (conn_symm G hy) hz
  have hbc_bd : Conn G F b (G.src f) → Conn G F b (G.dst f) → Conn G F (G.src f) (G.dst f) :=
    fun hy hz => conn_trans G (conn_symm G hy) hz
  have hab_ac : Conn G F a b → Conn G F a (G.src f) → Conn G F b (G.src f) :=
    fun hx hy => conn_trans G (conn_symm G hx) hy
  have hab_ad : Conn G F a b → Conn G F a (G.dst f) → Conn G F b (G.dst f) :=
    fun hx hy => conn_trans G (conn_symm G hx) hy
  exact quotient_sector_propositions _ _ _ _ _ _ hac_ad hbc_bd hab_ac hab_ad


private theorem mass_quotient_three [Fintype E] [Fintype (ContractLabel G f)]
    (w : E → ℝ) (a b : V) (P : Prop → Prop → Prop → Prop) :
    let c := G.src f
    let d := G.dst f
    let q := contractVertex G f
    let Q := contract G f
    mass Q (fun e => w e.val) (fun F =>
      P (Conn Q F (q a) (q b)) (Conn Q F (q a) (q c)) (Conn Q F (q b) (q c))) =
      mass G w (fun F => ¬ Conn G F c d ∧
        P (Conn G (insert f F) a b) (Conn G (insert f F) a c) (Conn G (insert f F) b c)) := by
  dsimp only
  rw [← mass_contract_eq_mass_separated G f w]
  apply mass_congr
  intro F _
  simp only [conn_contract_iff, contractRestore]


/-- The discrete and pair sector masses of the quotient, expressed in terms
of exact four-terminal masses before contraction. -/
theorem quotient_sector_masses [Fintype E] [Fintype (ContractLabel G f)]
    (w : E → ℝ) {a b : V} (h : [a,b,G.src f,G.dst f].Nodup) :
    let _ : DecidableEq (ContractVertex G f) := Classical.decEq _
    let c := G.src f
    let d := G.dst f
    let q := contractVertex G f
    let Q := contract G f
    let T : Finset V := {a,b,c,d}
    let Tq : Finset (ContractVertex G f) := {q a,q b,q c}
    let v : ContractLabel G f → ℝ := fun e => w e.val
    W Q v Tq ∅ ∅ = W G w T ∅ ∅ ∧
      W Q v Tq {q a,q b} ∅ = W G w T {a,b} ∅ ∧
      W Q v Tq {q a,q c} ∅ = W G w T {a,c} ∅ + W G w T {a,d} ∅ ∧
      W Q v Tq {q b,q c} ∅ = W G w T {b,c} ∅ + W G w T {b,d} ∅ := by
  obtain ⟨hD, hAB, hAC, hAD, hBC, hBD⟩ := four_single_sector_masses G w h
  obtain ⟨hqD, hqAB, hqAC, hqBC, _⟩ :=
    three_masses (contract G f) (fun e => w e.val) (quotient_triple_nodup G f h)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hqD, hD, mass_quotient_three G f w a b (fun x y z => ¬ x ∧ ¬ y ∧ ¬ z)]
    exact mass_congr G w _ _ fun F _ => (quotient_sector_events G f F a b).1
  · rw [hqAB, hAB, mass_quotient_three G f w a b (fun x y z => x ∧ ¬ y ∧ ¬ z)]
    exact mass_congr G w _ _ fun F _ => (quotient_sector_events G f F a b).2.1
  · rw [hqAC, hAC, hAD, mass_quotient_three G f w a b (fun x y z => ¬ x ∧ y ∧ ¬ z),
      ← mass_or_disjoint G w _ _ (fun _ _ h₁ h₂ => h₂.2.1 h₁.2.1)]
    exact mass_congr G w _ _ fun F _ => (quotient_sector_events G f F a b).2.2.1
  · rw [hqBC, hBC, hBD, mass_quotient_three G f w a b (fun x y z => ¬ x ∧ ¬ y ∧ z),
      ← mass_or_disjoint G w _ _ (fun _ _ h₁ h₂ => h₂.2.2.2.1 h₁.2.2.2.1)]
    exact mass_congr G w _ _ fun F _ => (quotient_sector_events G f F a b).2.2.2.1


private theorem mass_three_as_exact [Fintype E] (w : E → ℝ) {a b c : V}
    (h : [a,b,c].Nodup) :
    let T : Finset V := {a,b,c}
    let D := W G w T ∅ ∅
    let X := W G w T {a,b} ∅
    let Y := W G w T {a,c} ∅
    let Z := W G w T {b,c} ∅
    let I := W G w T {a,b,c} ∅
    mass G w (fun _ => True) = D + X + Y + Z + I ∧
      mass G w (fun F => ¬ Conn G F a b) = D + Y + Z := by
  let A := fun F => Conn G F a b
  let B := fun F => Conn G F a c
  let C := fun F => Conn G F b c
  obtain ⟨hTotal, hA, _, _⟩ := triple_masses_unconditioned G w A B C
    (fun _ h₁ h₂ => conn_trans G (conn_symm G h₁) h₂)
    (fun _ h₁ h₂ => conn_trans G h₁ h₂)
    (fun _ h₁ h₂ => conn_trans G h₁ (conn_symm G h₂))
  have hSplit : mass G w (fun _ => True) = mass G w A + mass G w (fun F => ¬ A F) := by
    rw [← mass_or_disjoint G w _ _ (fun _ _ h₁ h₂ => h₂ h₁)]
    exact mass_congr G w _ _ fun F _ => ⟨fun _ => Classical.em (A F), fun _ => trivial⟩
  obtain ⟨hD, hX, hY, hZ, hI⟩ := three_masses G w h
  dsimp only
  rw [hD, hX, hY, hZ, hI]
  dsimp only [A, B, C] at hTotal hA hSplit
  exact ⟨hTotal, by linarith only [hTotal, hA, hSplit]⟩

/-- The mass permitting insertion of `f` is the full quotient mass. The
mass permitting both insertions is the quotient mass separating the outside
pair, so only three quotient sectors contribute. -/
theorem quotient_free_masses [Fintype E] [Fintype (ContractLabel G f)]
    (w : E → ℝ) {a b : V} (h : [a,b,G.src f,G.dst f].Nodup) :
    let _ : DecidableEq (ContractVertex G f) := Classical.decEq _
    let c := G.src f
    let d := G.dst f
    let q := contractVertex G f
    let Q := contract G f
    let Tq : Finset (ContractVertex G f) := {q a,q b,q c}
    let v : ContractLabel G f → ℝ := fun e => w e.val
    let D := W Q v Tq ∅ ∅
    let X := W Q v Tq {q a,q b} ∅
    let Y := W Q v Tq {q a,q c} ∅
    let Z := W Q v Tq {q b,q c} ∅
    let I := W Q v Tq {q a,q b,q c} ∅
    mass G w (fun F => ¬ Conn G F c d) = D + X + Y + Z + I ∧
      mass G w (fun F => ¬ Conn G F c d ∧ ¬ Conn G (insert f F) a b) = D + Y + Z := by
  obtain ⟨hTotal, hSeparate⟩ := mass_three_as_exact (contract G f) (fun e => w e.val)
    (quotient_triple_nodup G f h)
  dsimp only
  constructor
  · simpa only [and_true] using
      (mass_contract_eq_mass_separated G f w (fun _ => True)).symm.trans hTotal
  · exact (mass_quotient_three G f w a b (fun x _ _ => ¬ x)).symm.trans hSeparate

private theorem quotient_arithmetic (D R S Z I : ℝ) (hD : D ≠ 0) :
    (D + R + S) / D = 1 + R / D + S / D ∧
      (D + Z + R + S + I) / D = (1 + R / D) * (1 + S / D) +
        ((D + R + S) / D) * (Z / D) + (D * I - (Z * R + Z * S + R * S)) / D ^ 2 := by
  constructor <;> field_simp [hD]
  all_goals ring

/-- Lemma 4.2. The two insertion masses, normalized by the original discrete
mass, are expressed using the cross-pair masses and the quotient excess.
Only the sign of the latter uses the weak triple inequality. -/
theorem disjoint_edge_quotient_identity [Fintype E] [Fintype (ContractLabel G f)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {a b : V}
    (h : [a,b,G.src f,G.dst f].Nodup)
    (hWeak : let _ : DecidableEq (ContractVertex G f) := Classical.decEq _
      let q := contractVertex G f
      0 ≤ N (contract G f) (fun e => w e.val) {q a,q b,q (G.src f)} (q a) (q b) (q (G.src f))) :
    let _ : DecidableEq (ContractVertex G f) := Classical.decEq _
    let c := G.src f
    let d := G.dst f
    let q := contractVertex G f
    let T : Finset V := {a,b,c,d}
    let Tq : Finset (ContractVertex G f) := {q a,q b,q c}
    let D := W G w T ∅ ∅
    let r₀ := (W G w T {a,c} ∅ + W G w T {a,d} ∅) / D
    let r₁ := (W G w T {b,c} ∅ + W G w T {b,d} ∅) / D
    let z := W G w T {a,b} ∅ / D
    let u := mass G w (fun F => ¬ Conn G F c d ∧ ¬ Conn G (insert f F) a b) / D
    let B := mass G w (fun F => ¬ Conn G F c d) / D
    let excess := N (contract G f) (fun e => w e.val) Tq (q a) (q b) (q c) / D ^ 2
    u = 1 + r₀ + r₁ ∧ B = (1 + r₀) * (1 + r₁) + u * z + excess ∧ 0 ≤ excess := by
  have hDpos : 0 < W G w {a,b,G.src f,G.dst f} ∅ ∅ := by
    apply lt_of_lt_of_le zero_lt_one (one_le_mass G w hw ?_)
    intro x _ y _
    simp [conn_empty_iff]
  obtain ⟨hD, hX, hY, hZ⟩ := quotient_sector_masses G f w h
  obtain ⟨hB, hU⟩ := quotient_free_masses G f w h
  dsimp only
  refine ⟨?_, ?_, div_nonneg hWeak (sq_nonneg _)⟩
  · rw [hU, hD, hY, hZ]
    exact (quotient_arithmetic _ _ _ 0 0 hDpos.ne').1
  · rw [hB, hU]
    dsimp only [N]
    rw [hD, hX, hY, hZ]
    exact (quotient_arithmetic _ _ _ _ _ hDpos.ne').2

end ForestCorrelations

end
