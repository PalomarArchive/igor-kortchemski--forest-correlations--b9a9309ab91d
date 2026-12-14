module

public import ForestCorrelations.Forest.MassInsertion
public import ForestCorrelations.Terminal.Isolated
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

omit [Fintype E] in
private theorem massOn_congr_weight (L : Finset E) (w' : E → ℝ)
    (h : ∀ e ∈ L, w e = w' e) (A : Finset E → Prop) :
    massOn G w L A = massOn G w' L A := by
  classical
  unfold massOn
  apply Finset.sum_congr rfl
  intro F hF
  by_cases ht : IsForest G F ∧ A F
  · simp only [ite_eq_left ht]
    exact Finset.prod_congr rfl fun e he => h e ((Finset.mem_powerset.mp hF) he)
  · simp [ht]

/-- Insertion expansion expressed in terms of the zero-weight model, keeping
the original labels and the original vertex type. -/
theorem mass_update_insert_univ (e : E) (t : ℝ) (A : Finset E → Prop) :
    let zero := Function.update w e 0
    mass G (Function.update w e t) A = mass G zero A +
      t * mass G zero (fun F => e ∉ F ∧ ¬ Conn G F (G.src e) (G.dst e) ∧ A (insert e F)) := by
  classical
  let restrict := (Finset.univ : Finset E).erase e
  let zero := Function.update w e 0
  let P := fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ A (insert e F)
  have he : e ∉ restrict := Finset.notMem_erase _ _
  have huniv : insert e restrict = Finset.univ := Finset.insert_erase (Finset.mem_univ e)
  have hbase (s : ℝ) (B : Finset E → Prop) :
      massOn G (Function.update w e s) restrict B = massOn G zero restrict B := by
    apply massOn_congr_weight
    intro f hf
    simp only [zero, Function.update_of_ne (Finset.ne_of_mem_erase hf)]
  have hexpand (s : ℝ) (B : Finset E → Prop) :
      mass G (Function.update w e s) B = massOn G zero restrict B +
        s * massOn G zero restrict
          (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ B (insert e F)) := by
    rw [← massOn_univ, ← huniv, massOn_insert G _ restrict e he, Function.update_self]
    simp only [hbase]
  have hzero (B : Finset E → Prop) : mass G zero B = massOn G zero restrict B := by
    simpa only [zero_mul, add_zero] using hexpand 0 B
  have hP : massOn G zero restrict (fun F => e ∉ F ∧ P F) = massOn G zero restrict P := by
    unfold massOn
    apply Finset.sum_congr rfl
    intro F hF
    have hFe : e ∉ F := fun hm => he ((Finset.mem_powerset.mp hF) hm)
    simp [hFe]
  change mass G (Function.update w e t) A = mass G zero A + t * mass G zero (fun F => e ∉ F ∧ P F)
  rw [hexpand, hzero A, hzero (fun F => e ∉ F ∧ P F), hP]

/-- A label between two distinct terminals does not change the mass of
forests separating every terminal. -/
theorem separated_mass_update_direct (e : E) (t : ℝ) (T : Finset V)
    (hs : G.src e ∈ T) (hd : G.dst e ∈ T) :
    W G (Function.update w e t) T ∅ ∅ = W G (Function.update w e 0) T ∅ ∅ := by
  classical
  unfold W
  rw [mass_update_insert_univ]
  have noevent : mass G (Function.update w e 0) (fun F =>
      e ∉ F ∧ ¬ Conn G F (G.src e) (G.dst e) ∧ ∀ i ∈ T, ∀ j ∈ T,
        Conn G (insert e F) i j ↔ i = j ∨ (i ∈ (∅ : Finset V) ∧ j ∈ (∅ : Finset V)) ∨
          (i ∈ (∅ : Finset V) ∧ j ∈ (∅ : Finset V))) = 0 := by
    trans mass G (Function.update w e 0) (fun _ => False)
    · apply mass_congr
      intro F _
      simp only [Finset.notMem_empty, and_false, or_false, iff_false]
      rintro ⟨_, _, h⟩
      exact G.loopless e ((h _ hs _ hd).mp (conn_of_mem G (Finset.mem_insert_self _ _)))
    · simp [mass]
  rw [noevent, mul_zero, add_zero]

omit [Fintype E] in
/-- Inserting a bridge whose endpoints are terminals creates their pair
from the discrete partition, and only from that partition. -/
theorem direct_edge_pair_sector_iff (e : E) (T : Finset V) (F : Finset E)
    (hs : G.src e ∈ T) (hd : G.dst e ∈ T) :
    (e ∉ F ∧ ¬ Conn G F (G.src e) (G.dst e) ∧
      ∀ i ∈ T, ∀ j ∈ T, Conn G (insert e F) i j ↔
        i = j ∨ (i ∈ ({G.src e, G.dst e} : Finset V) ∧ j ∈ ({G.src e, G.dst e} : Finset V))) ↔
    (∀ i ∈ T, ∀ j ∈ T, Conn G F i j ↔ i = j) := by
  classical
  constructor
  · rintro ⟨_, hsep, hpair⟩ i hi j hj
    refine ⟨fun h => ?_, fun h => h ▸ conn_refl G F i⟩
    have hnew := conn_mono G (Finset.subset_insert e F) h
    rcases (hpair i hi j hj).mp hnew with same | ⟨hic, hjc⟩
    · exact same
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hic hjc
      rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl
      · rfl
      · exact (hsep h).elim
      · exact (hsep (conn_symm G h)).elim
      · rfl
  · intro h
    have hsep : ¬ Conn G F (G.src e) (G.dst e) := fun hc =>
      G.loopless e ((h _ hs _ hd).mp hc)
    refine ⟨fun hm => hsep (conn_of_mem G hm), hsep, ?_⟩
    intro i hi j hj
    rw [conn_insert, InsertionConn, h i hi j hj, h i hi _ hs, h i hi _ hd,
      h _ hd j hj, h _ hs j hj]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (eq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl eq
      · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
      · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
    · rintro (eq | ⟨hi', hj'⟩)
      · exact Or.inl eq
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl


omit [Fintype E] in
private theorem conn_insert_link_iff {e : E} (F : Finset E) {a b : V} (he : Link G e a b) (i j : V) :
    Conn G (insert e F) i j ↔ Conn G F i j ∨
      (Conn G F i a ∧ Conn G F b j) ∨ (Conn G F i b ∧ Conn G F a j) := by
  rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simp only [conn_insert, InsertionConn, hs, hd]
  · simp only [conn_insert, InsertionConn, hs, hd]
    tauto

omit [Fintype E] in
private theorem separated_link_iff {e : E} (F : Finset E) {a b : V} (he : Link G e a b) :
    (¬ Conn G F (G.src e) (G.dst e)) ↔ ¬ Conn G F a b := by
  rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simp [hs, hd]
  · rw [hs, hd]
    exact ⟨fun h h' => h (conn_symm G h'), fun h h' => h (conn_symm G h')⟩

omit [Fintype E] in
private theorem link_symm {e : E} {a b : V} (he : Link G e a b) : Link G e b a :=
  he.elim Or.inr Or.inl

omit [Fintype E] in
private theorem link_pair_eq {e : E} {a b : V} (he : Link G e a b) :
    ({G.src e, G.dst e} : Finset V) = {a,b} := by
  rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · rw [hs, hd]
  · rw [hs, hd, Finset.pair_comm]

private def exactTrace (T A B : Finset V) (F : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, Conn G F i j ↔ i = j ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B)

/-- Varying a direct terminal edge leaves unchanged any exact sector whose
partition requires that its endpoints are separated. -/
theorem W_update_direct_of_separated (e : E) (t : ℝ) (T A B : Finset V)
    (hs : G.src e ∈ T) (hd : G.dst e ∈ T)
    (h : ¬ ((G.src e ∈ A ∧ G.dst e ∈ A) ∨ (G.src e ∈ B ∧ G.dst e ∈ B))) :
    W G (Function.update w e t) T A B = W G (Function.update w e 0) T A B := by
  unfold W
  rw [mass_update_insert_univ]
  have hevent : mass G (Function.update w e 0) (fun F => e ∉ F ∧
      ¬ Conn G F (G.src e) (G.dst e) ∧ exactTrace G T A B (insert e F)) = 0 := by
    trans mass G (Function.update w e 0) (fun _ => False)
    · apply mass_congr
      intro F _
      constructor
      · rintro ⟨_, _, hNew⟩
        exact ((hNew _ hs _ hd).mp (conn_of_mem G (Finset.mem_insert_self _ _))).elim (G.loopless e) h
      · exact False.elim
    · simp [mass]
  unfold exactTrace at hevent
  rw [hevent, mul_zero, add_zero]

/-- The matching pair's mass is affine with the all-separated mass as its
coefficient when varying a direct terminal edge. -/
theorem W_update_direct_matching_pair {e : E} (t : ℝ) {a b : V} {T : Finset V}
    (ha : a ∈ T) (hb : b ∈ T) (he : Link G e a b) :
    W G (Function.update w e t) T {a,b} ∅ = W G (Function.update w e 0) T {a,b} ∅ +
      t * W G (Function.update w e 0) T ∅ ∅ := by
  have hpair := link_pair_eq G he
  have hs : G.src e ∈ T := by rcases he with ⟨hs, _⟩ | ⟨hs, _⟩ <;> simp [hs, ha, hb]
  have hd : G.dst e ∈ T := by rcases he with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd, ha, hb]
  unfold W
  rw [mass_update_insert_univ]
  congr 2
  apply mass_congr
  intro F _
  simpa only [hpair, Finset.notMem_empty, and_false, or_false] using direct_edge_pair_sector_iff G e T F hs hd

omit [Fintype E] in
private theorem conn_of_members_pair {F : Finset E} {a b i j : V}
    (hab : Conn G F a b) (hi : i ∈ ({a,b} : Finset V)) (hj : j ∈ ({a,b} : Finset V)) :
    Conn G F i j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact conn_refl G _ _
  · exact hab
  · exact conn_symm G hab
  · exact conn_refl G _ _

omit [Fintype E] in
private theorem old_pair_of_double_pair {e : E} {T : Finset V} {a b c d : V} (F : Finset E)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (he : Link G e a b) (hdist : [a,b,c,d].Nodup) :
    (e ∉ F ∧ ¬ Conn G F (G.src e) (G.dst e) ∧ exactTrace G T {a,b} {c,d} (insert e F)) ↔
      exactTrace G T {c,d} ∅ F := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using hdist
  have hL i j := conn_insert_link_iff G F he i j
  constructor
  · rintro ⟨_, hs, hNew⟩
    have hsep := (separated_link_iff G F he).mp hs
    have href (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ T) (h : Conn G F i j) :=
      (hNew i hi j hj).mp (conn_mono G (Finset.subset_insert e F) h)
    have hcb : ¬ Conn G F c b := by
      intro h
      have ht := href c hc b hb h
      simp [Ne.symm hac, Ne.symm hbc, hbc, hbd] at ht
    have hca : ¬ Conn G F c a := by
      intro h
      have ht := href c hc a ha h
      simp [Ne.symm hac, Ne.symm hbc, hac, had] at ht
    have holdCD : Conn G F c d := by
      have hn := (hNew c hc d hd).mpr (Or.inr (Or.inr ⟨by simp, by simp⟩))
      rcases (hL c d).mp hn with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (hca h).elim
      · exact (hcb h).elim
    intro i hi j hj
    constructor
    · intro h
      rcases href i hi j hj h with same | ⟨hic, hjc⟩ | hcd'
      · exact Or.inl same
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hic hjc
        rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl
        · exact Or.inl rfl
        · exact (hsep h).elim
        · exact (hsep (conn_symm G h)).elim
        · exact Or.inl rfl
      · exact Or.inr (Or.inl hcd')
    · rintro (rfl | ⟨hi', hj'⟩ | ⟨hi', _⟩)
      · exact conn_refl G F _
      · exact conn_of_members_pair G holdCD hi' hj'
      · exact (Finset.notMem_empty _ hi').elim
  · intro hOld
    have haOut : a ∉ ({c,d} : Finset V) := by simp [hac, had]
    have hbOut : b ∉ ({c,d} : Finset V) := by simp [hbc, hbd]
    have hOldA (i : V) (hi : i ∈ T) : Conn G F i a ↔ i = a := by
      simpa [haOut] using hOld i hi a ha
    have hOldB (i : V) (hi : i ∈ T) : Conn G F i b ↔ i = b := by
      simpa [hbOut] using hOld i hi b hb
    have hOldA' (j : V) (hj : j ∈ T) : Conn G F a j ↔ a = j := by
      simpa [haOut] using hOld a ha j hj
    have hOldB' (j : V) (hj : j ∈ T) : Conn G F b j ↔ b = j := by
      simpa [hbOut] using hOld b hb j hj
    have hsep := (separated_link_iff G F he).mpr (fun h => hab ((hOldB a ha).mp h))
    refine ⟨fun h => hsep (conn_of_mem G h), hsep, ?_⟩
    intro i hi j hj
    rw [hL i j, hOld i hi j hj, hOldA i hi, hOldB i hi, hOldA' j hj, hOldB' j hj]
    simp only [Finset.notMem_empty, and_false, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (old | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact old.elim Or.inl (fun h => Or.inr (Or.inr h))
      · exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
      · exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)
    · rintro (same | ⟨hi', hj'⟩ | hcd')
      · exact Or.inl (Or.inl same)
      · rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hcd')

/-- For the exact two-pair sector, a direct edge inside the first pair has
as its coefficient exactly the mass of the second pair alone. -/
theorem W_update_direct_matching_double_pair {e : E} (t : ℝ) {a b c d : V} {T : Finset V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (he : Link G e a b) (h : [a,b,c,d].Nodup) :
    W G (Function.update w e t) T {a,b} {c,d} = W G (Function.update w e 0) T {a,b} {c,d} +
      t * W G (Function.update w e 0) T {c,d} ∅ := by
  unfold W
  rw [mass_update_insert_univ]
  congr 2
  exact mass_congr G _ _ _ fun F _ => old_pair_of_double_pair G F ha hb hc hd he h

omit [Fintype E] in
private theorem refine_old_triple_pair {T : Finset V} (F : Finset E) (a b c : V)
    (hsep : ¬ Conn G F a b) (hac : Conn G F a c)
    (href : ∀ i ∈ T, ∀ j ∈ T, Conn G F i j →
      i = j ∨ i ∈ ({a,b,c} : Finset V) ∧ j ∈ ({a,b,c} : Finset V)) :
    exactTrace G T {a,c} ∅ F := by
  intro i hi j hj
  constructor
  · intro h
    rcases href i hi j hj h with same | ⟨hi', hj'⟩
    · exact Or.inl same
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
      rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hsep h).elim
      · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
      · exact (hsep (conn_symm G h)).elim
      · exact Or.inl rfl
      · exact (hsep (conn_trans G hac (conn_symm G h))).elim
      · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
      · exact (hsep (conn_trans G hac h)).elim
      · exact Or.inl rfl
  · rintro (rfl | ⟨hi', hj'⟩ | ⟨hi', _⟩)
    · exact conn_refl G _ _
    · exact conn_of_members_pair G hac hi' hj'
    · exact (Finset.notMem_empty _ hi').elim

omit [Fintype E] in
private theorem insert_triple_of_old_pair {e : E} {T : Finset V} {a b c : V} (F : Finset E)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hbc : b ≠ c)
    (he : Link G e a b) (hOld : exactTrace G T {a,c} ∅ F) :
    e ∉ F ∧ ¬ Conn G F (G.src e) (G.dst e) ∧ exactTrace G T {a,b,c} ∅ (insert e F) := by
  have hbOut : b ∉ ({a,c} : Finset V) := by simp [Ne.symm hab, hbc]
  have oldB (i : V) (hi : i ∈ T) : Conn G F i b ↔ i = b := by simpa [hbOut] using hOld i hi b hb
  have oldB' (j : V) (hj : j ∈ T) : Conn G F b j ↔ b = j := by simpa [hbOut] using hOld b hb j hj
  have hsep := (separated_link_iff G F he).mpr (fun h => hab ((oldB a ha).mp h))
  refine ⟨fun h => hsep (conn_of_mem G h), hsep, ?_⟩
  have pair_subset : ({a,c} : Finset V) ⊆ {a,b,c} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  have oldA (i : V) (hi : i ∈ T) (h : Conn G F i a) : i ∈ ({a,b,c} : Finset V) := by
    rcases (hOld i hi a ha).mp h with rfl | ⟨hi', _⟩ | ⟨hi', _⟩
    · simp
    · exact pair_subset hi'
    · exact (Finset.notMem_empty _ hi').elim
  have hac : Conn G F a c := (hOld a ha c hc).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩))
  have habNew : Conn G (insert e F) a b := Relation.EqvGen.rel _ _ ⟨e, Finset.mem_insert_self _ _, he⟩
  have allA i (hi : i ∈ ({a,b,c} : Finset V)) : Conn G (insert e F) i a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact conn_refl G _ _
    · exact conn_symm G habNew
    · exact conn_mono G (Finset.subset_insert e F) (conn_symm G hac)
  intro i hi j hj
  constructor
  · intro h
    rcases (conn_insert_link_iff G F he i j).mp h with old | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases (hOld i hi j hj).mp old with eq | ⟨hi', hj'⟩ | ⟨hi', _⟩
      · exact Or.inl eq
      · exact Or.inr (Or.inl ⟨pair_subset hi', pair_subset hj'⟩)
      · exact (Finset.notMem_empty _ hi').elim
    · exact Or.inr (Or.inl ⟨oldA i hi h₁, by simpa only [← (oldB' j hj).mp h₂] using
        (by simp : b ∈ ({a,b,c} : Finset V))⟩)
    · exact Or.inr (Or.inl ⟨by simpa only [(oldB i hi).mp h₁] using
        (by simp : b ∈ ({a,b,c} : Finset V)), oldA j hj (conn_symm G h₂)⟩)
  · rintro (rfl | ⟨hi', hj'⟩ | ⟨hi', _⟩)
    · exact conn_refl G _ _
    · exact conn_trans G (allA i hi') (conn_symm G (allA j hj'))
    · exact (Finset.notMem_empty _ hi').elim

omit [Fintype E] in
private theorem old_pairs_of_triple {e : E} {T : Finset V} {a b c : V} (F : Finset E)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (he : Link G e a b) (h : [a,b,c].Nodup) :
    (e ∉ F ∧ ¬ Conn G F (G.src e) (G.dst e) ∧ exactTrace G T {a,b,c} ∅ (insert e F)) ↔
      exactTrace G T {a,c} ∅ F ∨ exactTrace G T {b,c} ∅ F := by
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using h
  have hswap : ({b,a,c} : Finset V) = {a,b,c} := Finset.insert_comm _ _ _
  constructor
  · rintro ⟨_, hs, hNew⟩
    have hsep := (separated_link_iff G F he).mp hs
    have href (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ T) (h : Conn G F i j) :
        i = j ∨ i ∈ ({a,b,c} : Finset V) ∧ j ∈ ({a,b,c} : Finset V) := by
      simpa only [Finset.notMem_empty, and_false, or_false] using
        (hNew i hi j hj).mp (conn_mono G (Finset.subset_insert e F) h)
    have hacNew := (hNew a ha c hc).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩))
    have hEither : Conn G F a c ∨ Conn G F b c := by
      rcases (conn_insert_link_iff G F he a c).mp hacNew with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    rcases hEither with h | h
    · exact Or.inl (refine_old_triple_pair G F a b c hsep h href)
    · refine Or.inr (refine_old_triple_pair G F b a c (fun h => hsep (conn_symm G h)) h ?_)
      simpa only [hswap] using href
  · rintro (h | h)
    · exact insert_triple_of_old_pair G F ha hb hc hab hbc he h
    · simpa only [hswap] using insert_triple_of_old_pair G F hb ha hc (Ne.symm hab) hac (link_symm G he) h

/-- The matching triple gains one contribution from each of the two ways
of joining the new edge to an existing pair. -/
theorem W_update_direct_matching_triple {e : E} (t : ℝ) {a b c : V} {T : Finset V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (he : Link G e a b) (hdist : [a,b,c].Nodup) :
    W G (Function.update w e t) T {a,b,c} ∅ = W G (Function.update w e 0) T {a,b,c} ∅ +
      t * (W G (Function.update w e 0) T {a,c} ∅ + W G (Function.update w e 0) T {b,c} ∅) := by
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using hdist
  unfold W
  rw [mass_update_insert_univ]
  congr 2
  change mass G (Function.update w e 0) (fun F => e ∉ F ∧ ¬ Conn G F (G.src e) (G.dst e) ∧
    exactTrace G T {a,b,c} ∅ (insert e F)) =
      mass G (Function.update w e 0) (exactTrace G T {a,c} ∅) +
        mass G (Function.update w e 0) (exactTrace G T {b,c} ∅)
  rw [← mass_or_disjoint G _ (exactTrace G T {a,c} ∅) (exactTrace G T {b,c} ∅)]
  · exact mass_congr G _ _ _ fun F _ => old_pairs_of_triple G F ha hb hc he hdist
  · intro F _ hAC hBC
    have oldAC := (hAC a ha c hc).mpr (Or.inr (Or.inl ⟨by simp, by simp⟩))
    have impossible := (hBC a ha c hc).mp oldAC
    simp [hab, hac] at impossible

omit [Fintype E] in
private theorem endpoints_mem_of_link {e : E} {a b : V} {T : Finset V}
    (ha : a ∈ T) (hb : b ∈ T) (he : Link G e a b) : G.src e ∈ T ∧ G.dst e ∈ T := by
  rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd, ha, hb]

omit [Fintype E] in
private theorem link_of_mem_pair {e : E} {a b : V}
    (hs : G.src e ∈ ({a,b} : Finset V)) (hd : G.dst e ∈ ({a,b} : Finset V)) : Link G e a b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hd
  rcases hs with hs | hs <;> rcases hd with hd | hd
  · exact (G.loopless e (hs.trans hd.symm)).elim
  · exact Or.inl ⟨hs, hd⟩
  · exact Or.inr ⟨hs, hd⟩
  · exact (G.loopless e (hs.trans hd.symm)).elim

/-- A direct label changes no single-pair mass except its own. -/
theorem W_update_direct_nonmatching_pair {e : E} (t : ℝ) {a b : V} {T : Finset V}
    (hs : G.src e ∈ T) (hd : G.dst e ∈ T) (he : ¬ Link G e a b) :
    W G (Function.update w e t) T {a,b} ∅ = W G (Function.update w e 0) T {a,b} ∅ := by
  apply W_update_direct_of_separated G w e t T {a,b} ∅ hs hd
  rintro (⟨hs', hd'⟩ | ⟨hs', _⟩)
  · exact he (link_of_mem_pair G hs' hd')
  · exact Finset.notMem_empty _ hs'

private theorem N_swap_first (T : Finset V) (a b c : V) : N G w T a b c = N G w T b a c := by
  unfold N
  dsimp only
  rw [show ({b,a,c} : Finset V) = {a,b,c} from Finset.insert_comm _ _ _, Finset.pair_comm b a]
  ring

private theorem N_swap_last (T : Finset V) (a b c : V) : N G w T a b c = N G w T a c b := by
  unfold N
  dsimp only
  have h : ({a,c,b} : Finset V) = {a,b,c} := by rw [Finset.pair_comm c b]
  rw [h, Finset.pair_comm c b]
  ring

private theorem N_update_direct_matching (t : ℝ) {e : E} {a b c : V} {T : Finset V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (he : Link G e a b) (h : [a,b,c].Nodup) :
    N G (Function.update w e t) T a b c = N G (Function.update w e 0) T a b c := by
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using h
  obtain ⟨hs, hd⟩ := endpoints_mem_of_link G ha hb he
  have hAC := W_update_direct_of_separated G w e t T {a,c} ∅ hs hd (by
    rcases he with ⟨hs', hd'⟩ | ⟨hs', hd'⟩ <;> simp [hs', hd', Ne.symm hab, hbc])
  have hBC := W_update_direct_of_separated G w e t T {b,c} ∅ hs hd (by
    rcases he with ⟨hs', hd'⟩ | ⟨hs', hd'⟩ <;> simp [hs', hd', hab, hac])
  unfold N
  dsimp only
  rw [separated_mass_update_direct G w e t T hs hd, W_update_direct_matching_pair G w t ha hb he,
    hAC, hBC, W_update_direct_matching_triple G w t ha hb hc he h]
  ring

/-- Varying a label between any two terminals leaves the triple excess
unchanged, with any number of additional terminals in `T`. -/
theorem N_update_direct (e : E) (t : ℝ) {T : Finset V} {a b c : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (h : [a,b,c].Nodup)
    (hs : G.src e ∈ T) (hd : G.dst e ∈ T) :
    N G (Function.update w e t) T a b c = N G (Function.update w e 0) T a b c := by
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using h
  by_cases hAB : Link G e a b
  · exact N_update_direct_matching G w t ha hb hc hAB h
  by_cases hAC : Link G e a c
  · have h' : [a,c,b].Nodup := by simp [hac, hab, Ne.symm hbc]
    rw [N_swap_last G _ T a b c, N_swap_last G _ T a b c]
    exact N_update_direct_matching G w t ha hc hb hAC h'
  by_cases hBC : Link G e b c
  · have h' : [b,c,a].Nodup := by simp [hbc, Ne.symm hab, Ne.symm hac]
    rw [N_swap_first G _ T a b c, N_swap_first G _ T a b c,
      N_swap_last G _ T b a c, N_swap_last G _ T b a c]
    exact N_update_direct_matching G w t hb hc ha hBC h'
  have hnotTriple : ¬ (G.src e ∈ ({a,b,c} : Finset V) ∧ G.dst e ∈ ({a,b,c} : Finset V)) := by
    rintro ⟨hs', hd'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs' hd'
    rcases hs' with hs' | hs' | hs' <;> rcases hd' with hd' | hd' | hd'
    · exact G.loopless e (hs'.trans hd'.symm)
    · exact hAB (Or.inl ⟨hs', hd'⟩)
    · exact hAC (Or.inl ⟨hs', hd'⟩)
    · exact hAB (Or.inr ⟨hs', hd'⟩)
    · exact G.loopless e (hs'.trans hd'.symm)
    · exact hBC (Or.inl ⟨hs', hd'⟩)
    · exact hAC (Or.inr ⟨hs', hd'⟩)
    · exact hBC (Or.inr ⟨hs', hd'⟩)
    · exact G.loopless e (hs'.trans hd'.symm)
  have hTriple := W_update_direct_of_separated G w e t T {a,b,c} ∅ hs hd (by simpa using hnotTriple)
  unfold N
  dsimp only
  rw [separated_mass_update_direct G w e t T hs hd,
    W_update_direct_nonmatching_pair G w t hs hd hAB,
    W_update_direct_nonmatching_pair G w t hs hd hAC,
    W_update_direct_nonmatching_pair G w t hs hd hBC, hTriple]

private theorem W_swap_blocks (T A B : Finset V) : W G w T A B = W G w T B A := by
  apply mass_congr
  intro F _
  constructor <;> intro h i hi j hj <;> rw [h i hi j hj] <;> tauto

private theorem P_swap_pairs (T : Finset V) (a b c d : V) : P G w T a b c d = P G w T c d a b := by
  unfold P
  rw [W_swap_blocks G w T {c,d} {a,b}]
  ring

private theorem P_update_direct_matching (t : ℝ) {e : E} {a b c d : V} {T : Finset V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (he : Link G e a b)
    (h : [a,b,c,d].Nodup) :
    P G (Function.update w e t) T a b c d = P G (Function.update w e 0) T a b c d := by
  obtain ⟨_, hac, had, hbc, hbd, _⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using h
  obtain ⟨hs, ht⟩ := endpoints_mem_of_link G ha hb he
  have hCD := W_update_direct_of_separated G w e t T {c,d} ∅ hs ht (by
    rcases he with ⟨hs', hd'⟩ | ⟨hs', hd'⟩ <;> simp [hs', hd', hac, had, hbc, hbd])
  unfold P
  rw [separated_mass_update_direct G w e t T hs ht, W_update_direct_matching_pair G w t ha hb he,
    hCD, W_update_direct_matching_double_pair G w t ha hb hc hd he h]
  ring

/-- Varying a label between any two terminals leaves the two-pair excess
unchanged, with any number of additional terminals in `T`. -/
theorem P_update_direct (e : E) (t : ℝ) {T : Finset V} {a b c d : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (h : [a,b,c,d].Nodup)
    (hs : G.src e ∈ T) (ht : G.dst e ∈ T) :
    P G (Function.update w e t) T a b c d = P G (Function.update w e 0) T a b c d := by
  by_cases hAB : Link G e a b
  · exact P_update_direct_matching G w t ha hb hc hd hAB h
  by_cases hCD : Link G e c d
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
        simpa [and_assoc] using h
    have h' : [c,d,a,b].Nodup := by simp [hcd, Ne.symm hac, Ne.symm hbc, Ne.symm had, Ne.symm hbd, hab]
    rw [P_swap_pairs G _ T a b c d, P_swap_pairs G _ T a b c d]
    exact P_update_direct_matching G w t hc hd ha hb hCD h'
  have hDouble := W_update_direct_of_separated G w e t T {a,b} {c,d} hs ht (by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hAB (link_of_mem_pair G h₁ h₂)
    · exact hCD (link_of_mem_pair G h₁ h₂))
  unfold P
  rw [separated_mass_update_direct G w e t T hs ht,
    W_update_direct_nonmatching_pair G w t hs ht hAB,
    W_update_direct_nonmatching_pair G w t hs ht hCD, hDouble]


omit [Fintype E] in
private theorem label_ne_of_link_outside {e g : E} {S : Finset V} {x y : V}
    (hs : G.src e ∈ S) (hd : G.dst e ∈ S) (hx : x ∉ S) (hlink : Link G g x y) : g ≠ e := by
  intro h
  subst g
  rcases hlink with ⟨h, _⟩ | ⟨_, h⟩
  · exact hx (h ▸ hs)
  · exact hx (h ▸ hd)

omit [Fintype E] in
/-- Updating a label internal to the excluded set cannot change positive
connectivity in its complement. -/
theorem reach_update_direct (e : E) (t : ℝ) (S : Finset V) (x y : V)
    (hs : G.src e ∈ S) (hd : G.dst e ∈ S) :
    Reach G (Function.update w e t) S x y ↔ Reach G w S x y := by
  constructor
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨hx, hy, Relation.EqvGen.mono (fun i j ⟨hi, hj, g, hg, hlink⟩ => ?_) x y hxy⟩
    exact ⟨hi, hj, g, by rwa [Function.update_of_ne (label_ne_of_link_outside G hs hd hi hlink)] at hg, hlink⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨hx, hy, Relation.EqvGen.mono (fun i j ⟨hi, hj, g, hg, hlink⟩ => ?_) x y hxy⟩
    exact ⟨hi, hj, g, by rwa [Function.update_of_ne (label_ne_of_link_outside G hs hd hi hlink)], hlink⟩

omit [Fintype E] in
/-- An edge internal to the excluded set cannot affect a positive component
witness or one of its positive attachments. -/
theorem witness_update_direct (e : E) (t : ℝ) (S B A : Finset V)
    (hs : G.src e ∈ S) (hd : G.dst e ∈ S) :
    Witness G (Function.update w e t) S B A ↔ Witness G w S B A := by
  constructor
  · rintro ⟨x, hx, hB, hA⟩
    refine ⟨x, hx, fun b hb => (reach_update_direct G w e t S x b hs hd).mp (hB b hb), ?_⟩
    intro a ha
    obtain ⟨y, hxy, g, hg, hlink⟩ := hA a ha
    refine ⟨y, (reach_update_direct G w e t S x y hs hd).mp hxy, g, ?_, hlink⟩
    rwa [Function.update_of_ne (label_ne_of_link_outside G hs hd hxy.2.1 hlink)] at hg
  · rintro ⟨x, hx, hB, hA⟩
    refine ⟨x, hx, fun b hb => (reach_update_direct G w e t S x b hs hd).mpr (hB b hb), ?_⟩
    intro a ha
    obtain ⟨y, hxy, g, hg, hlink⟩ := hA a ha
    refine ⟨y, (reach_update_direct G w e t S x y hs hd).mpr hxy, g, ?_, hlink⟩
    rwa [Function.update_of_ne (label_ne_of_link_outside G hs hd hxy.2.1 hlink)]

omit [Fintype E] in
/-- Delete the terminal-to-terminal labels by setting their weights to zero. -/
@[expose] noncomputable def zeroDirectWeights (T : Finset V) : E → ℝ :=
  fun e => if G.src e ∈ T ∧ G.dst e ∈ T then 0 else w e

omit [Fintype E] in
theorem zeroDirectWeights_at_direct (T : Finset V) {e : E} (hs : G.src e ∈ T) (hd : G.dst e ∈ T) :
    zeroDirectWeights G w T e = 0 := by simp [zeroDirectWeights, hs, hd]

omit [Fintype E] in
theorem zeroDirectWeights_nonneg (T : Finset V) (hw : ∀ e, 0 ≤ w e) :
    ∀ e, 0 ≤ zeroDirectWeights G w T e := by
  intro e
  unfold zeroDirectWeights
  split
  · exact le_rfl
  · exact hw e

private theorem unchanged_of_zeroDirectWeights {β : Sort*} (T : Finset V) (Q : (E → ℝ) → β)
    (hLocal : ∀ (v : E → ℝ) (e : E), G.src e ∈ T → G.dst e ∈ T → Q (Function.update v e 0) = Q v) :
    Q (zeroDirectWeights G w T) = Q w := by
  classical
  let direct := (Finset.univ : Finset E).filter fun e => G.src e ∈ T ∧ G.dst e ∈ T
  let weight := fun (L : Finset E) (e : E) => if e ∈ L then 0 else w e
  have loop (L : Finset E) (hL : L ⊆ direct) : Q (weight L) = Q w := by
    induction L using Finset.induction_on with
    | empty => simp [weight]
    | @insert e L he ih =>
      have hw : weight (insert e L) = Function.update (weight L) e 0 := by
        funext g
        by_cases hg : g = e <;> simp [weight, hg]
      obtain ⟨hs, hd⟩ := (Finset.mem_filter.mp (hL (Finset.mem_insert_self _ _))).2
      rw [hw, hLocal (weight L) e hs hd, ih ((Finset.subset_insert e L).trans hL)]
  have hweight : zeroDirectWeights G w T = weight direct := by
    funext g
    simp [zeroDirectWeights, weight, direct]
  rw [hweight, loop direct (Finset.Subset.rfl)]

/-- Deleting all terminal-to-terminal labels preserves the triple excess. -/
theorem N_zeroDirectWeights_eq {T : Finset V} {a b c : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (h : [a,b,c].Nodup) :
    N G (zeroDirectWeights G w T) T a b c = N G w T a b c := by
  apply unchanged_of_zeroDirectWeights G w T (fun v => N G v T a b c)
  intro v e hs hd
  simpa only [Function.update_eq_self] using (N_update_direct G v e (v e) ha hb hc h hs hd).symm

/-- Deleting all terminal-to-terminal labels preserves the two-pair excess. -/
theorem P_zeroDirectWeights_eq {T : Finset V} {a b c d : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (h : [a,b,c,d].Nodup) :
    P G (zeroDirectWeights G w T) T a b c d = P G w T a b c d := by
  apply unchanged_of_zeroDirectWeights G w T (fun v => P G v T a b c d)
  intro v e hs ht
  simpa only [Function.update_eq_self] using (P_update_direct G v e (v e) ha hb hc hd h hs ht).symm

/-- Deleting all labels internal to the excluded set preserves the witness
condition. -/
theorem witness_zeroDirectWeights (T B A : Finset V) :
    Witness G (zeroDirectWeights G w T) T B A ↔ Witness G w T B A := by
  apply Iff.of_eq
  apply unchanged_of_zeroDirectWeights G w T (fun v => Witness G v T B A)
  intro v e hs hd
  exact propext (witness_update_direct G v e 0 T B A hs hd)

end ForestCorrelations
