module

public import ForestCorrelations.Forest.Insertion
public import ForestCorrelations.Forest.Mass
public import ForestCorrelations.Forest.MassInsertion
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.Card

/-!
# Labelled edge contraction

The target of the contracted label is represented by its source. Surviving
labels keep their identities, even when their new endpoints coincide with the
endpoints of other surviving labels.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} (G : Network V E) (g : E)

abbrev ContractVertex := {x : V // x ≠ G.dst g}

/-- Quotient map for the identification induced by a labelled edge. -/
def contractVertex (x : V) : ContractVertex G g :=
  if h : x = G.dst g then ⟨G.src g, G.loopless g⟩ else ⟨x, h⟩

@[simp] theorem contractVertex_coe (x : ContractVertex G g) :
    contractVertex G g x.val = x := dite_eq_right x.property

@[simp] theorem contractVertex_endpoints :
    contractVertex G g (G.src g) = contractVertex G g (G.dst g) := by
  simp [contractVertex, G.loopless g]

/-- Labels whose endpoints still differ after contraction. -/
abbrev ContractLabel := {e : E //
  contractVertex G g (G.src e) ≠ contractVertex G g (G.dst e)}

/-- Contract a label and discard the resulting loops, keeping all other labels. -/
def contract : Network (ContractVertex G g) (ContractLabel G g) where
  src e := contractVertex G g (G.src e.val)
  dst e := contractVertex G g (G.dst e.val)
  loopless e := e.property

/-- View the surviving labels as original labels. -/
def contractLift (F : Finset (ContractLabel G g)) : Finset E :=
  F.map (Function.Embedding.subtype _)

/-- Lift a contracted forest by restoring the label contracted in the quotient. -/
def contractRestore (F : Finset (ContractLabel G g)) : Finset E :=
  insert g (contractLift G g F)

theorem contractLabel_ne (e : ContractLabel G g) : e.val ≠ g := by
  intro he
  exact e.property (by simpa only [he] using contractVertex_endpoints G g)

theorem notMem_contractLift (F : Finset (ContractLabel G g)) :
    g ∉ contractLift G g F := by
  intro h
  obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
  exact contractLabel_ne G g e he

private theorem conn_contractVertex_val (F : Finset (ContractLabel G g)) (x : V) :
    Conn G (contractRestore G g F) (contractVertex G g x).val x := by
  classical
  by_cases hx : x = G.dst g
  · subst x
    simpa [contractVertex] using (conn_of_mem G (e := g)
      (F := contractRestore G g F) (Finset.mem_insert_self _ _))
  · simpa [contractVertex, hx] using conn_refl G (contractRestore G g F) x

private theorem conn_restore_of_survivors (F : Finset (ContractLabel G g))
    {x y : ContractVertex G g} (h : Conn (contract G g) F x y) :
    Conn G (contractRestore G g F) x.val y.val := by
  classical
  induction h with
  | rel a b h =>
    obtain ⟨e, he, hab⟩ := h
    have hl : e.val ∈ contractRestore G g F :=
      Finset.mem_insert_of_mem (Finset.mem_map_of_mem (Function.Embedding.subtype _) he)
    have heConn := conn_of_mem G hl
    have ha := conn_contractVertex_val G g F (G.src e.val)
    have hb := conn_contractVertex_val G g F (G.dst e.val)
    have hEnds := conn_trans G ha (conn_trans G heConn (conn_symm G hb))
    rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · change contractVertex G g (G.src e.val) = a at h₁
      change contractVertex G g (G.dst e.val) = b at h₂
      rwa [h₁, h₂] at hEnds
    · change contractVertex G g (G.src e.val) = b at h₁
      change contractVertex G g (G.dst e.val) = a at h₂
      rw [h₁, h₂] at hEnds
      exact conn_symm G hEnds
  | refl _ => exact conn_refl G _ _
  | symm _ _ _ ih => exact conn_symm G ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact conn_trans G ih₁ ih₂

/-- Quotient connectivity pulls back to connectivity after restoring the
contracted label. This holds for every set of surviving labels. -/
theorem conn_contract_iff (F : Finset (ContractLabel G g)) (x y : V) :
    Conn (contract G g) F (contractVertex G g x) (contractVertex G g y) ↔
      Conn G (contractRestore G g F) x y := by
  classical
  constructor
  · intro h
    exact conn_trans G (conn_symm G (conn_contractVertex_val G g F x))
      (conn_trans G (conn_restore_of_survivors G g F h) (conn_contractVertex_val G g F y))
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨e, he, hab⟩ := h
      rcases Finset.mem_insert.mp he with he | he
      · subst e
        have hv : contractVertex G g a = contractVertex G g b := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact contractVertex_endpoints G g
          · exact (contractVertex_endpoints G g).symm
        rw [hv]
        exact conn_refl (contract G g) F _
      · obtain ⟨f, hf, he⟩ := Finset.mem_map.mp he
        have he' : f.val = e := he
        subst e
        refine Relation.EqvGen.rel _ _ ⟨f, hf, ?_⟩
        rcases hab with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact Or.inl ⟨congrArg (contractVertex G g) hs, congrArg (contractVertex G g) hd⟩
        · exact Or.inr ⟨congrArg (contractVertex G g) hs, congrArg (contractVertex G g) hd⟩
    | refl _ => exact conn_refl (contract G g) _ _
    | symm _ _ _ ih => exact conn_symm (contract G g) ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact conn_trans (contract G g) ih₁ ih₂

private theorem eq_of_conn_empty {x y : V} (h : Conn G ∅ x y) : x = y := by
  induction h with
  | rel _ _ hh => simp at hh
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A set of surviving labels is a quotient forest exactly when restoring
the contracted label gives an original forest. -/
theorem isForest_contract_iff (F : Finset (ContractLabel G g)) :
    IsForest (contract G g) F ↔ IsForest G (contractRestore G g F) := by
  classical
  let _ : DecidableEq (ContractLabel G g) := Classical.decEq _
  induction F using Finset.induction_on with
  | empty =>
    have h₀ : IsForest G (∅ : Finset E) := by simp [IsForest]
    have h₁ : ¬ Conn G ∅ (G.src g) (G.dst g) := by
      exact fun h => G.loopless g (eq_of_conn_empty G h)
    have h₂ : IsForest G (insert g ∅) :=
      (isForest_insert_iff G (Finset.notMem_empty g)).mpr ⟨h₀, h₁⟩
    exact ⟨fun _ => by simpa [contractRestore, contractLift] using h₂,
      fun _ => by simp [IsForest]⟩
  | @insert e F he ih =>
    have he' : e.val ∉ contractRestore G g F := by
      intro h
      rcases Finset.mem_insert.mp h with hh | hh
      · exact e.property (by simpa only [hh] using contractVertex_endpoints G g)
      · exact he ((Finset.mem_map' (Function.Embedding.subtype _) (a := e)).mp hh)
    have hrestore : contractRestore G g (insert e F) = insert e.val (contractRestore G g F) := by
      simp only [contractRestore, contractLift, Finset.map_insert, Function.Embedding.subtype_apply]
      exact Finset.insert_comm _ _ _
    have hEnds := conn_contract_iff G g F (G.src e.val) (G.dst e.val)
    rw [hrestore]
    exact (isForest_insert_iff (contract G g) he).trans
      ((and_congr ih (not_congr hEnds)).trans (isForest_insert_iff G he').symm)


private theorem eq_or_parallel_of_contractVertex_eq {x y : V}
    (h : contractVertex G g x = contractVertex G g y) :
    x = y ∨ (x = G.src g ∧ y = G.dst g) ∨ (x = G.dst g ∧ y = G.src g) := by
  have hv := congrArg Subtype.val h
  by_cases hx : x = G.dst g <;> by_cases hy : y = G.dst g
  · exact Or.inl (hx.trans hy.symm)
  · have hh : G.src g = y := by simpa [contractVertex, hx, hy] using hv
    exact Or.inr (Or.inr ⟨hx, hh.symm⟩)
  · have hh : x = G.src g := by simpa [contractVertex, hx, hy] using hv
    exact Or.inr (Or.inl ⟨hh, hy⟩)
  · exact Or.inl (by simpa [contractVertex, hx, hy] using hv)

/-- In a forest containing the contracted label, every other chosen label survives. -/
theorem survives_of_mem_isForest {F : Finset E} (hF : IsForest G F) (hg : g ∈ F)
    {e : E} (he : e ∈ F) (heg : e ≠ g) :
    contractVertex G g (G.src e) ≠ contractVertex G g (G.dst e) := by
  classical
  intro h
  rcases eq_or_parallel_of_contractVertex_eq G g h with hl | ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact G.loopless e hl
  · exact hF g hg (Relation.EqvGen.rel _ _ ⟨e, Finset.mem_erase.mpr ⟨heg, he⟩,
      Or.inl ⟨hs, hd⟩⟩)
  · exact hF g hg (Relation.EqvGen.rel _ _ ⟨e, Finset.mem_erase.mpr ⟨heg, he⟩,
      Or.inr ⟨hs, hd⟩⟩)

/-- Restrict a set of original labels to the labels surviving contraction. -/
def contractRestrict (F : Finset E) : Finset (ContractLabel G g) :=
  F.subtype fun e => contractVertex G g (G.src e) ≠ contractVertex G g (G.dst e)

@[simp] theorem contractRestrict_restore (F : Finset (ContractLabel G g)) :
    contractRestrict G g (contractRestore G g F) = F := by
  classical
  ext e
  rw [contractRestrict, Finset.mem_subtype, contractRestore, Finset.mem_insert]
  constructor
  · rintro (he | he)
    · exact (e.property (by simpa only [he] using contractVertex_endpoints G g)).elim
    · exact (Finset.mem_map' (Function.Embedding.subtype _) (a := e)).mp he
  · intro he
    exact Or.inr (Finset.mem_map_of_mem (Function.Embedding.subtype _) he)

@[simp] theorem contractRestore_restrict {F : Finset E} (hF : IsForest G F) (hg : g ∈ F) :
    contractRestore G g (contractRestrict G g F) = F := by
  classical
  ext e
  rw [contractRestore, Finset.mem_insert]
  constructor
  · rintro (rfl | he)
    · exact hg
    · obtain ⟨f, hf, he⟩ := Finset.mem_map.mp he
      have hfv : f.val = e := he
      rw [← hfv]
      exact Finset.mem_subtype.mp hf
  · intro he
    by_cases heg : e = g
    · exact Or.inl heg
    · let f : ContractLabel G g := ⟨e, survives_of_mem_isForest G g hF hg he heg⟩
      have hf : f ∈ contractRestrict G g F := (Finset.mem_subtype (a := f)).mpr he
      exact Or.inr (Finset.mem_map_of_mem (Function.Embedding.subtype _) hf)

/-- Labelled contraction is a bijection on forests containing the contracted label. -/
def forestContractEquiv : {F : Finset (ContractLabel G g) // IsForest (contract G g) F} ≃
    {F : Finset E // IsForest G F ∧ g ∈ F} where
  toFun F := ⟨contractRestore G g F.val, (isForest_contract_iff G g F.val).mp F.property,
    Finset.mem_insert_self _ _⟩
  invFun F := ⟨contractRestrict G g F.val, (isForest_contract_iff G g _).mpr (by
    rw [contractRestore_restrict G g F.property.1 F.property.2]
    exact F.property.1)⟩
  left_inv F := Subtype.ext (contractRestrict_restore G g F.val)
  right_inv F := Subtype.ext (contractRestore_restrict G g F.property.1 F.property.2)

/-- The quotient preserves the product of the surviving label weights.
Restoring the contracted label multiplies that product by its weight. -/
theorem prod_contractRestore {M : Type*} [CommMonoid M] (w : E → M)
    (F : Finset (ContractLabel G g)) :
    (∏ e ∈ contractRestore G g F, w e) = w g * ∏ e ∈ F, w e.val := by
  classical
  rw [contractRestore, Finset.prod_insert (notMem_contractLift G g F), contractLift]
  simp only [Finset.prod_map, Function.Embedding.subtype_apply]


/-- The mass of any event restricted to forests containing the contracted
label is its pulled-back quotient mass multiplied by the label weight. -/
theorem mass_contains_contract [Fintype E] [Fintype (ContractLabel G g)]
    (w : E → ℝ) (P : Finset E → Prop) :
    mass G w (fun F => g ∈ F ∧ P F) =
      w g * mass (contract G g) (fun e => w e.val) (fun F => P (contractRestore G g F)) := by
  classical
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun F _ => contractRestrict G g F)
    (fun F _ => contractRestore G g F) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF ⊢
    rcases hF with ⟨hforest, hg, hp⟩
    have heq := contractRestore_restrict G g hforest hg
    refine ⟨(isForest_contract_iff G g _).2 (by simpa only [heq] using hforest), ?_⟩
    simpa only [heq] using hp
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF ⊢
    exact ⟨(isForest_contract_iff G g _).1 hF.1, Finset.mem_insert_self _ _, hF.2⟩
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF
    exact contractRestore_restrict G g hF.1 hF.2.1
  · intro F _
    exact contractRestrict_restore G g F
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF
    rw [← prod_contractRestore G g w, contractRestore_restrict G g hF.1 hF.2.1]


/-- The quotient does not identify any two terminals if one endpoint is
outside the terminal set. -/
theorem contractVertex_injOn {T : Finset V} (h : G.src g ∉ T ∨ G.dst g ∉ T) :
    Set.InjOn (contractVertex G g) (↑T : Set V) := by
  intro x hx y hy he
  rcases eq_or_parallel_of_contractVertex_eq G g he with hxy | ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact hxy
  · exact (h.elim (fun h => h (hs ▸ hx)) (fun h => h (hd ▸ hy))).elim
  · exact (h.elim (fun h => h (hd ▸ hy)) (fun h => h (hs ▸ hx))).elim

private theorem mem_image_contractVertex_iff {T S : Finset V} (hS : S ⊆ T)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V)) {x : V} (hx : x ∈ T) :
    contractVertex G g x ∈ S.image (contractVertex G g) ↔ x ∈ S := by
  classical
  refine ⟨?_, fun hm => Finset.mem_image_of_mem _ hm⟩
  intro hm
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
  exact (hinj (hS hy) hx he) ▸ hy

private theorem mass_restore_trace_eq_W [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T A B : Finset V) (hA : A ⊆ T) (hB : B ⊆ T)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V)) :
    mass (contract G g) (fun e => w e.val) (fun F => ∀ x ∈ T, ∀ y ∈ T,
      Conn G (contractRestore G g F) x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) =
      W (contract G g) (fun e => w e.val)
        (T.image (contractVertex G g)) (A.image (contractVertex G g)) (B.image (contractVertex G g)) := by
  classical
  unfold W
  apply mass_congr
  intro F _
  have trace (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) :
      (Conn G (contractRestore G g F) x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) ↔
        (Conn (contract G g) F (contractVertex G g x) (contractVertex G g y) ↔
          contractVertex G g x = contractVertex G g y ∨
            (contractVertex G g x ∈ A.image (contractVertex G g) ∧
              contractVertex G g y ∈ A.image (contractVertex G g)) ∨
            (contractVertex G g x ∈ B.image (contractVertex G g) ∧
              contractVertex G g y ∈ B.image (contractVertex G g))) := by
    rw [conn_contract_iff, mem_image_contractVertex_iff G g hA hinj hx,
      mem_image_contractVertex_iff G g hA hinj hy, mem_image_contractVertex_iff G g hB hinj hx,
      mem_image_contractVertex_iff G g hB hinj hy]
    have heq : contractVertex G g x = contractVertex G g y ↔ x = y :=
      ⟨hinj hx hy, congrArg (contractVertex G g)⟩
    rw [heq]
  constructor
  · intro h a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (trace x hx y hy).1 (h x hx y hy)
  · intro h x hx y hy
    exact (trace x hx y hy).2 (h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy))


/-- Terminal partition masses contract without changing the trace when the
quotient map is injective on the terminals. -/
theorem mass_contains_contract_trace [Fintype E] [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T A B : Finset V) (hA : A ⊆ T) (hB : B ⊆ T)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V)) :
    mass G w (fun F => g ∈ F ∧ ∀ x ∈ T, ∀ y ∈ T,
      Conn G F x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) =
      w g * W (contract G g) (fun e => w e.val)
        (T.image (contractVertex G g)) (A.image (contractVertex G g)) (B.image (contractVertex G g)) := by
  rw [mass_contains_contract, mass_restore_trace_eq_W G g w T A B hA hB hinj]

private theorem mass_split_mem [Fintype E] (w : E → ℝ) (P : Finset E → Prop) :
    mass G w P = mass G w (fun F => g ∉ F ∧ P F) + mass G w (fun F => g ∈ F ∧ P F) := by
  rw [← mass_or_disjoint G w _ _ (fun F _ h h' => h.1 h'.1)]
  apply mass_congr
  intro F _
  by_cases hg : g ∈ F <;> simp [hg]

private theorem mass_without_update [Fintype E] (w : E → ℝ) (P : Finset E → Prop) (t : ℝ) :
    mass G (Function.update w g t) (fun F => g ∉ F ∧ P F) =
      mass G w (fun F => g ∉ F ∧ P F) := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro F hF
  apply Finset.prod_congr rfl
  intro e he
  apply Function.update_of_ne
  intro heg
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF
  exact hF.2.1 (heg ▸ he)

/-- Varying one label weight changes any forest event mass affinely, with
constant term the mass at weight zero and coefficient the quotient mass. -/
theorem mass_update_contract [Fintype E] [Fintype (ContractLabel G g)]
    (w : E → ℝ) (P : Finset E → Prop) (t : ℝ) :
    mass G (Function.update w g t) P = mass G (Function.update w g 0) P +
      t * mass (contract G g) (fun e => w e.val) (fun F => P (contractRestore G g F)) := by
  classical
  have hweights (s : ℝ) : (fun e : ContractLabel G g => Function.update w g s e.val) =
      (fun e => w e.val) :=
    funext fun e => Function.update_of_ne (contractLabel_ne G g e) s w
  rw [mass_split_mem G g (Function.update w g t) P,
    mass_split_mem G g (Function.update w g 0) P]
  simp only [mass_without_update, mass_contains_contract, Function.update_self, hweights,
    zero_mul, add_zero]

/-- Affine dependence of terminal partition masses on a contracted label's weight. -/
theorem W_update_contract [Fintype E] [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T A B : Finset V) (hA : A ⊆ T) (hB : B ⊆ T)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V)) (t : ℝ) :
    W G (Function.update w g t) T A B = W G (Function.update w g 0) T A B +
      t * W (contract G g) (fun e => w e.val)
        (T.image (contractVertex G g)) (A.image (contractVertex G g)) (B.image (contractVertex G g)) := by
  unfold W at ⊢
  rw [mass_update_contract, mass_restore_trace_eq_W G g w T A B hA hB hinj]
  rfl

/-- The derivative of an exact terminal partition mass in a single label
weight equals the corresponding quotient mass. -/
theorem hasDerivAt_W_update_contract [Fintype E] [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T A B : Finset V) (hA : A ⊆ T) (hB : B ⊆ T)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V)) (t : ℝ) :
    HasDerivAt (fun s => W G (Function.update w g s) T A B)
      (W (contract G g) (fun e => w e.val)
        (T.image (contractVertex G g)) (A.image (contractVertex G g)) (B.image (contractVertex G g))) t := by
  let coefficient := W (contract G g) (fun e => w e.val)
    (T.image (contractVertex G g)) (A.image (contractVertex G g)) (B.image (contractVertex G g))
  have heq : (fun s => W G (Function.update w g s) T A B) =
      fun s => W G (Function.update w g 0) T A B + s * coefficient :=
    funext (W_update_contract G g w T A B hA hB hinj)
  rw [heq]
  simpa only [one_mul] using
    ((hasDerivAt_id' (x := t)).mul_const coefficient).const_add (W G (Function.update w g 0) T A B)

/-- Contracting an edge with an endpoint outside the terminal set reduces
the number of interior vertices by exactly one. -/
theorem card_contract_interior_add_one [Fintype V] [Fintype (ContractVertex G g)]
    (T : Finset V) (h : G.src g ∉ T ∨ G.dst g ∉ T) :
    ((Finset.univ : Finset (ContractVertex G g)) \ T.image (contractVertex G g)).card + 1 =
      ((Finset.univ : Finset V) \ T).card := by
  classical
  have hcard : Fintype.card (ContractVertex G g) = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype ((Finset.univ : Finset V).erase (G.dst g)) (fun _ => by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have himage := Finset.card_image_of_injOn (contractVertex_injOn G g h)
  have hT : T.card ≤ Fintype.card (ContractVertex G g) :=
    himage ▸ Finset.card_le_univ _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_univ,
    himage, hcard]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.dst g⟩
  omega


/-- The surviving labels themselves form a forest separating the two
endpoints of the contracted label. -/
theorem isForest_contract_iff_separated (F : Finset (ContractLabel G g)) :
    IsForest (contract G g) F ↔ IsForest G (contractLift G g F) ∧
      ¬ Conn G (contractLift G g F) (G.src g) (G.dst g) :=
  (isForest_contract_iff G g F).trans (isForest_insert_iff G (notMem_contractLift G g F))

@[simp] theorem contractRestrict_lift (F : Finset (ContractLabel G g)) :
    contractRestrict G g (contractLift G g F) = F := by
  ext e
  rw [contractRestrict, Finset.mem_subtype, contractLift]
  exact Finset.mem_map' (Function.Embedding.subtype _) (a := e)

/-- Every label in a set separating the contracted endpoints survives. -/
theorem contractLift_restrict_of_separated {F : Finset E}
    (h : ¬ Conn G F (G.src g) (G.dst g)) : contractLift G g (contractRestrict G g F) = F := by
  unfold contractLift contractRestrict
  apply Finset.subtype_map_of_mem
  intro e he hloop
  rcases eq_or_parallel_of_contractVertex_eq G g hloop with hedge | ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact G.loopless e hedge
  · exact h (Relation.EqvGen.rel _ _ ⟨e, he, Or.inl ⟨hs, hd⟩⟩)
  · exact h (Relation.EqvGen.rel _ _ ⟨e, he, Or.inr ⟨hs, hd⟩⟩)

/-- Quotient event mass equals the mass over forests that separate the two
endpoints, with the event pulled back by the surviving label inclusion. -/
theorem mass_contract_eq_mass_separated [Fintype E] [Fintype (ContractLabel G g)]
    (w : E → ℝ) (P : Finset E → Prop) :
    mass (contract G g) (fun e => w e.val) (fun F => P (contractLift G g F)) =
      mass G w (fun F => ¬ Conn G F (G.src g) (G.dst g) ∧ P F) := by
  classical
  unfold mass
  refine Finset.sum_bij' (fun F _ => contractLift G g F) (fun F _ => contractRestrict G g F)
    ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF ⊢
    have h := (isForest_contract_iff_separated G g F).1 hF.1
    exact ⟨h.1, h.2, hF.2⟩
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF ⊢
    refine ⟨(isForest_contract_iff_separated G g _).2 ?_, ?_⟩
    · rw [contractLift_restrict_of_separated G g hF.2.1]
      exact ⟨hF.1, hF.2.1⟩
    · rw [contractLift_restrict_of_separated G g hF.2.1]
      exact hF.2.2
  · intro F _
    exact contractRestrict_lift G g F
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF
    exact contractLift_restrict_of_separated G g hF.2.1
  · intro F _
    simp only [contractLift, Finset.prod_map, Function.Embedding.subtype_apply]


/-- Transport a relation on the terminals to their images under contraction. -/
def contractTerminalRelation (T : Finset V) (R : V → V → Prop)
    (a b : ContractVertex G g) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, contractVertex G g x = a ∧ contractVertex G g y = b ∧ R x y

theorem contractTerminalRelation_iff {T : Finset V} (R : V → V → Prop)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V))
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    contractTerminalRelation G g T R (contractVertex G g x) (contractVertex G g y) ↔ R x y := by
  constructor
  · rintro ⟨a, ha, b, hb, hax, hby, hab⟩
    have hx' := hinj ha hx hax
    have hy' := hinj hb hy hby
    simpa only [hx', hy'] using hab
  · intro h
    exact ⟨x, hx, y, hy, rfl, rfl, h⟩

private theorem mass_restore_relation_eq [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T : Finset V) (R : V → V → Prop)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V)) :
    mass (contract G g) (fun e => w e.val) (fun F => ∀ x ∈ T, ∀ y ∈ T,
      Conn G (contractRestore G g F) x y ↔ R x y) =
      mass (contract G g) (fun e => w e.val) (fun F =>
        ∀ a ∈ T.image (contractVertex G g), ∀ b ∈ T.image (contractVertex G g),
          Conn (contract G g) F a b ↔ contractTerminalRelation G g T R a b) := by
  apply mass_congr
  intro F _
  constructor
  · intro h a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (conn_contract_iff G g F x y).trans
      ((h x hx y hy).trans (contractTerminalRelation_iff G g R hinj hx hy).symm)
  · intro h x hx y hy
    exact (conn_contract_iff G g F x y).symm.trans
      ((h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).trans
        (contractTerminalRelation_iff G g R hinj hx hy))

/-- The derivative formula for the mass of any prescribed terminal partition.
The transported relation agrees with the original relation on terminal pairs. -/
theorem hasDerivAt_mass_update_contract_trace [Fintype E] [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T : Finset V) (R : V → V → Prop)
    (hinj : Set.InjOn (contractVertex G g) (↑T : Set V)) (t : ℝ) :
    HasDerivAt
      (fun s => mass G (Function.update w g s) (fun F => ∀ x ∈ T, ∀ y ∈ T, Conn G F x y ↔ R x y))
      (mass (contract G g) (fun e => w e.val) (fun F =>
        ∀ a ∈ T.image (contractVertex G g), ∀ b ∈ T.image (contractVertex G g),
          Conn (contract G g) F a b ↔ contractTerminalRelation G g T R a b)) t := by
  let P := fun F => ∀ x ∈ T, ∀ y ∈ T, Conn G F x y ↔ R x y
  let coefficient := mass (contract G g) (fun e => w e.val) (fun F =>
    ∀ a ∈ T.image (contractVertex G g), ∀ b ∈ T.image (contractVertex G g),
      Conn (contract G g) F a b ↔ contractTerminalRelation G g T R a b)
  change HasDerivAt (fun s => mass G (Function.update w g s) P) coefficient t
  have heq : (fun s => mass G (Function.update w g s) P) =
      fun s => mass G (Function.update w g 0) P + s * coefficient := by
    funext s
    rw [mass_update_contract]
    dsimp only [P, coefficient]
    rw [mass_restore_relation_eq G g w T R hinj]
  rw [heq]
  simpa only [one_mul] using
    ((hasDerivAt_id' (x := t)).mul_const coefficient).const_add (mass G (Function.update w g 0) P)


/-- Label availability is preserved when a quotient label set is viewed as
original labels. -/
theorem contractLift_subset_iff (F : Finset (ContractLabel G g)) (L : Finset E) :
    contractLift G g F ⊆ L ↔ F ⊆ contractRestrict G g L := by
  constructor
  · intro hm e he
    exact (Finset.mem_subtype (a := e)).mpr
      (hm (Finset.mem_map_of_mem (Function.Embedding.subtype _) he))
  · intro hm e he
    obtain ⟨f, hf, he⟩ := Finset.mem_map.mp he
    have he' : f.val = e := he
    rw [← he']
    exact Finset.mem_subtype.mp (hm hf)

private theorem massOn_eq_sum_filter {X Y : Type*} (H : Network X Y) (w : Y → ℝ)
    (L : Finset Y) (P : Finset Y → Prop) :
    massOn H w L P = ∑ F ∈ L.powerset.filter (fun F => IsForest H F ∧ P F), ∏ e ∈ F, w e := by
  rw [massOn, Finset.sum_filter]

/-- Quotient event mass for a specified set of available labels. The
restriction on labels makes this applicable after deleting other edges. -/
theorem massOn_contract_eq_massOn_separated (w : E → ℝ) (L : Finset E)
    (P : Finset E → Prop) :
    massOn (contract G g) (fun e => w e.val) (contractRestrict G g L)
        (fun F => P (contractLift G g F)) =
      massOn G w L (fun F => ¬ Conn G F (G.src g) (G.dst g) ∧ P F) := by
  classical
  simp only [massOn_eq_sum_filter]
  refine Finset.sum_bij' (fun F _ => contractLift G g F) (fun F _ => contractRestrict G g F)
    ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    have h := (isForest_contract_iff_separated G g F).1 hF.2.1
    exact ⟨(contractLift_subset_iff G g F L).mpr hF.1, h.1, h.2, hF.2.2⟩
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    have hrestore := contractLift_restrict_of_separated G g hF.2.2.1
    rw [← contractLift_subset_iff, isForest_contract_iff_separated, hrestore]
    exact ⟨hF.1, ⟨hF.2.1, hF.2.2.1⟩, hF.2.2.2⟩
  · intro F _
    exact contractRestrict_lift G g F
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset] at hF
    exact contractLift_restrict_of_separated G g hF.2.2.1
  · intro F _
    simp only [contractLift, Finset.prod_map, Function.Embedding.subtype_apply]

end ForestCorrelations

end
