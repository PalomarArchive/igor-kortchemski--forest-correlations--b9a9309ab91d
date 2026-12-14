module

public import ForestCorrelations.Forest.MassInsertion

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E)

/-- Reverse the selected labels while preserving all of their incidences. -/
def orientLabels (flip : E → Prop) : Network V E where
  src e := if flip e then G.dst e else G.src e
  dst e := if flip e then G.src e else G.dst e
  loopless e := by
    by_cases h : flip e
    · simpa [h] using Ne.symm (G.loopless e)
    · simpa [h] using G.loopless e

/-- Orient all labels incident to the root outwards. -/
def orientAt (root : V) : Network V E := orientLabels G (fun e => G.dst e = root)

theorem orientAt_dst_ne (root : V) (e : E) : (orientAt G root).dst e ≠ root := by
  by_cases h : G.dst e = root
  · simpa [orientAt, orientLabels, h] using (G.loopless e)
  · simp [orientAt, orientLabels, h]

theorem orientAt_src_of_incident {root : V} {e : E}
    (h : G.src e = root ∨ G.dst e = root) : (orientAt G root).src e = root := by
  rcases h with h | h
  · by_cases h' : G.dst e = root <;> simp [orientAt, orientLabels, h, h']
  · simp [orientAt, orientLabels, h]

@[simp] theorem link_orientLabels (flip : E → Prop) (e : E) (x y : V) :
    Link (orientLabels G flip) e x y ↔ Link G e x y := by
  by_cases h : flip e
  · simp only [Link, orientLabels, ite_eq_left h]
    tauto
  · simp [Link, orientLabels, h]

@[simp] theorem conn_orientLabels (flip : E → Prop) (F : Finset E) (x y : V) :
    Conn (orientLabels G flip) F x y ↔ Conn G F x y := by
  unfold Conn
  simp only [link_orientLabels]

@[simp] theorem isForest_orientLabels (flip : E → Prop) (F : Finset E) :
    IsForest (orientLabels G flip) F ↔ IsForest G F := by
  classical
  unfold IsForest
  simp only [conn_orientLabels]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  by_cases h : flip e
  · simp only [orientLabels, ite_eq_left h]
    constructor <;> intro hn hc <;> exact hn (conn_symm G hc)
  · simp [orientLabels, h]

@[simp] theorem massOn_orientLabels (flip : E → Prop) (w : E → ℝ)
    (L : Finset E) (A : Finset E → Prop) :
    massOn (orientLabels G flip) w L A = massOn G w L A := by
  simp only [massOn, isForest_orientLabels]

@[simp] theorem mass_orientLabels [Fintype E] (flip : E → Prop) (w : E → ℝ)
    (A : Finset E → Prop) : mass (orientLabels G flip) w A = mass G w A := by
  rw [← massOn_univ, massOn_orientLabels, massOn_univ]

@[simp] theorem link_orientAt (root : V) (e : E) (x y : V) :
    Link (orientAt G root) e x y ↔ Link G e x y := link_orientLabels G _ _ _ _

@[simp] theorem conn_orientAt (root : V) (F : Finset E) (x y : V) :
    Conn (orientAt G root) F x y ↔ Conn G F x y := conn_orientLabels G _ _ _ _

@[simp] theorem isForest_orientAt (root : V) (F : Finset E) :
    IsForest (orientAt G root) F ↔ IsForest G F := isForest_orientLabels G _ _

@[simp] theorem massOn_orientAt (root : V) (w : E → ℝ) (L : Finset E) (A : Finset E → Prop) :
    massOn (orientAt G root) w L A = massOn G w L A := by
  simp only [massOn, isForest_orientAt]

@[simp] theorem mass_orientAt [Fintype E] (root : V) (w : E → ℝ) (A : Finset E → Prop) :
    mass (orientAt G root) w A = mass G w A := by
  rw [← massOn_univ, massOn_orientAt, massOn_univ]

@[simp] theorem prob_orientAt [Fintype E] (root : V) (w : E → ℝ) (A : Finset E → Prop) :
    prob (orientAt G root) w A = prob G w A := by
  simp only [prob, mass_orientAt]

/-- Every label crossing the terminal boundary is oriented from the terminal
set into its complement. -/
def orientOutOf (T : Finset V) : Network V E :=
  orientLabels G (fun e => G.src e ∉ T ∧ G.dst e ∈ T)

theorem orientOutOf_src_mem (T : Finset V) (e : E)
    (h : (orientOutOf G T).dst e ∈ T) : (orientOutOf G T).src e ∈ T := by
  by_cases hsrc : G.src e ∈ T <;> by_cases hdst : G.dst e ∈ T <;>
    simp [orientOutOf, orientLabels, hsrc, hdst] at h ⊢

theorem orientOutOf_internal_iff (T : Finset V) (e : E) :
    ((orientOutOf G T).src e ∈ T ∧ (orientOutOf G T).dst e ∈ T) ↔
      G.src e ∈ T ∧ G.dst e ∈ T := by
  by_cases hsrc : G.src e ∈ T <;> by_cases hdst : G.dst e ∈ T <;>
    simp [orientOutOf, orientLabels, hsrc, hdst]

@[simp] theorem W_orientLabels [Fintype E] (flip : E → Prop) (w : E → ℝ)
    (T A B : Finset V) : W (orientLabels G flip) w T A B = W G w T A B := by
  simp only [W, conn_orientLabels, mass_orientLabels]

@[simp] theorem N_orientLabels [Fintype E] (flip : E → Prop) (w : E → ℝ)
    (T : Finset V) (a b c : V) : N (orientLabels G flip) w T a b c = N G w T a b c := by
  simp only [N, W_orientLabels]

@[simp] theorem P_orientLabels [Fintype E] (flip : E → Prop) (w : E → ℝ)
    (T : Finset V) (a b c d : V) : P (orientLabels G flip) w T a b c d = P G w T a b c d := by
  simp only [P, W_orientLabels]

@[simp] theorem witness_orientLabels (flip : E → Prop) (w : E → ℝ) (S B A : Finset V) :
    Witness (orientLabels G flip) w S B A ↔ Witness G w S B A := by
  simp only [Witness, Reach, link_orientLabels]

end ForestCorrelations
