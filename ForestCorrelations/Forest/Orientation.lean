module

public import ForestCorrelations.Forest.MassInsertion

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}
variable (G : Network V E)

/-- Orient all labels incident to the root outwards. Other orientations are
preserved, and each edge keeps its label. -/
def orientAt (root : V) : Network V E where
  src e := if G.dst e = root then G.dst e else G.src e
  dst e := if G.dst e = root then G.src e else G.dst e
  loopless e := by
    by_cases h : G.dst e = root
    · simpa [h] using Ne.symm (G.loopless e)
    · simpa [h] using G.loopless e

theorem orientAt_dst_ne (root : V) (e : E) : (orientAt G root).dst e ≠ root := by
  by_cases h : G.dst e = root
  · simpa [orientAt, h] using (G.loopless e)
  · simp [orientAt, h]

theorem orientAt_src_of_incident {root : V} {e : E}
    (h : G.src e = root ∨ G.dst e = root) : (orientAt G root).src e = root := by
  rcases h with h | h
  · by_cases h' : G.dst e = root <;> simp [orientAt, h, h']
  · simp [orientAt, h]

@[simp] theorem link_orientAt (root : V) (e : E) (x y : V) :
    Link (orientAt G root) e x y ↔ Link G e x y := by
  by_cases h : G.dst e = root
  · simp only [Link, orientAt, ite_eq_left h]
    tauto
  · simp [Link, orientAt, h]

@[simp] theorem conn_orientAt (root : V) (F : Finset E) (x y : V) :
    Conn (orientAt G root) F x y ↔ Conn G F x y := by
  unfold Conn
  simp only [link_orientAt]

@[simp] theorem isForest_orientAt (root : V) (F : Finset E) :
    IsForest (orientAt G root) F ↔ IsForest G F := by
  classical
  unfold IsForest
  simp only [conn_orientAt]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  by_cases h : G.dst e = root
  · simp only [orientAt, ite_eq_left h]
    constructor <;> intro hn hc <;> exact hn (conn_symm G hc)
  · simp [orientAt, h]

@[simp] theorem massOn_orientAt (root : V) (w : E → ℝ) (L : Finset E) (A : Finset E → Prop) :
    massOn (orientAt G root) w L A = massOn G w L A := by
  simp only [massOn, isForest_orientAt]

@[simp] theorem mass_orientAt [Fintype E] (root : V) (w : E → ℝ) (A : Finset E → Prop) :
    mass (orientAt G root) w A = mass G w A := by
  rw [← massOn_univ, massOn_orientAt, massOn_univ]

@[simp] theorem prob_orientAt [Fintype E] (root : V) (w : E → ℝ) (A : Finset E → Prop) :
    prob (orientAt G root) w A = prob G w A := by
  simp only [prob, mass_orientAt]

end ForestCorrelations
