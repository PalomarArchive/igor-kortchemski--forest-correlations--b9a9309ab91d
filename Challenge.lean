module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation

/-!
# Labelled spanning forests

Parallel edges are distinct labels. The finite forest law retains isolated
vertices, and its partition masses keep the full set of designated terminals.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v

/-- An arbitrary choice of order for the two ends of each undirected edge. -/
structure Network (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

section Model

variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

def Link (e : E) (x y : V) : Prop :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

def Conn (F : Finset E) : V → V → Prop :=
  Relation.EqvGen (fun x y => ∃ e ∈ F, Link G e x y)

/-- Every chosen label is a bridge. Isolated vertices are retained. -/
def IsForest (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ Conn G (F.erase e) (G.src e) (G.dst e)

/-- Positive connectivity in the graph induced outside S. -/
def Reach (S : Finset V) (x y : V) : Prop :=
  x ∉ S ∧ y ∉ S ∧
    Relation.EqvGen (fun i j => i ∉ S ∧ j ∉ S ∧ ∃ e, 0 < w e ∧ Link G e i j) x y

/-- One positive component outside S contains all of B and touches every
vertex of A by a positive edge. The witness x also covers singleton components. -/
def Witness (S B A : Finset V) : Prop :=
  ∃ x ∉ S, (∀ b ∈ B, Reach G w S x b) ∧
    ∀ a ∈ A, ∃ y, Reach G w S x y ∧ ∃ e, 0 < w e ∧ Link G e y a

variable [Fintype E]

def mass (P : Finset E → Prop) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ P F),
    ∏ e ∈ F, w e

def prob (P : Finset E → Prop) : ℝ := mass G w P / mass G w (fun _ => True)

def given (P C : Finset E → Prop) : ℝ :=
  mass G w (fun F => P F ∧ C F) / mass G w C

def τ (a b : V) : ℝ := prob G w (fun F => Conn G F a b)

/-- Exact partition on T, with blocks A and B and all remaining terminals
singletons. Pass the empty set for an unused block. -/
def W (T A B : Finset V) : ℝ :=
  mass G w (fun F => ∀ i ∈ T, ∀ j ∈ T,
    Conn G F i j ↔ i = j ∨ (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B))

def N (T : Finset V) (a b c : V) : ℝ :=
  let X := W G w T {a,b} ∅
  let Y := W G w T {a,c} ∅
  let Z := W G w T {b,c} ∅
  W G w T ∅ ∅ * W G w T {a,b,c} ∅ - (X * Y + X * Z + Y * Z)

def P (T : Finset V) (a b c d : V) : ℝ :=
  W G w T {a,b} ∅ * W G w T {c,d} ∅ - W G w T ∅ ∅ * W G w T {a,b} {c,d}

end Model

/-- Theorem 1.1. The inequality and the two-point bound allow repetitions. -/
def Association : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ a b c : V,
    let joint := prob G w (fun F => Conn G F a b ∧ Conn G F a c)
    τ G w a b * τ G w a c ≤ joint ∧
    ([a,b,c].Nodup → (τ G w a b * τ G w a c < joint ↔ Witness G w {a} {b,c} {a})) ∧
    τ G w b a * τ G w a c ≤ τ G w b c

def PositiveRoot (x : ℝ) : Prop := 0 < x ∧ 53 * x + 13 * x^2 + 7 * x^3 = 1

/-- Theorem 1.2 and the rational bracket in its proof.
The single root is chosen before the graph and the weights. -/
def EdgeBound : Prop :=
  ∃ ε : ℝ, PositiveRoot ε ∧ (∀ t, PositiveRoot t → t = ε) ∧
    10187805362 / 10000000000 < 1 + ε ∧ 1 + ε < 10187805363 / 10000000000 ∧
    1 + ε < 1018781 / 1000000 ∧ (1018781 : ℝ) / 1000000 < 54 / 53 ∧
    ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ e f : E, e ≠ f →
      prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
        (1 + ε) * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- Theorem 1.3. -/
def Excess : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ a b c : V, [a,b,c].Nodup →
    let T : Finset V := {a,b,c}
    0 ≤ N G w T a b c ∧ (0 < N G w T a b c ↔ Witness G w T ∅ T)

/-- Theorem 1.5. Both conditioning masses are explicitly positive. -/
def Conditional : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ a b c d : V, [a,b,c,d].Nodup →
    let A := fun F => ¬ Conn G F d a ∧ ¬ Conn G F d b ∧ ¬ Conn G F d c
    let B := fun F => ¬ Conn G F a c ∧ ¬ Conn G F a d ∧ ¬ Conn G F b c ∧ ¬ Conn G F b d
    let ab := fun F => Conn G F a b
    let ac := fun F => Conn G F a c
    let cd := fun F => Conn G F c d
    let lhsA := given G w (fun F => ab F ∧ ac F) A
    let rhsA := given G w ab A * given G w ac A
    let lhsB := given G w (fun F => ab F ∧ cd F) B
    let rhsB := given G w ab B * given G w cd B
    0 < mass G w A ∧ 0 < mass G w B ∧
    rhsA ≤ lhsA ∧ (rhsA < lhsA ↔ Witness G w {a,d} {b,c} {a}) ∧
    lhsB ≤ rhsB ∧ (lhsB < rhsB ↔ Witness G w {a,b,c,d} ∅ {a,b,c,d})

/-- Theorem 3.1. The two clauses have separate distinctness hypotheses. -/
def TerminalBounds : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ T : Finset V,
    (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, [a,b,c].Nodup →
      0 ≤ N G w T a b c ∧ (0 < N G w T a b c ↔ Witness G w T ∅ {a,b,c})) ∧
    (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, [a,b,c,d].Nodup →
      0 ≤ P G w T a b c d ∧ (0 < P G w T a b c d ↔ Witness G w T ∅ {a,b,c,d}))


/-! The selected main results use the finite labelled forest model above. -/

/-- Theorem 1.1: association of connections sharing a vertex. -/
theorem association : Association.{u, v} := by sorry

/-- Theorem 1.2: two-edge inclusion with a graph-independent cubic constant. -/
theorem edgeBound : EdgeBound.{u, v} := by sorry

/-- Theorem 1.3: three-terminal excess and its strictness criterion. -/
theorem excess : Excess.{u, v} := by sorry

/-- Theorem 1.5: opposite signs for the two conditioned correlations. -/
theorem conditional : Conditional.{u, v} := by sorry

/-- Theorem 3.1: triple and two-pair bounds on arbitrary terminal sets. -/
theorem terminalBounds : TerminalBounds.{u, v} := by sorry

end ForestCorrelations

end
