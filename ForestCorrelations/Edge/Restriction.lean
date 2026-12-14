module

public import ForestCorrelations.Matrix.PolyOperator
public import ForestCorrelations.Forest.MassInsertion
public import ForestCorrelations.Edge.Quotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The four-terminal restriction of the forest polynomial

The matrix offset and the two terminal-edge directions have support on the
four named vertices. A determinant identity reduces each forest contribution
to the matrix of connectivity indicators on those vertices.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}

/-- The diagonal two-terminal offset used in the disjoint-edge estimate. -/
def restrictionOffset [DecidableEq V] (a b : V) (x y : ℝ) : Matrix V V ℝ :=
  x • Matrix.single a a 1 + y • Matrix.single b b 1

def edgeRestrictionTerminals (a b c d : V) : Fin 4 → V := ![a,b,c,d]

private def selector [DecidableEq V] (v : Fin 4 → V) : Matrix V (Fin 4) ℝ :=
  Matrix.of fun i j => (Pi.single (v j) (1 : ℝ) : V → ℝ) i

def edgeRestrictionDirections (x y s t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x+s, -s, 0, 0; -s, y+s, 0, 0; 0, 0, t, -t; 0, 0, -t, t]

private theorem terminalDirections_full [DecidableEq V] (a b c d : V) (x y s t : ℝ) :
    let P := selector (edgeRestrictionTerminals a b c d)
    P * edgeRestrictionDirections x y s t * Pᵀ =
      restrictionOffset a b x y + s • edgeLaplacian a b + t • edgeLaplacian c d := by
  dsimp only
  rw [restrictionOffset, Matrix.single_eq_single_vecMulVec_single,
    Matrix.single_eq_single_vecMulVec_single, edgeLaplacian, edgeLaplacian]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_four, selector, edgeRestrictionDirections, edgeRestrictionTerminals,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private theorem selector_transpose_mul [Fintype V] [DecidableEq V] (v : Fin 4 → V)
    (C : Matrix V V ℝ) : (selector v : Matrix V (Fin 4) ℝ)ᵀ * C = C.submatrix v id := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (v i)]
  · simp [selector]
  · intro k hk
    simp [selector, Pi.single_apply, hk]

private theorem submatrix_mul_selector [Fintype V] [DecidableEq V] (v : Fin 4 → V)
    (C : Matrix V V ℝ) : C.submatrix v id * selector v = C.submatrix v v := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (v j)]
  · simp [selector]
  · intro k hk
    simp [selector, Pi.single_apply, hk]

/-- Every partition contribution to the four-terminal restriction depends
only on the connectivity relation of those four vertices. -/
theorem partitionDet_terminal_restriction [Fintype V] [DecidableEq V]
    (G : Network V E) (F : Finset E) (a b c d : V) (x y s t : ℝ) :
    partitionDet G F (restrictionOffset a b x y + s • edgeLaplacian a b + t • edgeLaplacian c d) =
      (1 + edgeRestrictionDirections x y s t * (connMatrix G F).submatrix
        (edgeRestrictionTerminals a b c d) (edgeRestrictionTerminals a b c d)).det := by
  rw [← terminalDirections_full a b c d x y s t, partitionDet]
  let P := selector (edgeRestrictionTerminals a b c d)
  let D := edgeRestrictionDirections x y s t
  let C := (connMatrix G F : Matrix V V ℝ)
  change (1 + (P * D * Pᵀ) * C).det = _
  rw [Matrix.mul_assoc (P * D) Pᵀ C, Matrix.mul_assoc P D (Pᵀ * C),
    Matrix.det_one_add_mul_comm, Matrix.mul_assoc D (Pᵀ * C) P]
  change (1 + D * (((selector (edgeRestrictionTerminals a b c d))ᵀ * C) *
    selector (edgeRestrictionTerminals a b c d))).det = _
  rw [selector_transpose_mul, submatrix_mul_selector]


/-- Canonical labels for the fifteen partitions of four designated vertices. -/
private def partitionLabels : Fin 15 → Fin 4 → Fin 4 :=
  ![
    ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0],
    ![0, 0, 1, 1], ![0, 0, 1, 2], ![0, 1, 0, 0],
    ![0, 1, 0, 1], ![0, 1, 0, 2], ![0, 1, 1, 0],
    ![0, 1, 1, 1], ![0, 1, 1, 2], ![0, 1, 2, 0],
    ![0, 1, 2, 1], ![0, 1, 2, 2], ![0, 1, 2, 3]]

private def legalTriangle (x y z : Bool) : Prop :=
  (x = true → y = true → z = true) ∧ (x = true → z = true → y = true) ∧
    (y = true → z = true → x = true)

private theorem partitionLabels_cover (ab ac ad bc bd cd : Bool)
    (habc : legalTriangle ab ac bc) (habd : legalTriangle ab ad bd)
    (hacd : legalTriangle ac ad cd) (hbcd : legalTriangle bc bd cd) :
    ∃ k : Fin 15,
      decide (partitionLabels k 0 = partitionLabels k 1) = ab ∧
      decide (partitionLabels k 0 = partitionLabels k 2) = ac ∧
      decide (partitionLabels k 0 = partitionLabels k 3) = ad ∧
      decide (partitionLabels k 1 = partitionLabels k 2) = bc ∧
      decide (partitionLabels k 1 = partitionLabels k 3) = bd ∧
      decide (partitionLabels k 2 = partitionLabels k 3) = cd := by
  cases ab <;> cases ac <;> cases ad <;> cases bc <;> cases bd <;> cases cd <;>
    simp [legalTriangle] at habc habd hacd hbcd <;> decide

private theorem det_fin_four_expansion (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
        M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
        M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
        M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
        M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
        M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
        M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.succ, Fin.castSucc]
  ring


def restrictionIndicator (p : Prop) : ℝ := if p then 1 else 0

/-- The determinant polynomial for a single four-terminal trace. -/
def restrictionRow (r : Fin 4 → Fin 4 → Prop) (x y s t : ℝ) : ℝ :=
  let A := restrictionIndicator (¬ r 0 1)
  let B := restrictionIndicator (¬ r 2 3)
  let X₀ := restrictionIndicator (¬ r 0 2 ∧ ¬ r 0 3 ∧ ¬ r 2 3)
  let X₁ := restrictionIndicator (¬ r 1 2 ∧ ¬ r 1 3 ∧ ¬ r 2 3)
  let U := restrictionIndicator (¬ r 2 3 ∧ ¬ (r 0 1 ∨ (r 0 2 ∧ r 1 3) ∨ (r 0 3 ∧ r 1 2)))
  let D := restrictionIndicator (¬ r 0 1 ∧ ¬ r 0 2 ∧ ¬ r 0 3 ∧ ¬ r 1 2 ∧ ¬ r 1 3 ∧ ¬ r 2 3)
  (1 + x + y) + A * x * y + s * (A * (2 + x + y)) +
    t * (2 * B + (B + X₀) * x + (B + X₁) * y + (U + D) * x * y) +
    s * t * (3 * U + D + (U + D) * (x + y))

private def partitionMatrix (k : Fin 15) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => restrictionIndicator (partitionLabels k i = partitionLabels k j)

set_option maxHeartbeats 800000 in
private theorem partitionMatrix_restriction (k : Fin 15) (x y s t : ℝ) :
    (1 + edgeRestrictionDirections x y s t * partitionMatrix k).det =
      restrictionRow (fun i j => partitionLabels k i = partitionLabels k j) x y s t := by
  rw [det_fin_four_expansion]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_four,
    edgeRestrictionDirections, partitionMatrix, Matrix.of_apply]
  fin_cases k <;>
    simp [restrictionRow, restrictionIndicator, partitionLabels] <;> ring

private theorem decide_conn_legalTriangle (G : Network V E) (F : Finset E) (a b c : V) :
    legalTriangle (decide (Conn G F a b)) (decide (Conn G F a c)) (decide (Conn G F b c)) := by
  unfold legalTriangle
  simp only [decide_eq_true_eq]
  exact ⟨fun h₁ h₂ => conn_trans G (conn_symm G h₁) h₂, conn_trans G,
    fun h₁ h₂ => conn_trans G h₁ (conn_symm G h₂)⟩

private theorem conn_agrees_partitionLabels (G : Network V E) (F : Finset E) (a b c d : V) :
    ∃ k : Fin 15, ∀ i j,
      Conn G F (edgeRestrictionTerminals a b c d i) (edgeRestrictionTerminals a b c d j) ↔
        partitionLabels k i = partitionLabels k j := by
  obtain ⟨k, hab, hac, had, hbc, hbd, hcd⟩ := partitionLabels_cover
    (decide (Conn G F a b)) (decide (Conn G F a c)) (decide (Conn G F a d))
    (decide (Conn G F b c)) (decide (Conn G F b d)) (decide (Conn G F c d))
    (decide_conn_legalTriangle G F a b c) (decide_conn_legalTriangle G F a b d)
    (decide_conn_legalTriangle G F a c d) (decide_conn_legalTriangle G F b c d)
  have fromBit {P Q : Prop} [Decidable P] [Decidable Q] (h : decide Q = decide P) : P ↔ Q := by
    rw [← decide_eq_true_eq (p := P), ← decide_eq_true_eq (p := Q), h]
  have hab' := fromBit hab
  have hac' := fromBit hac
  have had' := fromBit had
  have hbc' := fromBit hbc
  have hbd' := fromBit hbd
  have hcd' := fromBit hcd
  have symm (i j : V) : Conn G F i j ↔ Conn G F j i := ⟨conn_symm G, conn_symm G⟩
  refine ⟨k, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp [edgeRestrictionTerminals]
  all_goals first
    | exact iff_of_true (conn_refl G F _) rfl
    | assumption
    | exact (symm _ _).trans (Iff.trans (by assumption) eq_comm)

/-- The four coefficient identities hold for every individual forest trace. -/
theorem partitionDet_restriction_formula [Fintype V] [DecidableEq V]
    (G : Network V E) (F : Finset E) (a b c d : V) (x y s t : ℝ) :
    let v := edgeRestrictionTerminals a b c d
    partitionDet G F (restrictionOffset a b x y + s • edgeLaplacian a b + t • edgeLaplacian c d) =
      restrictionRow (fun i j => Conn G F (v i) (v j)) x y s t := by
  obtain ⟨k, h⟩ := conn_agrees_partitionLabels G F a b c d
  let v := edgeRestrictionTerminals a b c d
  have hPred : (fun i j => Conn G F (v i) (v j)) =
      (fun i j => partitionLabels k i = partitionLabels k j) := by
    funext i j
    exact propext (h i j)
  have hMat : (connMatrix G F : Matrix V V ℝ).submatrix v v = partitionMatrix k := by
    ext i j
    simp only [Matrix.submatrix_apply, connMatrix, Matrix.of_apply, partitionMatrix, restrictionIndicator]
    by_cases hp : Conn G F (v i) (v j)
    · simp [hp, (h i j).mp hp]
    · have hq : partitionLabels k i ≠ partitionLabels k j := fun hk => hp ((h i j).mpr hk)
      rw [ite_eq_right hp, ite_eq_right hq]
  change partitionDet G F (restrictionOffset a b x y + s • edgeLaplacian a b + t • edgeLaplacian c d) =
    restrictionRow (fun i j => Conn G F (v i) (v j)) x y s t
  rw [partitionDet_terminal_restriction, hMat, partitionMatrix_restriction, ← hPred]

private theorem weighted_restrictionIndicator (G : Network V E) (L : Finset E) (w : E → ℝ)
    (P : Finset E → Prop) :
    ∑ F ∈ L.powerset.filter (IsForest G), (∏ e ∈ F, w e) * restrictionIndicator (P F) =
      massOn G w L P := by
  rw [massOn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hI : IsForest G F <;> by_cases hP : P F <;> simp [hI, hP, restrictionIndicator]

private theorem weighted_restrictionTrue (G : Network V E) (L : Finset E) (w : E → ℝ) :
    ∑ F ∈ L.powerset.filter (IsForest G), (∏ e ∈ F, w e) = massOn G w L (fun _ => True) := by
  simpa only [restrictionIndicator, ite_true, mul_one] using
    weighted_restrictionIndicator G L w (fun _ => True)

/-- The four-terminal restriction is determined by the masses of the six
connection events appearing in its coefficients. -/
theorem forestPolynomial_terminal_restriction [Fintype V] [DecidableEq V]
    (G : Network V E) (L : Finset E) (w : E → ℝ) (a b c d : V) (x y s t : ℝ) :
    let n := massOn G w L (fun _ => True)
    let A := massOn G w L (fun F => ¬ Conn G F a b)
    let B := massOn G w L (fun F => ¬ Conn G F c d)
    let X₀ := massOn G w L (fun F => ¬ Conn G F a c ∧ ¬ Conn G F a d ∧ ¬ Conn G F c d)
    let X₁ := massOn G w L (fun F => ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d)
    let U := massOn G w L (fun F => ¬ Conn G F c d ∧ ¬ (Conn G F a b ∨
      (Conn G F a c ∧ Conn G F b d) ∨ (Conn G F a d ∧ Conn G F b c)))
    let D := massOn G w L (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F a d ∧
      ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d)
    forestPolynomial G L w (restrictionOffset a b x y + s • edgeLaplacian a b + t • edgeLaplacian c d) =
      n * (1 + x + y) + A * x * y + s * (A * (2 + x + y)) +
        t * (2 * B + (B + X₀) * x + (B + X₁) * y + (U + D) * x * y) +
        s * t * (3 * U + D + (U + D) * (x + y)) := by
  let pa := fun F => ¬ Conn G F a b
  let pb := fun F => ¬ Conn G F c d
  let px := fun F => ¬ Conn G F a c ∧ ¬ Conn G F a d ∧ ¬ Conn G F c d
  let py := fun F => ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d
  let pu := fun F => ¬ Conn G F c d ∧ ¬ (Conn G F a b ∨
    (Conn G F a c ∧ Conn G F b d) ∨ (Conn G F a d ∧ Conn G F b c))
  let pd := fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F a d ∧
    ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d
  let support := L.powerset.filter (IsForest G)
  let m := fun F : Finset E => ∏ e ∈ F, w e
  dsimp only
  change (∑ F ∈ support, m F * partitionDet G F
    (restrictionOffset a b x y + s • edgeLaplacian a b + t • edgeLaplacian c d)) = _
  calc
    _ = ∑ F ∈ support,
        (m F * (1 + x + y) + (m F * restrictionIndicator (pa F)) * (x * y + s * (2 + x + y)) +
        (m F * restrictionIndicator (pb F)) * (t * (2 + x + y)) +
        (m F * restrictionIndicator (px F)) * (t * x) + (m F * restrictionIndicator (py F)) * (t * y) +
        (m F * restrictionIndicator (pu F)) * (t * x * y + s * t * (3 + x + y)) +
        (m F * restrictionIndicator (pd F)) * (t * x * y + s * t * (1 + x + y))) := by
      apply Finset.sum_congr rfl
      intro F _
      rw [partitionDet_restriction_formula]
      simp [restrictionRow, edgeRestrictionTerminals, pa, pb, px, py, pu, pd]
      ring
    _ = _ := by
      dsimp only [support, m, pa, pb, px, py, pu, pd]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, weighted_restrictionIndicator,
        weighted_restrictionTrue]
      ring

private theorem mass_partition_one_of_three [Fintype E] (G : Network V E) (w : E → ℝ)
    (K A B C : Finset E → Prop)
    (hAB : ∀ F, K F → A F → ¬ B F) (hAC : ∀ F, K F → A F → ¬ C F)
    (hBC : ∀ F, K F → B F → ¬ C F) :
    mass G w K = mass G w (fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ ¬ C F) +
      mass G w (fun F => K F ∧ A F ∧ ¬ B F ∧ ¬ C F) +
      mass G w (fun F => K F ∧ ¬ A F ∧ B F ∧ ¬ C F) +
      mass G w (fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ C F) := by
  let D := fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ ¬ C F
  let X := fun F => K F ∧ A F ∧ ¬ B F ∧ ¬ C F
  let Y := fun F => K F ∧ ¬ A F ∧ B F ∧ ¬ C F
  let Z := fun F => K F ∧ ¬ A F ∧ ¬ B F ∧ C F
  calc
    _ = mass G w (fun F => ((D F ∨ X F) ∨ Y F) ∨ Z F) := by
      apply mass_congr
      intro F _
      dsimp only [D, X, Y, Z]
      have := hAB F
      have := hAC F
      have := hBC F
      tauto
    _ = _ := by
      repeat rw [mass_or_disjoint G w]
      all_goals
        intro F _
        dsimp only [D, X, Y, Z]
        tauto

/-- Separation of three of the four terminals permits one attachment of
the fourth terminal, or leaves all four separated. -/
theorem mass_three_separated_four_sectors [Fintype E] (G : Network V E) (w : E → ℝ)
    {a b c d : V} (h : [a,b,c,d].Nodup) :
    let T : Finset V := {a,b,c,d}
    let D := W G w T ∅ ∅
    let X := W G w T {a,b} ∅
    mass G w (fun F => ¬ Conn G F a c ∧ ¬ Conn G F a d ∧ ¬ Conn G F c d) =
        D + X + (W G w T {b,c} ∅ + W G w T {b,d} ∅) ∧
      mass G w (fun F => ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d) =
        D + X + (W G w T {a,c} ∅ + W G w T {a,d} ∅) := by
  obtain ⟨hD, hAB, hAC, hAD, hBC, hBD⟩ := four_single_sector_masses G w h
  dsimp only
  constructor
  · rw [hD, hAB, hBC, hBD]
    have he := mass_partition_one_of_three G w
      (fun F => ¬ Conn G F a c ∧ ¬ Conn G F a d ∧ ¬ Conn G F c d)
      (fun F => Conn G F a b) (fun F => Conn G F b c) (fun F => Conn G F b d)
      (fun _ hK hab hbc => hK.1 (conn_trans G hab hbc))
      (fun _ hK hab hbd => hK.2.1 (conn_trans G hab hbd))
      (fun _ hK hbc hbd => hK.2.2 (conn_trans G (conn_symm G hbc) hbd))
    simpa only [and_assoc, and_left_comm, and_comm, add_assoc] using he
  · rw [hD, hAB, hAC, hAD]
    have he := mass_partition_one_of_three G w
      (fun F => ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d)
      (fun F => Conn G F a b) (fun F => Conn G F a c) (fun F => Conn G F a d)
      (fun _ hK hab hac => hK.1 (conn_trans G (conn_symm G hab) hac))
      (fun _ hK hab had => hK.2.1 (conn_trans G (conn_symm G hab) had))
      (fun _ hK hac had => hK.2.2 (conn_trans G (conn_symm G hac) had))
    simpa only [and_assoc, and_left_comm, and_comm, add_assoc] using he

/-- Unnormalized form of Lemma 4.3. Setting the two removed labels to zero
in `w` realizes the polynomial of the deleted graph on the same label type. -/
theorem forestPolynomial_disjoint_edge_restriction [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E)
    (h : [G.src e,G.dst e,G.src f,G.dst f].Nodup) (x y s t : ℝ) :
    let a := G.src e
    let b := G.dst e
    let c := G.src f
    let d := G.dst f
    let matrixDecEq := inferInstanceAs (DecidableEq V)
    let _ : DecidableEq V := Classical.decEq _
    let T : Finset V := {a,b,c,d}
    let n := mass G w (fun _ => True)
    let A := mass G w (fun F => ¬ Conn G F a b)
    let B := mass G w (fun F => ¬ Conn G F c d)
    let U := mass G w (fun F => ¬ Conn G F c d ∧ ¬ Conn G (insert f F) a b)
    let D := W G w T ∅ ∅
    let Z := W G w T {a,b} ∅
    let R₀ := W G w T {a,c} ∅ + W G w T {a,d} ∅
    let R₁ := W G w T {b,c} ∅ + W G w T {b,d} ∅
    let _ : DecidableEq V := matrixDecEq
    forestPolynomial G Finset.univ w
        (restrictionOffset a b x y + s • edgeLaplacian a b + t • edgeLaplacian c d) =
      n * (1 + x + y) + A * x * y + s * (A * (2 + x + y)) +
        t * (2 * B + (B + D + Z + R₁) * x + (B + D + Z + R₀) * y + (U + D) * x * y) +
        s * t * (3 * U + D + (U + D) * (x + y)) := by
  let a := G.src e
  let b := G.dst e
  let c := G.src f
  let d := G.dst f
  have hGeneral := forestPolynomial_terminal_restriction G Finset.univ w a b c d x y s t
  dsimp only [a, b, c, d] at hGeneral ⊢
  simp only [massOn_univ] at hGeneral
  obtain ⟨hX, hY⟩ := mass_three_separated_four_sectors G w h
  obtain ⟨hD, _, _, _, _, _⟩ := four_single_sector_masses G w h
  rw [hX, hY, ← hD] at hGeneral
  simpa only [conn_insert_ends_iff G f, add_assoc] using hGeneral

/-- The diagonal input used by the disjoint-edge Rayleigh inequality is symmetric. -/
theorem restrictionOffset_isSymm [DecidableEq V] (a b : V) (x y : ℝ) :
    (restrictionOffset a b x y).IsSymm := by
  have single_symm (i : V) : (Matrix.single i i (1 : ℝ)).IsSymm := by
    change (Matrix.single i i (1 : ℝ))ᵀ = Matrix.single i i 1
    exact Matrix.transpose_single _ _ _
  exact ((single_symm a).smul x).add ((single_symm b).smul y)

/-- The constant, two first, and mixed coefficients for Lemma 4.3. All
masses here are unnormalized. -/
theorem forestPolynomial_disjoint_edge_coefficients [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E)
    (h : [G.src e,G.dst e,G.src f,G.dst f].Nodup) (x y : ℝ) :
    let a := G.src e
    let b := G.dst e
    let c := G.src f
    let d := G.dst f
    let matrixDecEq := inferInstanceAs (DecidableEq V)
    let _ : DecidableEq V := Classical.decEq _
    let T : Finset V := {a,b,c,d}
    let n := mass G w (fun _ => True)
    let A := mass G w (fun F => ¬ Conn G F a b)
    let B := mass G w (fun F => ¬ Conn G F c d)
    let U := mass G w (fun F => ¬ Conn G F c d ∧ ¬ Conn G (insert f F) a b)
    let D := W G w T ∅ ∅
    let Z := W G w T {a,b} ∅
    let R₀ := W G w T {a,c} ∅ + W G w T {a,d} ∅
    let R₁ := W G w T {b,c} ∅ + W G w T {b,d} ∅
    let _ : DecidableEq V := matrixDecEq
    let p := forestPolynomial G Finset.univ w
    let X := restrictionOffset a b x y
    let H : Matrix V V ℝ := edgeLaplacian a b
    let K : Matrix V V ℝ := edgeLaplacian c d
    p X = n * (1 + x + y) + A * x * y ∧
      p (X + H) - p X = A * (2 + x + y) ∧
      p (X + K) - p X = 2 * B + (B + D + Z + R₁) * x + (B + D + Z + R₀) * y + (U + D) * x * y ∧
      p (X + H + K) - p (X + H) - p (X + K) + p X = 3 * U + D + (U + D) * (x + y) := by
  have h₀₀ := forestPolynomial_disjoint_edge_restriction G w e f h x y 0 0
  have h₁₀ := forestPolynomial_disjoint_edge_restriction G w e f h x y 1 0
  have h₀₁ := forestPolynomial_disjoint_edge_restriction G w e f h x y 0 1
  have h₁₁ := forestPolynomial_disjoint_edge_restriction G w e f h x y 1 1
  dsimp only at h₀₀ h₁₀ h₀₁ h₁₁ ⊢
  simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul] at h₀₀ h₁₀ h₀₁ h₁₁
  refine ⟨h₀₀, ?_, ?_, ?_⟩
  · rw [h₁₀, h₀₀]
    ring
  · rw [h₀₁, h₀₀]
    ring
  · rw [h₁₁, h₁₀, h₀₁, h₀₀]
    ring


/-- Deleting an available label is equivalent to setting that label's weight
to zero while keeping the same set of available labels. -/
theorem forestPolynomial_erase_eq_update_zero {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] [DecidableEq E] (G : Network V E)
    (L : Finset E) (w : E → R) (g : E) (X : Matrix V V R) :
    forestPolynomial G (L.erase g) w X = forestPolynomial G L (Function.update w g 0) X := by
  let S := (L.erase g).powerset.filter (IsForest G)
  let T := L.powerset.filter (IsForest G)
  have hsub : S ⊆ T := by
    intro F hF
    obtain ⟨hF, hforest⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hF).trans (Finset.erase_subset _ _)), hforest⟩
  change (∑ F ∈ S, (∏ e ∈ F, w e) * partitionDet G F X) =
    (∑ F ∈ T, (∏ e ∈ F, Function.update w g 0 e) * partitionDet G F X)
  calc
    _ = ∑ F ∈ S, (∏ e ∈ F, Function.update w g 0 e) * partitionDet G F X := by
      apply Finset.sum_congr rfl
      intro F hF
      congr 1
      apply Finset.prod_congr rfl
      intro e he
      have he' : e ∈ L.erase g := (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) he
      exact (Function.update_of_ne (Finset.mem_erase.mp he').1 0 w).symm
    _ = _ := by
      refine Finset.sum_subset hsub ?_
      intro F hF hn
      have hg : g ∈ F := by
        by_contra hnot
        apply hn
        obtain ⟨hF, hforest⟩ := Finset.mem_filter.mp hF
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hforest⟩
        intro e he
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ he), (Finset.mem_powerset.mp hF) he⟩
      rw [Finset.prod_eq_zero hg (Function.update_self g 0 w), zero_mul]

end ForestCorrelations

end
