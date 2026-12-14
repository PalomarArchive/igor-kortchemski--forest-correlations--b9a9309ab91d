module

public import ForestCorrelations.Matrix.Fold
public import ForestCorrelations.Matrix.PolyOperator
public import ForestCorrelations.Stability.Propagation
public import ForestCorrelations.Stability.ImaginaryDeterminant
public import ForestCorrelations.Stability.Margin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The graph forest polynomial inherits the determinant's nonvanishing -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical

namespace ForestCorrelations

universe u v r

variable {V : Type u} {E : Type v} {R : Type r}
variable [Fintype V] [DecidableEq V] [CommRing R]
variable (G : Network V E)

/-- The proved fixed-partition identity discharges the hypothesis of the graph-level insertion recurrence. -/
theorem graphOperator_partitionDet (w : E → R) (e : E) (F : Finset E) (A : Matrix V V R) :
    MatrixFold.graphOperator G w e (partitionDet G F) A = partitionDet G F A +
      if ¬ Conn G F (G.src e) (G.dst e) then w e * partitionDet G (insert e F) A else 0 := by
  change partitionDet G F (A + w e • edgeLaplacian (G.src e) (G.dst e)) -
    w e * mixedDiag (partitionDet G F) (G.src e) (G.dst e)
      (A + w e • edgeLaplacian (G.src e) (G.dst e)) = _
  have h := partitionDet_insert_operator G F e A (w e)
  dsimp only at h
  by_cases hconn : Conn G F (G.src e) (G.dst e) <;> simpa [hconn] using h

/-- Applying the labelled-edge operator gives the polynomial with that fresh label inserted. -/
theorem forestPolynomial_insert_operator (w : E → R) (L : Finset E) (e : E) (he : e ∉ L)
    (A : Matrix V V R) :
    forestPolynomial G (insert e L) w A = MatrixFold.graphOperator G w e (forestPolynomial G L w) A :=
  MatrixFold.forestPolynomial_insert G w L e he A fun F _ _ _ => graphOperator_partitionDet G w e F A

omit [Fintype V] [DecidableEq V] in
private theorem conn_empty_eq (i j : V) : Conn G (∅ : Finset E) i j ↔ i = j := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => obtain ⟨e, he, _⟩ := h; exact (Finset.notMem_empty e he).elim
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact conn_refl G ∅ i

@[simp] theorem partitionDet_empty (A : Matrix V V R) : partitionDet G ∅ A = (1 + A).det := by
  have hC : (connMatrix G ∅ : Matrix V V R) = 1 := by
    ext i j
    simp only [connMatrix, Matrix.of_apply, conn_empty_eq, Matrix.one_apply]
  simp [partitionDet, hC]

@[simp] theorem forestPolynomial_empty (w : E → R) (A : Matrix V V R) :
    forestPolynomial G ∅ w A = (1 + A).det := by
  rw [MatrixFold.forestPolynomial_eq_sum]
  simp [isForest_empty]

/-- The matrix form of the operator identity is an ordered composition over the edge labels. -/
theorem forestPolynomial_eq_edgeOperators (w : E → R) (labels : List E) (hNodup : labels.Nodup)
    (A : Matrix V V R) : forestPolynomial G labels.toFinset w A =
      MatrixFold.applyEdgeOperators G w labels (fun B => (1 + B).det) A := by
  have hbase : partitionDet (R := R) G ∅ = fun B => (1 + B).det :=
    funext (partitionDet_empty G)
  rw [← hbase]
  exact (MatrixFold.applyEdgeOperators_toFinset G w
    (fun e F _ _ A => graphOperator_partitionDet G w e F A) labels hNodup A).symm

private def classicalUpdate (z : V → ℂ) (i : V) (u : ℂ) : V → ℂ :=
  @Function.update V (fun _ => ℂ) (Classical.decEq V) z i u

omit [Fintype V] in
private theorem diagonal_update_eq (z : V → ℂ) (i : V) (u : ℂ) :
    Matrix.diagonal (classicalUpdate z i u) =
      Matrix.diagonal z + (u - z i) • Matrix.single i i 1 := by
  ext j k
  by_cases hjk : j = k
  · subst k
    by_cases hji : j = i
    · subst j
      simp [classicalUpdate]
    · simp [classicalUpdate, hji, Ne.symm hji]
  · simp [hjk]
    aesop

private theorem separatelyAffine_forestPolynomial_diagonal (w : E → ℂ) (L : Finset E)
    (A : Matrix V V ℂ) : Stability.Operators.SeparatelyAffine
      (fun z => forestPolynomial G L w (A + Matrix.diagonal z - 1)) := by
  intro z i u
  let B := A + Matrix.diagonal (classicalUpdate z i 0) - 1
  change forestPolynomial G L w (A + Matrix.diagonal (classicalUpdate z i u) - 1) =
    forestPolynomial G L w B + u * (forestPolynomial G L w (A + Matrix.diagonal
      (classicalUpdate z i 1) - 1) - forestPolynomial G L w B)
  have h (t : ℂ) : A + Matrix.diagonal (classicalUpdate z i t) - 1 = B + t • Matrix.single i i 1 := by
    rw [diagonal_update_eq]
    dsimp only [B]
    rw [diagonal_update_eq, zero_sub, sub_smul, neg_smul]
    abel
  rw [h u, h 1, one_smul]
  change forestPolynomial G L w (B + u • Matrix.single i i 1) =
    forestPolynomial G L w B + u * (forestPolynomial G L w (B + Matrix.single i i 1) -
      forestPolynomial G L w B)
  rw [Matrix.single_eq_single_vecMulVec_single]
  exact forestPolynomial_affine_rankOne G L w B _ _ u

omit [Fintype V] in
/-- In a separately affine diagonal slice, adding one in each coordinate
computes the same coefficient as replacing the coordinates by zero and one. -/
theorem mixedDiag_eq_mixedDifference_diagonal (p : Matrix V V ℂ → ℂ) (A : Matrix V V ℂ)
    {i j : V} (hij : i ≠ j) (z : V → ℂ)
    (ha : Stability.Operators.SeparatelyAffine (fun z => p (A + Matrix.diagonal z - 1))) :
    mixedDiag p i j (A + Matrix.diagonal z - 1) =
      Stability.Operators.mixedDifference (fun z => p (A + Matrix.diagonal z - 1)) i j z := by
  let B := A + Matrix.diagonal z - 1
  let f := fun z => p (A + Matrix.diagonal z - 1)
  let P := Stability.Operators.pairEval f z i j
  have hp (s t : ℂ) : P (z i + s) (z j + t) =
      p (B + s • Matrix.single i i 1 + t • Matrix.single j j 1) := by
    change p (A + Matrix.diagonal (classicalUpdate (classicalUpdate z i (z i + s)) j (z j + t)) - 1) = _
    rw [diagonal_update_eq, diagonal_update_eq]
    have hj : classicalUpdate z i (z i + s) j = z j := by
      simp [classicalUpdate, Ne.symm hij]
    rw [hj]
    simp only [add_sub_cancel_left]
    congr 1
    dsimp only [B]
    abel
  have hP (x y : ℂ) := Stability.Operators.separatelyAffine_pairEval ha hij z x y
  change p (B + Matrix.single i i 1 + Matrix.single j j 1) - p (B + Matrix.single i i 1) -
    p (B + Matrix.single j j 1) + p B = (P 1 1 - P 1 0) - (P 0 1 - P 0 0)
  have h11 := hp 1 1
  have h10 := hp 1 0
  have h01 := hp 0 1
  have h00 := hp 0 0
  simp only [one_smul, zero_smul, add_zero] at h11 h10 h01 h00
  rw [← h11, ← h10, ← h01, ← h00]
  dsimp only [P, f]
  rw [hP (z i + 1) (z j + 1), hP (z i + 1) (z j), hP (z i) (z j + 1), hP (z i) (z j)]
  ring

omit [Fintype V] [DecidableEq V] in
/-- In a separately affine function, the mixed diagonal difference is the
iterated partial derivative appearing in the edge operator of Lemma 2.1. -/
theorem mixedDifference_eq_iterated_deriv {f : (V → ℂ) → ℂ}
    (hf : Stability.Operators.SeparatelyAffine f) {i j : V} (hij : i ≠ j) (z : V → ℂ) :
    Stability.Operators.mixedDifference f i j z =
      deriv (fun s : ℂ => deriv (Stability.Operators.pairEval f z i j s) (z j)) (z i) := by
  let P := Stability.Operators.pairEval f z i j
  let a := P 0 0
  let b := P 1 0 - P 0 0
  let c := P 0 1 - P 0 0
  let d := P 1 1 - P 1 0 - P 0 1 + P 0 0
  have hP (s t : ℂ) : P s t = a + b * s + c * t + d * s * t :=
    Stability.Operators.separatelyAffine_pairEval hf hij z s t
  have hs (s : ℂ) : deriv (P s) (z j) = c + d * s := by
    have heq : P s = fun t => (a + b * s) + (c + d * s) * t := by
      funext t
      rw [hP]
      ring
    rw [heq]
    exact ((hasDerivAt_const_mul (x := z j) (c + d * s)).const_add (a + b * s)).deriv
  change (P 1 1 - P 1 0) - (P 0 1 - P 0 0) = deriv (fun s => deriv (P s) (z j)) (z i)
  simp_rw [hs]
  rw [((hasDerivAt_const_mul (x := z i) d).const_add c).deriv]
  dsimp only [d]
  ring

private theorem map_smul_edgeLaplacian (a : ℝ) (i j : V) :
    Complex.ofRealHom.mapMatrix (a • (edgeLaplacian i j : Matrix V V ℝ)) =
      (a : ℂ) • edgeLaplacian i j := by
  let r : V → ℝ := Pi.single i 1 - Pi.single j 1
  let c : V → ℂ := Pi.single i 1 - Pi.single j 1
  have hsingle (k n : V) : (((Pi.single k 1 : V → ℝ) n : ℝ) : ℂ) = (Pi.single k 1 : V → ℂ) n := by
    by_cases h : k = n
    · subst n; simp
    · simp [Ne.symm h]
  have hc (k : V) : (r k : ℂ) = c k := by
    simp only [r, c, Pi.sub_apply, Complex.ofReal_sub, hsingle]
  ext k n
  change ((a * (r k * r n) : ℝ) : ℂ) = (a : ℂ) * (c k * c n)
  simp only [Complex.ofReal_mul, hc]

/-- On the diagonal slice an edge insertion translates the matrix argument
by the weighted Laplacian and then acts by the elementary diagonal operator. -/
theorem forestPolynomial_insert_diagonal_operator (w : E → ℝ) (L : Finset E)
    (e : E) (he : e ∉ L) (A : Matrix V V ℂ) (z : V → ℂ) :
    let C := A + (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e)
    forestPolynomial G (insert e L) (fun e => (w e : ℂ)) (A + Matrix.diagonal z - 1) =
      Stability.Operators.elementaryOperator (w e) (G.src e) (G.dst e)
        (fun z => forestPolynomial G L (fun e => (w e : ℂ)) (C + Matrix.diagonal z - 1)) z := by
  let C := A + (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e)
  let p := forestPolynomial G L (fun e => (w e : ℂ))
  dsimp only
  rw [forestPolynomial_insert_operator G _ L e he]
  change p ((A + Matrix.diagonal z - 1) + (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e)) -
    (w e : ℂ) * mixedDiag p (G.src e) (G.dst e)
      ((A + Matrix.diagonal z - 1) + (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e)) = _
  have hmat : (A + Matrix.diagonal z - 1) + (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e) =
      C + Matrix.diagonal z - 1 := by dsimp only [C]; abel
  rw [hmat, mixedDiag_eq_mixedDifference_diagonal p C (G.loopless e) z
    (separatelyAffine_forestPolynomial_diagonal G _ L C)]
  rfl

/-- The sum of the weighted Laplacian directions over an ordered label list. -/
def labelledLaplacian (w : E → ℝ) (labels : List E) : Matrix V V ℂ :=
  (labels.map fun e => (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e)).sum

/-- The operator formula on the whole diagonal slice, before evaluation at one. -/
theorem forestPolynomial_diagonal_eq_operators (w : E → ℝ) (labels : List E)
    (hNodup : labels.Nodup) (A : Matrix V V ℂ) (z : V → ℂ) :
    forestPolynomial G labels.toFinset (fun e => (w e : ℂ)) (A + Matrix.diagonal z - 1) =
      Stability.applyEdgeOperators G w labels (fun u =>
        (A + labelledLaplacian G w labels + Matrix.diagonal u).det) z := by
  induction labels generalizing A z with
  | nil => simp [labelledLaplacian, Stability.applyEdgeOperators]
  | cons e labels ih =>
    have he : e ∉ labels.toFinset := by simpa using (List.nodup_cons.mp hNodup).1
    have htail := (List.nodup_cons.mp hNodup).2
    let C := A + (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e)
    rw [List.toFinset_cons, forestPolynomial_insert_diagonal_operator G w labels.toFinset e he A z]
    have hfun : (fun z => forestPolynomial G labels.toFinset (fun e => (w e : ℂ))
        (C + Matrix.diagonal z - 1)) =
      Stability.applyEdgeOperators G w labels (fun u =>
        (C + labelledLaplacian G w labels + Matrix.diagonal u).det) := funext (ih htail C)
    change Stability.Operators.elementaryOperator (w e) (G.src e) (G.dst e)
      (fun z => forestPolynomial G labels.toFinset (fun e => (w e : ℂ)) (C + Matrix.diagonal z - 1)) z = _
    rw [hfun]
    simp [Stability.applyEdgeOperators, labelledLaplacian, C, add_assoc]

/-- Lemma 2.1: the forest polynomial is the determinant acted on by the
diagonal edge operators, evaluated at the all-ones vector. -/
theorem forestPolynomial_operator_formula (w : E → ℝ) (labels : List E)
    (hNodup : labels.Nodup) (A : Matrix V V ℂ) :
    forestPolynomial G labels.toFinset (fun e => (w e : ℂ)) A =
      Stability.applyEdgeOperators G w labels (fun z =>
        (A + labelledLaplacian G w labels + Matrix.diagonal z).det) (fun _ => 1) := by
  simpa using forestPolynomial_diagonal_eq_operators G w labels hNodup A (fun _ => 1)

/-- Stability in the shifted diagonal variables. The real edge translations
preserve the same imaginary margin at every step of the labelled induction. -/
theorem forestPolynomial_nonzero_shifted_diagonal (w : E → ℝ) (L : Finset E)
    (hw : ∀ e ∈ L, 0 ≤ w e) (A : Matrix V V ℂ) (δ : ℝ)
    (hre : (A.map Complex.re).IsSymm) (hmargin : (A.map Complex.im - δ • (1 : Matrix V V ℝ)).PosDef)
    (z : V → ℂ) (hz : ∀ i, -δ < (z i).im) :
    forestPolynomial G L (fun e => (w e : ℂ)) (A + Matrix.diagonal z - 1) ≠ 0 := by
  classical
  induction L using Finset.induction_on generalizing A z with
  | empty =>
    rw [forestPolynomial_empty]
    have hmat : 1 + (A + Matrix.diagonal z - 1) = A + Matrix.diagonal z := by abel
    rw [hmat]
    simpa using Stability.ImaginaryDeterminant.det_add_real_add_diagonal_ne_zero
      A (0 : Matrix V V ℝ) z δ hre Matrix.isSymm_zero hmargin hz
  | @insert e L he ih =>
    let C := A + (w e : ℂ) • edgeLaplacian (G.src e) (G.dst e)
    let B := w e • (edgeLaplacian (G.src e) (G.dst e) : Matrix V V ℝ)
    have hCW : C = A + Complex.ofRealHom.mapMatrix B := by
      dsimp only [C, B]
      rw [map_smul_edgeLaplacian]
    have hB : B.IsSymm := by
      apply Matrix.IsSymm.smul _
      exact Matrix.IsSymm.ext fun i j => mul_comm _ _
    have hCre : (C.map Complex.re).IsSymm := by
      have heq : C.map Complex.re = A.map Complex.re + B := by
        rw [hCW]
        ext i j
        simp [Complex.add_re]
      exact heq.symm ▸ hre.add hB
    have hCim : C.map Complex.im = A.map Complex.im := by
      rw [hCW]
      ext i j
      simp [Complex.add_im]
    have hCmargin : (C.map Complex.im - δ • (1 : Matrix V V ℝ)).PosDef := by rwa [hCim]
    have hL : ∀ f ∈ L, 0 ≤ w f := fun f hf => hw f (Finset.mem_insert_of_mem hf)
    let p := forestPolynomial G L (fun e => (w e : ℂ))
    let f := fun z => p (C + Matrix.diagonal z - 1)
    have ha : Stability.Operators.SeparatelyAffine f := separatelyAffine_forestPolynomial_diagonal G _ L C
    have hn (z : V → ℂ) (hz : ∀ i, -δ < (z i).im) : f z ≠ 0 := ih hL C hCre hCmargin z hz
    have hstep := Stability.Operators.elementaryOperator_nonzero ha hn (G.loopless e)
      (hw e (Finset.mem_insert_self _ _)) hz
    rw [forestPolynomial_insert_diagonal_operator G w L e he A z]
    exact hstep

/-- A positive definite imaginary margin gives stability of the forest polynomial. -/
theorem forestPolynomial_nonzero_of_imaginary_margin (w : E → ℝ) (L : Finset E)
    (hw : ∀ e ∈ L, 0 ≤ w e) (A : Matrix V V ℂ) (hA : A.IsSymm) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : (A.map Complex.im - δ • (1 : Matrix V V ℝ)).PosDef) :
    forestPolynomial G L (fun e => (w e : ℂ)) A ≠ 0 := by
  have hz (i : V) : -δ < ((fun _ : V => (1 : ℂ)) i).im := by
    simpa using neg_neg_of_pos hδ
  simpa using forestPolynomial_nonzero_shifted_diagonal G w L hw A δ
    (hA.map Complex.re) hmargin (fun _ => 1) hz

/-- Proposition 2.3: the matrix forest polynomial is nonzero at every
complex symmetric offset with positive definite imaginary part. -/
theorem forestPolynomial_stable (w : E → ℝ) (L : Finset E)
    (hw : ∀ e ∈ L, 0 ≤ w e) (A : Matrix V V ℂ) (hA : A.IsSymm)
    (hIm : (A.map Complex.im).PosDef) :
    forestPolynomial G L (fun e => (w e : ℂ)) A ≠ 0 := by
  obtain ⟨δ, hδ, hmargin⟩ := Stability.exists_posDef_diagonal_margin hIm
  exact forestPolynomial_nonzero_of_imaginary_margin G w L hw A hA hδ hmargin

/-- Corollary 2.4 in coefficient form. At a real symmetric offset the two
rank-one directions have four real coefficients satisfying the Rayleigh inequality. -/
theorem forestPolynomial_Rayleigh (L : Finset E) (w : E → ℝ) (hw : ∀ e ∈ L, 0 ≤ w e)
    (A : Matrix V V ℝ) (hA : A.IsSymm) (x y : V → ℝ) :
    let p := forestPolynomial G L w
    let X := Matrix.vecMulVec x x
    let Y := Matrix.vecMulVec y y
    (p (A + X) - p A) * (p (A + Y) - p A) ≥
      p A * (p (A + X + Y) - p (A + X) - p (A + Y) + p A) := by
  apply forestPolynomial_Rayleigh_of_nonzero_perturbations G L w A x y
  intro ε hε s t hs ht
  obtain ⟨hsymm, _⟩ := imaginaryShift_rankOne_admissible A hA x y hε hs ht
  have hmargin : 0 < ε / 2 := div_pos hε (by positivity)
  apply forestPolynomial_nonzero_of_imaginary_margin G w L hw _ hsymm hmargin
  rw [imaginaryShift_rankOne_imaginaryPart]
  have heq : ε • (1 : Matrix V V ℝ) + s.im • Matrix.vecMulVec x x + t.im • Matrix.vecMulVec y y -
      (ε / 2) • (1 : Matrix V V ℝ) =
      (ε - ε / 2) • (1 : Matrix V V ℝ) + s.im • Matrix.vecMulVec x x + t.im • Matrix.vecMulVec y y := by
    rw [sub_smul]
    abel
  rw [heq]
  have hhalf : 0 < ε - ε / 2 := by linarith
  have hx : (Matrix.vecMulVec x x).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star x
  have hy : (Matrix.vecMulVec y y).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star y
  exact (((Matrix.PosDef.one : (1 : Matrix V V ℝ).PosDef).smul hhalf).add_posSemidef
    (hx.smul hs.le)).add_posSemidef (hy.smul ht.le)

/-- The derivative in a rank-one direction is its linear coefficient. -/
theorem forestPolynomial_hasDerivAt_rankOne (L : Finset E) (w : E → ℝ) (A : Matrix V V ℝ)
    (x y : V → ℝ) (s₀ : ℝ) :
    let p := forestPolynomial G L w
    let X := Matrix.vecMulVec x y
    HasDerivAt (fun s : ℝ => p (A + s • X)) (p (A + X) - p A) s₀ := by
  let p := forestPolynomial G L w
  let X := Matrix.vecMulVec x y
  let b := p (A + X) - p A
  change HasDerivAt (fun s : ℝ => p (A + s • X)) b s₀
  have eq : (fun s : ℝ => p (A + s • X)) = fun s => p A + s * b :=
    funext (forestPolynomial_affine_rankOne G L w A x y)
  rw [eq]
  have hlin : HasDerivAt (fun s : ℝ => s * b) b s₀ :=
    HasDerivAt.congr_deriv ((hasDerivAt_id' s₀).mul_const b) (one_mul b)
  exact hlin.const_add (p A)

/-- The iterated derivative in two rank-one directions is their mixed coefficient. -/
theorem forestPolynomial_hasDerivAt_rankOne_mixed (L : Finset E) (w : E → ℝ) (A : Matrix V V ℝ)
    (x y z v : V → ℝ) (t₀ : ℝ) :
    let p := forestPolynomial G L w
    let X := Matrix.vecMulVec x y
    let Y := Matrix.vecMulVec z v
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => p (A + s • X + t • Y)) 0)
      (p (A + X + Y) - p (A + X) - p (A + Y) + p A) t₀ := by
  let p := forestPolynomial G L w
  let X := Matrix.vecMulVec x y
  let Y := Matrix.vecMulVec z v
  have eq (t : ℝ) :
      deriv (fun s : ℝ => p (A + s • X + t • Y)) 0 = p (A + X + t • Y) - p (A + t • Y) := by
    have h := (forestPolynomial_hasDerivAt_rankOne G L w (A + t • Y) x y 0).deriv
    change deriv (fun s : ℝ => p (A + t • Y + s • X)) 0 = p (A + t • Y + X) - p (A + t • Y) at h
    simpa only [add_right_comm A (t • Y)] using h
  change HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => p (A + s • X + t • Y)) 0) _ t₀
  simp only [eq]
  have h₁ := forestPolynomial_hasDerivAt_rankOne G L w (A + X) z v t₀
  have h₂ := forestPolynomial_hasDerivAt_rankOne G L w A z v t₀
  exact HasDerivAt.congr_deriv (HasDerivAt.sub h₁ h₂) (by ring)

/-- Corollary 2.4 in derivative form. The two first derivatives bound the mixed
derivative times the unperturbed forest polynomial. -/
theorem forestPolynomial_Rayleigh_deriv (L : Finset E) (w : E → ℝ)
    (hw : ∀ e ∈ L, 0 ≤ w e) (A : Matrix V V ℝ) (hA : A.IsSymm) (x y : V → ℝ) :
    let p := forestPolynomial G L w
    let X := Matrix.vecMulVec x x
    let Y := Matrix.vecMulVec y y
    deriv (fun s : ℝ => p (A + s • X)) 0 * deriv (fun t : ℝ => p (A + t • Y)) 0 ≥
      p A * deriv (fun t : ℝ => deriv (fun s : ℝ => p (A + s • X + t • Y)) 0) 0 := by
  dsimp only
  rw [(forestPolynomial_hasDerivAt_rankOne G L w A x x 0).deriv,
    (forestPolynomial_hasDerivAt_rankOne G L w A y y 0).deriv,
    (forestPolynomial_hasDerivAt_rankOne_mixed G L w A x x y y 0).deriv]
  exact forestPolynomial_Rayleigh G L w hw A hA x y

end ForestCorrelations

end
