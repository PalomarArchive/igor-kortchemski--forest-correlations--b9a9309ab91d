module

public import ForestCorrelations.Matrix.ForestOperator
public import ForestCorrelations.Stability.RayleighBoundary
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-! # Scalar embedding, continuity, and rank-one interpolation of the forest polynomial -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical

namespace ForestCorrelations

universe u v r s

variable {V : Type u} {E : Type v} {R : Type r} {S : Type s}
variable [CommRing R] [CommRing S] [Fintype V] [DecidableEq V]
variable (G : Network V E) (F : Finset E)

/-- The connectivity matrix commutes with coefficient maps because its entries are zero or one. -/
theorem map_connMatrix (φ : R →+* S) :
    φ.mapMatrix (connMatrix G F) = connMatrix G F := by
  ext i j
  change φ (if Conn G F i j then 1 else 0) = (if Conn G F i j then 1 else 0)
  by_cases h : Conn G F i j <;> simp [h]

/-- The partition determinant commutes with ring homomorphisms. -/
theorem map_partitionDet (φ : R →+* S) (A : Matrix V V R) :
    φ (partitionDet G F A) = partitionDet G F (φ.mapMatrix A) := by
  simp only [partitionDet, RingHom.map_det, map_add, map_one, map_mul, map_connMatrix]

/-- The forest polynomial commutes with extension of scalars. -/
theorem map_forestPolynomial (L : Finset E) (φ : R →+* S) (w : E → R) (A : Matrix V V R) :
    φ (forestPolynomial G L w A) = forestPolynomial G L (fun e => φ (w e)) (φ.mapMatrix A) := by
  simp only [forestPolynomial, map_sum, map_mul, map_prod, map_partitionDet]

/-- Evaluation on a real input agrees with evaluation after casting to complex numbers. -/
theorem ofReal_forestPolynomial (L : Finset E) (w : E → ℝ) (A : Matrix V V ℝ) :
    ((forestPolynomial G L w A : ℝ) : ℂ) =
      forestPolynomial G L (fun e => (w e : ℂ)) (Complex.ofRealHom.mapMatrix A) :=
  map_forestPolynomial G L Complex.ofRealHom w A

/-- The partition determinant is affine in a rank-one direction, also at singular offsets. -/
theorem partitionDet_affine_rankOne (A : Matrix V V R) (x y : V → R) (t : R) :
    partitionDet G F (A + t • Matrix.vecMulVec x y) = partitionDet G F A +
      t * (partitionDet G F (A + Matrix.vecMulVec x y) - partitionDet G F A) := by
  let C := (connMatrix G F : Matrix V V R)
  change (1 + (A + t • Matrix.vecMulVec x y) * C).det = (1 + A * C).det +
    t * ((1 + (A + Matrix.vecMulVec x y) * C).det - (1 + A * C).det)
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, ← add_assoc]
  exact det_rank_one_affine (1 + A * C) x (y ᵥ* C) t

/-- A sum of the partition determinants is still affine in every rank-one direction. -/
theorem forestPolynomial_affine_rankOne (L : Finset E) (w : E → R) (A : Matrix V V R)
    (x y : V → R) (t : R) :
    forestPolynomial G L w (A + t • Matrix.vecMulVec x y) = forestPolynomial G L w A +
      t * (forestPolynomial G L w (A + Matrix.vecMulVec x y) - forestPolynomial G L w A) := by
  let support := L.powerset.filter (IsForest G)
  let m := fun F : Finset E => ∏ e ∈ F, w e
  change (∑ F ∈ support, m F * partitionDet G F (A + t • Matrix.vecMulVec x y)) =
    (∑ F ∈ support, m F * partitionDet G F A) +
      t * ((∑ F ∈ support, m F * partitionDet G F (A + Matrix.vecMulVec x y)) -
        (∑ F ∈ support, m F * partitionDet G F A))
  calc
    _ = ∑ F ∈ support, (m F * partitionDet G F A +
        t * (m F * partitionDet G F (A + Matrix.vecMulVec x y) - m F * partitionDet G F A)) := by
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [partitionDet_affine_rankOne]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Four evaluations determine the restriction of the forest polynomial to two rank-one directions. -/
theorem forestPolynomial_biaffine_rankOne (L : Finset E) (w : E → R) (A : Matrix V V R)
    (x y z v : V → R) (s t : R) :
    let p := forestPolynomial G L w
    let X := Matrix.vecMulVec x y
    let Y := Matrix.vecMulVec z v
    p (A + s • X + t • Y) = p A + (p (A + X) - p A) * s +
      (p (A + Y) - p A) * t + (p (A + X + Y) - p (A + X) - p (A + Y) + p A) * s * t := by
  let X := Matrix.vecMulVec x y
  let Y := Matrix.vecMulVec z v
  change forestPolynomial G L w (A + s • X + t • Y) = _
  rw [forestPolynomial_affine_rankOne G L w (A + s • X) z v t]
  change forestPolynomial G L w (A + s • X) + t *
    (forestPolynomial G L w (A + s • X + Y) - forestPolynomial G L w (A + s • X)) = _
  rw [add_right_comm A (s • X) Y, forestPolynomial_affine_rankOne G L w (A + Y) x y s,
    forestPolynomial_affine_rankOne G L w A x y s, add_right_comm A Y X]
  ring

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The fixed-size determinant representation gives continuity, without changing
component indices as the matrix varies. -/
theorem continuous_partitionDet : Continuous (partitionDet (R := R) G F) := by
  unfold partitionDet
  exact (continuous_const.add (continuous_id.mul continuous_const)).matrix_det

/-- The forest polynomial is continuous in the matrix argument. -/
theorem continuous_forestPolynomial (L : Finset E) (w : E → R) :
    Continuous (forestPolynomial G L w) := by
  unfold forestPolynomial
  exact continuous_finsetSum _ fun F _ => continuous_const.mul (continuous_partitionDet G F)

end Topology

/-- The entrywise coefficient map preserves rank-one products. -/
theorem map_vecMulVec (φ : R →+* S) (x y : V → R) :
    φ.mapMatrix (Matrix.vecMulVec x y) = Matrix.vecMulVec (fun i => φ (x i)) (fun i => φ (y i)) := by
  ext i j
  change φ (x i * y j) = φ (x i) * φ (y j)
  exact map_mul φ _ _

/-- Shift the real matrix by a purely imaginary multiple of the identity. -/
def imaginaryShift (A : Matrix V V ℝ) (ε : ℝ) : Matrix V V ℂ :=
  Complex.ofRealHom.mapMatrix A + ((ε : ℂ) * Complex.I) • 1

private theorem imaginaryShift_zero (A : Matrix V V ℝ) :
    imaginaryShift A 0 = Complex.ofRealHom.mapMatrix A := by simp [imaginaryShift]

private theorem continuous_imaginaryShift (A : Matrix V V ℝ) :
    Continuous (imaginaryShift A) :=
  continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)

/-- The imaginary part of a shifted rank-one input is the real identity shift
plus two nonnegative rank-one terms when both variables are in the upper half-plane. -/
theorem imaginaryShift_rankOne_imaginaryPart (A : Matrix V V ℝ) (x y : V → ℝ)
    (ε : ℝ) (s t : ℂ) :
    let xC := fun i => (x i : ℂ)
    let yC := fun i => (y i : ℂ)
    (imaginaryShift A ε + s • Matrix.vecMulVec xC xC + t • Matrix.vecMulVec yC yC).map Complex.im =
      ε • (1 : Matrix V V ℝ) + s.im • Matrix.vecMulVec x x + t.im • Matrix.vecMulVec y y := by
  ext i j
  by_cases hij : i = j <;>
    simp [imaginaryShift, Matrix.vecMulVec_apply, Complex.mul_im, Complex.mul_re, hij]

/-- A real symmetric offset with a positive imaginary identity shift and two
upper-half-plane rank-one increments is an admissible input to stability. -/
theorem imaginaryShift_rankOne_admissible (A : Matrix V V ℝ) (hA : A.IsSymm)
    (x y : V → ℝ) {ε : ℝ} (hε : 0 < ε) {s t : ℂ} (hs : 0 < s.im) (ht : 0 < t.im) :
    let xC := fun i => (x i : ℂ)
    let yC := fun i => (y i : ℂ)
    let B := imaginaryShift A ε + s • Matrix.vecMulVec xC xC + t • Matrix.vecMulVec yC yC
    B.IsSymm ∧ (B.map Complex.im).PosDef := by
  let xC := fun i => (x i : ℂ)
  let yC := fun i => (y i : ℂ)
  let B := imaginaryShift A ε + s • Matrix.vecMulVec xC xC + t • Matrix.vecMulVec yC yC
  change B.IsSymm ∧ (B.map Complex.im).PosDef
  constructor
  · have hOne : (1 : Matrix V V ℂ).IsSymm := Matrix.isSymm_one
    have hx : (Matrix.vecMulVec xC xC).IsSymm := Matrix.IsSymm.ext fun i j => mul_comm _ _
    have hy : (Matrix.vecMulVec yC yC).IsSymm := Matrix.IsSymm.ext fun i j => mul_comm _ _
    exact (((hA.map Complex.ofRealHom).add (hOne.smul _)).add (hx.smul s)).add (hy.smul t)
  · have hIm : B.map Complex.im = _ := imaginaryShift_rankOne_imaginaryPart A x y ε s t
    rw [hIm]
    have hx : (Matrix.vecMulVec x x).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star x
    have hy : (Matrix.vecMulVec y y).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star y
    exact (((Matrix.PosDef.one : (1 : Matrix V V ℝ).PosDef).smul hε).add_posSemidef
      (hx.smul hs.le)).add_posSemidef (hy.smul ht.le)

/-- Nonvanishing of the positive imaginary perturbations implies the real
rank-one coefficient Rayleigh inequality at the original offset. -/
theorem forestPolynomial_Rayleigh_of_nonzero_perturbations (L : Finset E) (w : E → ℝ)
    (A : Matrix V V ℝ) (x y : V → ℝ)
    (hnonzero : ∀ {ε : ℝ}, 0 < ε → ∀ {s t : ℂ}, 0 < s.im → 0 < t.im →
      forestPolynomial G L (fun e => (w e : ℂ))
        (imaginaryShift A ε + s • Matrix.vecMulVec (fun i => (x i : ℂ)) (fun i => (x i : ℂ)) +
          t • Matrix.vecMulVec (fun i => (y i : ℂ)) (fun i => (y i : ℂ))) ≠ 0) :
    let p := forestPolynomial G L w
    let X := Matrix.vecMulVec x x
    let Y := Matrix.vecMulVec y y
    (p (A + X) - p A) * (p (A + Y) - p A) ≥
      p A * (p (A + X + Y) - p (A + X) - p (A + Y) + p A) := by
  let p := forestPolynomial G L w
  let pc := forestPolynomial G L (fun e => (w e : ℂ))
  let X := Matrix.vecMulVec x x
  let Y := Matrix.vecMulVec y y
  let xC := fun i => (x i : ℂ)
  let yC := fun i => (y i : ℂ)
  let XC := Matrix.vecMulVec xC xC
  let YC := Matrix.vecMulVec yC yC
  let Sε := imaginaryShift A
  let a := fun ε => pc (Sε ε)
  let b := fun ε => pc (Sε ε + XC) - a ε
  let c := fun ε => pc (Sε ε + YC) - a ε
  let d := fun ε => pc (Sε ε + XC + YC) - pc (Sε ε + XC) - pc (Sε ε + YC) + a ε
  have hpc : Continuous pc := continuous_forestPolynomial G L _
  have hS : Continuous Sε := continuous_imaginaryShift A
  have ha : Continuous a := hpc.comp hS
  have hb : Continuous b := (hpc.comp (hS.add continuous_const)).sub ha
  have hc : Continuous c := (hpc.comp (hS.add continuous_const)).sub ha
  have hd : Continuous d :=
    (((hpc.comp ((hS.add continuous_const).add continuous_const)).sub
      (hpc.comp (hS.add continuous_const))).sub (hpc.comp (hS.add continuous_const))).add ha
  have eqX : Complex.ofRealHom.mapMatrix X = XC := map_vecMulVec Complex.ofRealHom x x
  have eqY : Complex.ofRealHom.mapMatrix Y = YC := map_vecMulVec Complex.ofRealHom y y
  have heval (M : Matrix V V ℝ) : pc (Complex.ofRealHom.mapMatrix M) = (p M : ℂ) :=
    (ofReal_forestPolynomial G L w M).symm
  have ha0 : a 0 = (p A : ℂ) := by
    change pc (imaginaryShift A 0) = _
    rw [imaginaryShift_zero, heval]
  have hb0 : b 0 = ((p (A + X) - p A : ℝ) : ℂ) := by
    change pc (imaginaryShift A 0 + XC) - a 0 = _
    rw [imaginaryShift_zero, ← eqX, ← map_add, heval, ha0, Complex.ofReal_sub]
  have hc0 : c 0 = ((p (A + Y) - p A : ℝ) : ℂ) := by
    change pc (imaginaryShift A 0 + YC) - a 0 = _
    rw [imaginaryShift_zero, ← eqY, ← map_add, heval, ha0, Complex.ofReal_sub]
  have hd0 : d 0 = ((p (A + X + Y) - p (A + X) - p (A + Y) + p A : ℝ) : ℂ) := by
    change pc (imaginaryShift A 0 + XC + YC) - pc (imaginaryShift A 0 + XC) -
      pc (imaginaryShift A 0 + YC) + a 0 = _
    simp only [imaginaryShift_zero, ← eqX, ← eqY, ← map_add, heval, ha0,
      Complex.ofReal_add, Complex.ofReal_sub]
  exact Stability.RayleighBoundary.boundary_coefficient_inequality
    ha.continuousAt hb.continuousAt hc.continuousAt hd.continuousAt ha0 hb0 hc0 hd0 (by
      intro ε hε s t hs ht
      have h := hnonzero hε hs ht
      rw [forestPolynomial_biaffine_rankOne] at h
      exact h)

/-- Complex stability of the forest polynomial implies the real rank-one coefficient
Rayleigh inequality at any real symmetric offset, including singular or negative offsets. -/
theorem forestPolynomial_Rayleigh_of_stability (L : Finset E) (w : E → ℝ)
    (hstable : ∀ M : Matrix V V ℂ, M.IsSymm → (M.map Complex.im).PosDef →
      forestPolynomial G L (fun e => (w e : ℂ)) M ≠ 0)
    (A : Matrix V V ℝ) (hA : A.IsSymm) (x y : V → ℝ) :
    let p := forestPolynomial G L w
    let X := Matrix.vecMulVec x x
    let Y := Matrix.vecMulVec y y
    (p (A + X) - p A) * (p (A + Y) - p A) ≥
      p A * (p (A + X + Y) - p (A + X) - p (A + Y) + p A) := by
  apply forestPolynomial_Rayleigh_of_nonzero_perturbations G L w A x y
  intro ε hε s t hs ht
  obtain ⟨hsymm, hpd⟩ := imaginaryShift_rankOne_admissible A hA x y hε hs ht
  exact hstable _ hsymm hpd

end ForestCorrelations

end
