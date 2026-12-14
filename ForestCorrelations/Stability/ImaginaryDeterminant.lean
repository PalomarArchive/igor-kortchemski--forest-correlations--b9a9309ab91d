module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ForestCorrelations.Stability.ImaginaryDeterminant

open Matrix

/-- Entrywise real part of a complex matrix. -/
def realPart {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℝ :=
  A.map Complex.re

/-- Entrywise imaginary part of a complex matrix. -/
def imaginaryPart {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℝ :=
  A.map Complex.im

private lemma imaginary_entry (r s u v u' v' : ℝ) :
    Complex.imLm (star ((u : ℂ) + Complex.I * (v : ℂ)) *
      (((r : ℂ) + Complex.I * (s : ℂ)) * ((u' : ℂ) + Complex.I * (v' : ℂ)))) =
      (u * r * v' - v * r * u') + (u * s * u' + v * s * v') := by
  simp [Complex.mul_im]
  ring

private lemma imaginary_dotProduct_mulVec {n : Type*} [Fintype n]
    (R S : Matrix n n ℝ) (u v : n → ℝ) :
    (star (fun i => (u i : ℂ) + Complex.I * (v i : ℂ)) ⬝ᵥ
      ((fun i j => (R i j : ℂ) + Complex.I * (S i j : ℂ)) *ᵥ
        (fun i => (u i : ℂ) + Complex.I * (v i : ℂ)))).im =
      (u ⬝ᵥ R *ᵥ v - v ⬝ᵥ R *ᵥ u) +
        (u ⬝ᵥ S *ᵥ u + v ⬝ᵥ S *ᵥ v) := by
  classical
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  change Complex.imLm (∑ i, ∑ j, star ((u i : ℂ) + Complex.I * (v i : ℂ)) *
    (((R i j : ℂ) + Complex.I * (S i j : ℂ)) *
      ((u j : ℂ) + Complex.I * (v j : ℂ)))) = _
  simp_rw [(map_sum Complex.imLm)]
  simp_rw [imaginary_entry]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf

/-- A complex matrix with symmetric real part and positive definite imaginary part has
nonzero determinant. In particular, it cannot have a nonzero vector in its kernel. -/
theorem det_ne_zero_of_posDef_imaginaryPart {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hre : (realPart A).IsSymm)
    (him : (imaginaryPart A).PosDef) : A.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨x, hx, hxker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : n → ℝ := fun i => (x i).re
  let v : n → ℝ := fun i => (x i).im
  have hxrep : x = fun i => (u i : ℂ) + Complex.I * (v i : ℂ) := by
    funext i
    exact (Complex.re_add_im (x i)).symm.trans (by rw [mul_comm])
  have hdecomp : A = fun i j =>
      ((realPart A i j : ℝ) : ℂ) + Complex.I * ((imaginaryPart A i j : ℝ) : ℂ) := by
    funext i j
    simpa [realPart, imaginaryPart, mul_comm] using (Complex.re_add_im (A i j)).symm
  have hq : star x ⬝ᵥ A *ᵥ x = 0 := by simp [hxker]
  have hqim := congrArg Complex.im hq
  rw [hxrep, hdecomp, imaginary_dotProduct_mulVec] at hqim
  have hcross : u ⬝ᵥ realPart A *ᵥ v - v ⬝ᵥ realPart A *ᵥ u = 0 :=
    sub_eq_zero.mpr hre.dotProduct_mulVec_comm
  rw [hcross, zero_add] at hqim
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    rw [hxrep]
    funext i
    simp [h.1, h.2]
  have hpos : 0 < u ⬝ᵥ imaginaryPart A *ᵥ u + v ⬝ᵥ imaginaryPart A *ᵥ v := by
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (by simpa using him.dotProduct_mulVec_pos hu)
        (by simpa using him.posSemidef.dotProduct_mulVec_nonneg v)
    · exact add_pos_of_nonneg_of_pos (by simpa using him.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa using him.dotProduct_mulVec_pos hv)
  simp only [Complex.zero_im] at hqim
  linarith


/-- Adding a real symmetric matrix and a complex diagonal preserves invertibility in the
stability region defined by a uniform lower bound on the diagonal imaginary parts. -/
theorem det_add_real_add_diagonal_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix n n ℝ) (y : n → ℂ) (δ : ℝ)
    (hre : (realPart A).IsSymm) (hB : B.IsSymm)
    (hδ : (imaginaryPart A - δ • (1 : Matrix n n ℝ)).PosDef)
    (hy : ∀ i, -δ < (y i).im) :
    (A + B.map Complex.ofRealHom + diagonal y).det ≠ 0 := by
  classical
  apply det_ne_zero_of_posDef_imaginaryPart
  · apply Matrix.IsSymm.ext
    intro i j
    have ha : (A j i).re = (A i j).re := hre.apply i j
    have hb : B j i = B i j := hB.apply i j
    simp only [realPart, Matrix.map_apply, Matrix.add_apply, Complex.add_re,
      ]
    rw [ha, hb]
    by_cases hij : i = j
    · subst j
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [diagonal, hij, hji]
  · let d : n → ℝ := fun i => δ + (y i).im
    have hd : ∀ i, 0 < d i := by
      intro i
      dsimp [d]
      linarith [hy i]
    have hdiag : (diagonal d).PosDef := Matrix.PosDef.diagonal hd
    have heq : imaginaryPart (A + B.map Complex.ofRealHom + diagonal y) =
        (imaginaryPart A - δ • (1 : Matrix n n ℝ)) + diagonal d := by
      funext i j
      by_cases hij : i = j
      · subst j
        simp [imaginaryPart, d]; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [imaginaryPart, d, hij]
    rw [heq]
    exact hδ.add hdiag

end ForestCorrelations.Stability.ImaginaryDeterminant
