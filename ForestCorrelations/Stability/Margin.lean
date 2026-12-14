module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

public section

open Matrix Unitary

namespace ForestCorrelations.Stability

/-- In a finite dimension, a positive definite real matrix has a positive
margin against subtraction of a scalar diagonal. -/
theorem exists_posDef_diagonal_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ (A - δ • (1 : Matrix ι ι ℝ)).PosDef := by
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  have hlower : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ < ev i := by
    by_cases nonempty : Nonempty ι
    · let _ := nonempty
      obtain ⟨j, hj⟩ := Finite.exists_min ev
      have hjpos : 0 < ev j := hA.eigenvalues_pos j
      refine ⟨ev j / 2, by linarith, fun i => ?_⟩
      linarith [hj i]
    · exact ⟨1, zero_lt_one, fun i => (nonempty ⟨i⟩).elim⟩
  obtain ⟨δ, hδ, hlt⟩ := hlower
  refine ⟨δ, hδ, ?_⟩
  let U := hA.isHermitian.eigenvectorUnitary
  let C := conjStarAlgAut ℝ _ U
  have hspectral : A = C (diagonal ev) := by
    simpa [C, U, ev, Function.comp_def] using hA.isHermitian.spectral_theorem
  have hscalar : δ • (1 : Matrix ι ι ℝ) = diagonal (fun _ => δ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hmap : C (δ • (1 : Matrix ι ι ℝ)) = δ • (1 : Matrix ι ι ℝ) := by
    rw [map_smul, map_one]
  have hshift : A - δ • (1 : Matrix ι ι ℝ) = C (diagonal (fun i => ev i - δ)) := by
    rw [hspectral, ← hmap, ← map_sub C, hscalar, ← diagonal_sub]
  rw [hshift]
  have hD : (diagonal (fun i => ev i - δ)).PosDef := PosDef.diagonal fun i => sub_pos.mpr (hlt i)
  simpa [C, conjStarAlgAut_apply, ← coe_star] using
    (isUnit_coe.posDef_star_right_conjugate_iff (x := diagonal fun i => ev i - δ)).mpr hD

end ForestCorrelations.Stability
