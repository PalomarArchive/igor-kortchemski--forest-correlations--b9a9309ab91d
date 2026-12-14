module

public import ForestCorrelations.Edge.Sectors
public import ForestCorrelations.Forest.Orientation
public import ForestCorrelations.Kernel.LoadChange
public import ForestCorrelations.Matrix.PolyStability
import Mathlib.Tactic.Ring

public section

open scoped Classical
open Matrix

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]
variable (G : Network V E)

omit [Fintype E] in
private theorem forestPolynomial_weightsOn_congr (L : Finset E)
    {w z : E → ℝ} (h : ∀ e ∈ L, w e = z e) (A : Matrix V V ℝ) :
    forestPolynomial G L w A = forestPolynomial G L z A := by
  classical
  unfold forestPolynomial
  apply Finset.sum_congr rfl
  intro F hF
  congr 1
  exact Finset.prod_congr rfl fun e he =>
    h e ((Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) he)

omit [Fintype V] [Fintype E] in
private theorem diagonal_spokeDirection (e : E) :
    Matrix.diagonal (spokeDirection G e) =
      Matrix.vecMulVec (spokeDirection G e) (spokeDirection G e) := by
  ext j k
  by_cases hjk : j = k
  · subst k
    by_cases hj : j = G.dst e <;> simp [Matrix.vecMulVec, spokeDirection, hj]
  · by_cases hj : j = G.dst e
    · subst j
      simp [Matrix.diagonal, Matrix.vecMulVec, spokeDirection, hjk, Ne.symm hjk]
    · simp [Matrix.diagonal, Matrix.vecMulVec, spokeDirection, hjk, hj]

/-- Two edges incident to a common outward root have nonpositive covariance
under the weighted spanning forest law. -/
theorem edge_negative_of_outward {e f : E} (hef : e ≠ f) {root : V}
    (he : G.src e = root) (hf : G.src f = root)
    (horiented : ∀ g, G.dst g ≠ root) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  classical
  apply edge_negative_of_sector_sign G w hef hw
  let L : Finset E := Finset.univ.filter (fun g => G.src g ≠ root)
  let T : Finset E := Finset.univ.filter (fun g => G.src g = root)
  have hL : ∀ g ∈ L, G.src g ≠ root ∧ G.dst g ≠ root :=
    fun g hg => ⟨(Finset.mem_filter.mp hg).2, horiented g⟩
  have hT : ∀ g ∈ T, G.src g = root := fun g hg => (Finset.mem_filter.mp hg).2
  have heT : e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hfT : f ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  have hcover : L ∪ T = Finset.univ := by
    ext g
    by_cases h : G.src g = root <;> simp [L, T, h]
  let weights := fun s t : ℝ => Function.update (Function.update w e s) f t
  let m := spokeVertexLoad G T (weights 0 0)
  let X := spokeDirection G e
  let Y := spokeDirection G f
  let p := forestPolynomial G L w
  have hmass (s t : ℝ) :
      mass G (weights s t) (fun _ => True) =
        p (diagonal m + s • vecMulVec X X + t • vecMulVec Y Y) := by
    have hloads (s t : ℝ) :
        spokeVertexLoad G T (weights s t) = m + s • X + t • Y := by
      have heq : weights s t = Function.update (Function.update (weights 0 0) e s) f t := by
        funext g
        by_cases hfg : g = f
        · subst g
          simp [weights]
        · by_cases heg : g = e
          · subst g
            simp [weights, Function.update_of_ne hef]
          · simp [weights, Function.update_of_ne heg, Function.update_of_ne hfg]
      rw [heq, spokeVertexLoad_update G T _ hfT, spokeVertexLoad_update G T _ heT]
      simp [weights, m, X, Y, Function.update_of_ne hef, Function.update_of_ne (Ne.symm hef)]
    have heq : ∀ g ∈ L, weights s t g = w g := by
      intro g hg
      have hne : g ≠ e := fun h => (hL g hg).1 (h.symm ▸ he)
      have hnf : g ≠ f := fun h => (hL g hg).1 (h.symm ▸ hf)
      simp [weights, Function.update_of_ne hne, Function.update_of_ne hnf]
    rw [← massOn_univ, ← hcover, massOn_union_spokes G hL hT]
    have hdiam := forestPolynomial_diagonal G L (weights s t) (spokeVertexLoad G T (weights s t))
    simp only [componentLoad_spokeVertexLoad] at hdiam
    rw [← hdiam, forestPolynomial_weightsOn_congr G L heq, hloads]
    change forestPolynomial G L w (diagonal (m + s • X + t • Y)) =
      forestPolynomial G L w (diagonal m + s • vecMulVec X X + t • vecMulVec Y Y)
    rw [show vecMulVec X X = diagonal X from (diagonal_spokeDirection G e).symm,
      show vecMulVec Y Y = diagonal Y from (diagonal_spokeDirection G f).symm]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  let unit := weights 1 1
  let n := mass G unit (fun F => e ∉ F ∧ f ∉ F)
  let A := mass G unit (fun F => e ∈ F ∧ f ∉ F)
  let B := mass G unit (fun F => e ∉ F ∧ f ∈ F)
  let U := mass G unit (fun F => e ∈ F ∧ f ∈ F)
  have hpoly (s t : ℝ) :
      p (diagonal m + s • vecMulVec X X + t • vecMulVec Y Y) =
        n + s * A + t * B + s * t * U :=
    (hmass s t).symm.trans (two_label_partition_function G w hef s t)
  have hRay := forestPolynomial_Rayleigh G L w (fun g _ => hw g) (diagonal m)
    (Matrix.isSymm_diagonal m) X Y
  change (p (diagonal m + vecMulVec X X) - p (diagonal m)) *
    (p (diagonal m + vecMulVec Y Y) - p (diagonal m)) ≥
    p (diagonal m) * (p (diagonal m + vecMulVec X X + vecMulVec Y Y) -
      p (diagonal m + vecMulVec X X) - p (diagonal m + vecMulVec Y Y) + p (diagonal m)) at hRay
  have h00 := hpoly 0 0
  have h10 := hpoly 1 0
  have h01 := hpoly 0 1
  have h11 := hpoly 1 1
  simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul, mul_zero] at h00 h10 h01 h11
  rw [h11, h10, h01, h00] at hRay
  change n * U ≤ A * B
  ring_nf at hRay ⊢
  exact hRay

/-- Distinct labels sharing an endpoint have nonpositive covariance. -/
theorem edge_negative_of_incident {e f : E} (hef : e ≠ f) {root : V}
    (he : G.src e = root ∨ G.dst e = root) (hf : G.src f = root ∨ G.dst f = root)
    (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  simpa only [prob_orientAt] using edge_negative_of_outward (orientAt G root) hef
    (orientAt_src_of_incident G he) (orientAt_src_of_incident G hf) (orientAt_dst_ne G root) w hw

end ForestCorrelations
