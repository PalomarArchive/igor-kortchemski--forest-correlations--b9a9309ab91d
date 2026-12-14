module

public import ForestCorrelations.Kernel.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
variable (G : Network V E)

/-- In the numerator derivative, a component factor is omitted for each
of the marked vertices. If they belong to the same component, there is no
factor to differentiate at the second vertex. -/
def numeratorSlope (L : Finset E) (w : E → ℝ) (m : V → ℝ) (u x y : V) : ℝ :=
  ∑ F ∈ L.powerset.filter (IsForest G),
    if Conn G F x y ∧ componentOf G F u ≠ componentOf G F x then
      (∏ e ∈ F, w e) *
        ∏ C ∈ ((Finset.univ : Finset (Component G F)).erase (componentOf G F x)).erase
            (componentOf G F u), (1 + componentLoad G F m C)
    else 0

private theorem componentProduct_update (F : Finset E) (m : V → ℝ) (u : V) (t : ℝ)
    (I : Finset (Component G F)) :
    (∏ C ∈ I, (1 + componentLoad G F (Function.update m u t) C)) =
      (∏ C ∈ I, (1 + componentLoad G F m C)) + (t - m u) *
        (if componentOf G F u ∈ I then
          ∏ C ∈ I.erase (componentOf G F u), (1 + componentLoad G F m C)
        else 0) := by
  classical
  let Cu := componentOf G F u
  have hop (J : Finset (Component G F)) (h : Cu ∉ J) :
      (∏ C ∈ J, (1 + componentLoad G F (Function.update m u t) C)) =
        ∏ C ∈ J, (1 + componentLoad G F m C) := by
    apply Finset.prod_congr rfl
    intro C hC
    apply congrArg (1 + ·)
    apply componentLoad_update_of_ne G F m u t
    intro hEq
    apply h
    change componentOf G F u ∈ J
    simpa only [hEq] using hC
  by_cases hu : Cu ∈ I
  · rw [← Finset.mul_prod_erase I (fun C => 1 + componentLoad G F (Function.update m u t) C) hu,
        ← Finset.mul_prod_erase I (fun C => 1 + componentLoad G F m C) hu,
        hop _ (Finset.notMem_erase _ _)]
    simp only [Cu, componentLoad_update_same, ite_eq_left hu]
    ring
  · rw [hop I hu]
    simp only [Cu, ite_eq_right hu, mul_zero, add_zero]

theorem S_update_affine (L : Finset E) (w : E → ℝ) (m : V → ℝ) (u x y : V) (t : ℝ) :
    S G L w (Function.update m u t) x y =
      S G L w m x y + (t - m u) * numeratorSlope G L w m u x y := by
  classical
  unfold S numeratorSlope
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hxy : Conn G F x y
  · simp only [hxy, true_and, ite_true, componentProductWithout, componentProduct_update,
      Finset.mem_erase, Finset.mem_univ, and_true]
    split <;> ring
  · simp [hxy]

theorem hasDerivAt_S_update (L : Finset E) (w : E → ℝ) (m : V → ℝ) (u x y : V) :
    HasDerivAt (fun t : ℝ => S G L w (Function.update m u t) x y)
      (numeratorSlope G L w m u x y) (m u) := by
  have hlin : HasDerivAt (fun t : ℝ => t - m u) 1 (m u) :=
    (hasDerivAt_id' (m u)).sub_const (m u)
  have h := (hlin.mul_const (numeratorSlope G L w m u x y)).const_add (S G L w m x y)
  rw [one_mul] at h
  have heq : (fun t : ℝ => S G L w (Function.update m u t) x y) =
      fun t => S G L w m x y + (t - m u) * numeratorSlope G L w m u x y :=
    funext (S_update_affine G L w m u x y)
  rw [heq]
  exact h

/-- Entrywise negative derivative of the kernel under a change in one load. -/
def kernelResponse (L : Finset E) (w : E → ℝ) (m : V → ℝ) (u : V) :
    Matrix V V ℝ :=
  fun x y => (S G L w m x y * S G L w m u u - rho G L w m * numeratorSlope G L w m u x y) /
    (rho G L w m) ^ 2

theorem hasDerivAt_forestKernel_update (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u x y : V) (hρ : rho G L w m ≠ 0) :
    HasDerivAt (fun t : ℝ => forestKernel G L w (Function.update m u t) x y)
      (-kernelResponse G L w m u x y) (m u) := by
  have hρ' : rho G L w (Function.update m u (m u)) ≠ 0 := by
    simpa only [Function.update_eq_self] using hρ
  have h := (hasDerivAt_S_update G L w m u x y).div (hasDerivAt_rho_update G L w m u) hρ'
  simp only [Function.update_eq_self] at h
  have hcoef : (numeratorSlope G L w m u x y * rho G L w m -
      S G L w m x y * S G L w m u u) / (rho G L w m) ^ 2 =
      -kernelResponse G L w m u x y := by
    unfold kernelResponse
    rw [← neg_div]
    congr 1
    ring
  exact h.congr_deriv hcoef

theorem kernelResponse_row (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u v : V) (hρ : rho G L w m ≠ 0) :
    kernelResponse G L w m u u v =
      forestKernel G L w m u u * forestKernel G L w m u v := by
  have hs : numeratorSlope G L w m u u v = 0 := by simp [numeratorSlope]
  unfold kernelResponse forestKernel
  rw [hs]
  field_simp
  ring

end ForestCorrelations
