module

public import ForestCorrelations.Kernel.Derivatives
public import ForestCorrelations.Kernel.Choices.Terminals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
variable (G : Network V E)

theorem forestKernel_symm (L : Finset E) (w : E → ℝ) (m : V → ℝ) (x y : V) :
    forestKernel G L w m x y = forestKernel G L w m y x := by
  classical
  unfold forestKernel
  congr 1
  unfold S
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : Conn G F x y
  · have hc := (componentOf_eq_iff G F).mpr h
    simp [h, conn_symm G h, componentProductWithout, hc]
  · have h' : ¬ Conn G F y x := fun hyx => h (conn_symm G hyx)
    simp [h, h']

omit [Fintype V] in
private theorem hasDerivAt_update_apply (m : V → ℝ) (u j : V) :
    HasDerivAt (fun t : ℝ => Function.update m u t j) (if j = u then 1 else 0) (m u) := by
  by_cases hj : j = u
  · subst j
    simpa only [Function.update_self, ite_true] using hasDerivAt_id' (m u)
  · simpa only [Function.update_of_ne hj, ite_eq_right hj] using
      hasDerivAt_const (m u) (m j)

/-- Differentiating the normalized kernel row identity gives the column
needed for the terminal spoke derivative. -/
theorem forestKernel_eq_response_mul_add_diag (L : Finset E) (w : E → ℝ) (m : V → ℝ)
    (u x : V) (hρ : rho G L w m ≠ 0) :
    forestKernel G L w m x u =
      (∑ j, kernelResponse G L w m u x j * m j) + kernelResponse G L w m u x x := by
  classical
  let M := forestKernel G L w m
  let K := kernelResponse G L w m u
  let F := fun t : ℝ =>
    (∑ j, forestKernel G L w (Function.update m u t) x j * Function.update m u t j) +
      forestKernel G L w (Function.update m u t) x x
  have hterm (j : V) : HasDerivAt
      (fun t : ℝ => forestKernel G L w (Function.update m u t) x j * Function.update m u t j)
      ((-K x j) * m j + M x j * (if j = u then 1 else 0)) (m u) := by
    have h := (hasDerivAt_forestKernel_update G L w m u x j hρ).mul (hasDerivAt_update_apply m u j)
    apply h.congr_deriv
    rw [Function.update_eq_self]
  have hsum : HasDerivAt F
      ((∑ j, ((-K x j) * m j + M x j * (if j = u then 1 else 0))) + -K x x) (m u) :=
    (HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset V)) => hterm j)).add
      (hasDerivAt_forestKernel_update G L w m u x x hρ)
  have hρ' : rho G L w (Function.update m u (m u)) ≠ 0 := by
    simpa only [Function.update_eq_self] using hρ
  have hpoint := (hasDerivAt_rho_update G L w m u).continuousAt.eventually_ne hρ'
  have hconst : F =ᶠ[nhds (m u)] fun _ => 1 := by
    filter_upwards [hpoint] with t ht
    exact sum_normalized_S_mul_add_diag_eq_one G L w (Function.update m u t) x ht
  have hzero := hsum.unique ((hasDerivAt_const (m u) (1 : ℝ)).congr_of_eventuallyEq hconst)
  simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hzero
  change M x u = (∑ j, K x j * m j) + K x x
  linarith

end ForestCorrelations
