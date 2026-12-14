module

public import ForestCorrelations.Model
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The graph-independent scalar argument for edge correlations

This file isolates the real calculations in the proof of Theorem 1.2 and
in the last step of Proposition 4.1.  No graph or forest definitions are used
in the proofs below.
-/

@[expose] public section

namespace ForestCorrelations.Edge.Scalar

open Set

/-- The cubic whose unique positive zero-after-subtracting-one is used in
Theorem 1.2. -/
noncomputable def rootPoly (x : ℝ) : ℝ := 53 * x + 13 * x ^ 2 + 7 * x ^ 3

noncomputable def rootLower : ℝ := 187805362 / 10000000000

noncomputable def rootUpper : ℝ := 187805363 / 10000000000

/-- A positive root exists in the sharp decimal bracket. -/
theorem positiveRoot_exists_bracketed :
    ∃ x : ℝ, PositiveRoot x ∧ rootLower < x ∧ x < rootUpper := by
  have hcont : Continuous rootPoly := by
    unfold rootPoly
    fun_prop
  have hmem : (1 : ℝ) ∈ Icc (rootPoly rootLower) (rootPoly rootUpper) := by
    constructor <;> norm_num [rootPoly, rootLower, rootUpper]
  obtain ⟨x, hx, hfx⟩ :=
    intermediate_value_Icc (by norm_num [rootLower, rootUpper]) hcont.continuousOn hmem
  have hlo : rootLower < x := by
    by_contra! h
    have heq : x = rootLower := le_antisymm h hx.1
    subst x
    norm_num [rootPoly, rootLower] at hfx
  have hhi : x < rootUpper := by
    by_contra! h
    have heq : x = rootUpper := le_antisymm hx.2 h
    subst x
    norm_num [rootPoly, rootUpper] at hfx
  have hxpos : 0 < x := by
    have : 0 < rootLower := by norm_num [rootLower]
    linarith
  refine ⟨x, ⟨hxpos, ?_⟩, hlo, hhi⟩
  simpa [rootPoly] using hfx

/-- On positive reals the defining cubic is strictly increasing.  This
elementary factorization avoids any differentiability argument. -/
private theorem rootPoly_strictMono_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x < y) : rootPoly x < rootPoly y := by
  have hpos : 0 < 53 + 13 * (x + y) + 7 * (x ^ 2 + x * y + y ^ 2) := by
    positivity
  have hprod := mul_pos (sub_pos.mpr hxy) hpos
  unfold rootPoly
  nlinarith

/-- The equation in `PositiveRoot` has at most one positive solution. -/
theorem positiveRoot_unique {x y : ℝ} (hx : PositiveRoot x) (hy : PositiveRoot y) :
    x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hlt := rootPoly_strictMono_of_pos hx.1 hy.1 hxy
    unfold rootPoly at hlt
    rw [hx.2, hy.2] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  · have hlt := rootPoly_strictMono_of_pos hy.1 hx.1 hyx
    unfold rootPoly at hlt
    rw [hx.2, hy.2] at hlt
    exact lt_irrefl (1 : ℝ) hlt

/-- Every positive root is below `1 / 53`. -/
theorem positiveRoot_lt_inv_53 {x : ℝ} (hx : PositiveRoot x) : x < 1 / 53 := by
  have hsq : 0 < x ^ 2 := sq_pos_of_pos hx.1
  have hcube : 0 < x ^ 3 := pow_pos hx.1 3
  nlinarith [hx.2]

/-- The root, its uniqueness, and all the exact rational brackets in
`EdgeBound`, with no graph-theoretic assertion attached. -/
theorem edgeBound_real_part :
    ∃ ε : ℝ, PositiveRoot ε ∧ (∀ t, PositiveRoot t → t = ε) ∧
      10187805362 / 10000000000 < 1 + ε ∧
      1 + ε < 10187805363 / 10000000000 ∧
      1 + ε < 1018781 / 1000000 ∧
      (1018781 : ℝ) / 1000000 < 54 / 53 := by
  obtain ⟨x, hx, hlo, hhi⟩ := positiveRoot_exists_bracketed
  refine ⟨x, hx, fun _ ht => positiveRoot_unique ht hx, ?_, ?_, ?_,
    by norm_num⟩
  · dsimp [rootLower] at hlo
    norm_num at hlo ⊢
    linarith
  · dsimp [rootUpper] at hhi
    norm_num at hhi ⊢
    linarith
  · dsimp [rootUpper] at hhi
    norm_num at hhi ⊢
    linarith

/-- The loss from Proposition 4.1. -/
noncomputable def scalarLoss (u : ℝ) : ℝ := (u - 1) / (4 * u * (u ^ 2 + u + 1))

/-- The double root in the sharp scalar comparison. -/
noncomputable def optimalR (ε : ℝ) : ℝ := (5 + 3 * ε) / (3 - 5 * ε)

/-- At the defining root, the comparison's double root lies in `(1, 2)`. -/
theorem optimalR_mem_Ioo {ε : ℝ} (hε : PositiveRoot ε) :
    optimalR ε ∈ Ioo (1 : ℝ) 2 := by
  have h53 := positiveRoot_lt_inv_53 hε
  have hden : 0 < 3 - 5 * ε := by nlinarith [hε.1]
  rw [optimalR, mem_Ioo]
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [hε.1]
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- The exact factorization in the proof of Theorem 1.2. -/
theorem cubic_factorization {ε : ℝ} (hε : PositiveRoot ε) (u : ℝ) :
    4 * ε * u * (u ^ 2 + u + 1) - (1 + ε) * (u - 1) =
      4 * ε * (u - optimalR ε) ^ 2 * (u + 2 * optimalR ε + 1) := by
  have h53 := positiveRoot_lt_inv_53 hε
  have hden : 3 - 5 * ε ≠ 0 := by nlinarith [hε.1]
  have hden' : 3 - ε * 5 ≠ 0 := by nlinarith [hε.1]
  unfold optimalR
  field_simp [hden, hden']
  linear_combination ((-45 * u - 23) * ε + 27 * u - 27) * hε.2

/-- Nonnegativity of the cleared-denominator cubic for every `u ≥ 1`. -/
theorem cubic_nonneg {ε : ℝ} (hε : PositiveRoot ε) {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 4 * ε * u * (u ^ 2 + u + 1) - (1 + ε) * (u - 1) := by
  rw [cubic_factorization hε]
  have hr := (optimalR_mem_Ioo hε).1
  have heps : 0 < ε := hε.1
  have htail : 0 ≤ u + 2 * optimalR ε + 1 := by linarith
  exact mul_nonneg (by positivity) htail

/-- The sharp scalar comparison. -/
theorem scalarLoss_le {ε : ℝ} (hε : PositiveRoot ε) {u : ℝ} (hu : 1 ≤ u) :
    scalarLoss u ≤ ε / (1 + ε) := by
  have hu0 : 0 < u := by linarith
  have hsum : 0 < u ^ 2 + u + 1 := by positivity
  have hden : 0 < 4 * u * (u ^ 2 + u + 1) := by positivity
  have heps : 0 < 1 + ε := by linarith [hε.1]
  rw [scalarLoss, div_le_div_iff₀ hden heps]
  have hcubic := cubic_nonneg hε hu
  nlinarith

/-- Equality in the scalar comparison occurs at `optimalR ε`. -/
theorem scalarLoss_optimalR {ε : ℝ} (hε : PositiveRoot ε) :
    scalarLoss (optimalR ε) = ε / (1 + ε) := by
  have hr := optimalR_mem_Ioo hε
  have hr0 : 0 < optimalR ε := by linarith [hr.1]
  have hsum : 0 < optimalR ε ^ 2 + optimalR ε + 1 := by positivity
  have hden : 0 < 4 * optimalR ε *
      (optimalR ε ^ 2 + optimalR ε + 1) := by positivity
  have heps : 0 < 1 + ε := by linarith [hε.1]
  rw [scalarLoss]
  field_simp [hr0.ne', hsum.ne', hden.ne', heps.ne']
  have hfactor := cubic_factorization hε (optimalR ε)
  nlinarith

/-- The scalar loss has the advertised global maximum on `[1, ∞)`. -/
theorem isGreatest_scalarLoss {ε : ℝ} (hε : PositiveRoot ε) :
    IsGreatest (scalarLoss '' Ici (1 : ℝ)) (ε / (1 + ε)) := by
  constructor
  · exact ⟨optimalR ε, (optimalR_mem_Ioo hε).1.le, scalarLoss_optimalR hε⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact scalarLoss_le hε hu

/-- Clearing the local loss estimate gives the global factor `1 + ε`. -/
theorem global_factor_of_local {ε n A B u : ℝ} (hε : PositiveRoot ε)
    (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hu : 1 ≤ u)
    (hlocal : 1 - A * B / (n * u) ≤ scalarLoss u) :
    n * u / (A * B) ≤ 1 + ε := by
  have hu0 : 0 < u := by linarith
  have hX : 0 < n * u := mul_pos hn hu0
  have hY : 0 < A * B := mul_pos hA hB
  have heps : 0 < 1 + ε := by linarith [hε.1]
  have h := hlocal.trans (scalarLoss_le hε hu)
  have hleft : 1 - A * B / (n * u) = (n * u - A * B) / (n * u) := by
    field_simp [hX.ne']
  rw [hleft] at h
  have hcross := (div_le_div_iff₀ hX heps).1 h
  rw [div_le_iff₀ hY]
  nlinarith

/-- The first exact transfer identity in equation (4.2). -/
theorem transfer_ratio_identity (n A B u a b : ℝ)
    (hleft : A + u * b ≠ 0) (hright : B + u * a ≠ 0) :
    u * (n + A * a + B * b + u * a * b) /
        ((A + u * b) * (B + u * a)) =
      1 + (n * u - A * B) / ((A + u * b) * (B + u * a)) := by
  field_simp [hleft, hright]
  ring

private theorem transfer_denominator_lower {A B u a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A * B ≤ (A + u * b) * (B + u * a) := by
  have hu0 : 0 ≤ u := by linarith
  nlinarith [mul_nonneg (mul_nonneg hA.le hu0) ha,
    mul_nonneg (mul_nonneg hB.le hu0) hb,
    mul_nonneg (mul_nonneg hu0 hu0) (mul_nonneg ha hb)]

/-- The second transfer estimate in equation (4.2). -/
theorem transfer_ratio_le_max {n A B u a b : ℝ}
    (_hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hu : 1 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u * (n + A * a + B * b + u * a * b) /
        ((A + u * b) * (B + u * a)) ≤
      max 1 (n * u / (A * B)) := by
  have hu0 : 0 < u := by linarith
  have hleft : 0 < A + u * b := by positivity
  have hright : 0 < B + u * a := by positivity
  have hden : 0 < (A + u * b) * (B + u * a) := mul_pos hleft hright
  have hY : 0 < A * B := mul_pos hA hB
  have hlower := transfer_denominator_lower hA hB hu ha hb
  rw [transfer_ratio_identity n A B u a b hleft.ne' hright.ne']
  by_cases h : n * u ≤ A * B
  · have hratio : n * u / (A * B) ≤ 1 := (div_le_one hY).2 h
    rw [max_eq_left hratio]
    have hnonpos : (n * u - A * B) / ((A + u * b) * (B + u * a)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le
    linarith
  · have hYX : A * B ≤ n * u := le_of_not_ge h
    have hratio : 1 ≤ n * u / (A * B) := (le_div_iff₀ hY).2 (by simpa using hYX)
    rw [max_eq_right hratio]
    have hdiff : 0 ≤ n * u - A * B := sub_nonneg.mpr hYX
    have hdiv := div_le_div_of_nonneg_left hdiff hY hlower
    have hid : 1 + (n * u - A * B) / (A * B) = n * u / (A * B) := by
      field_simp [hY.ne']
      ring
    linarith

/-- Combine Proposition 4.1, the scalar optimum and the transfer estimate. -/
theorem transfer_ratio_le_one_add {ε n A B u a b : ℝ} (hε : PositiveRoot ε)
    (_hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hu : 1 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlocal : 1 - A * B / (n * u) ≤ scalarLoss u) :
    u * (n + A * a + B * b + u * a * b) /
        ((A + u * b) * (B + u * a)) ≤ 1 + ε := by
  have htransfer := transfer_ratio_le_max _hn hA hB hu ha hb
  have hg := global_factor_of_local hε _hn hA hB hu hlocal
  have heps : 0 ≤ ε := hε.1.le
  exact htransfer.trans (max_le (by linarith) hg)

/-- The final algebraic identity in the proof of Proposition 4.1, after
substituting `t = B - u * z - E`. -/
theorem certificate_algebra (n A B u t z E : ℝ)
    (ht : t = B - u * z - E) :
    4 * A * (u ^ 2 * B + (u + 1) * (t + u * z)) -
        n * (2 * u + 1) * (2 * u ^ 2 + u + 1) =
      n * (u - 1) - 4 * (u ^ 2 + u + 1) * (n * u - A * B) -
        4 * (u + 1) * A * E := by
  rw [ht]
  ring

/-- Dropping the nonpositive excess term and clearing denominators yields
Proposition 4.1's local scalar bound. -/
theorem local_bound_of_certificate {n A B u E : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hE : 0 ≤ E) (hu : 1 ≤ u)
    (hcert : 0 ≤ n * (u - 1) - 4 * (u ^ 2 + u + 1) * (n * u - A * B) -
      4 * (u + 1) * A * E) :
    1 - A * B / (n * u) ≤ scalarLoss u := by
  have hu0 : 0 < u := by linarith
  have hsum : 0 < u ^ 2 + u + 1 := by positivity
  have hX : 0 < n * u := mul_pos hn hu0
  have hden : 0 < 4 * u * (u ^ 2 + u + 1) := by positivity
  have hdrop : 0 ≤ 4 * (u + 1) * A * E := by positivity
  have hpoly : 4 * (u ^ 2 + u + 1) * (n * u - A * B) ≤ n * (u - 1) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hpoly hu0.le
  have hleft : 1 - A * B / (n * u) = (n * u - A * B) / (n * u) := by
    field_simp [hX.ne']
  rw [scalarLoss, hleft, div_le_div_iff₀ hX hden]
  nlinarith

end ForestCorrelations.Edge.Scalar
