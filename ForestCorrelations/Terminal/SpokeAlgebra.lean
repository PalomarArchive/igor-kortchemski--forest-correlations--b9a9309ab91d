module

public import ForestCorrelations.Pilots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebra for restoring one terminal spoke

This file isolates the finite-update identities used in Section 5 of the
roadmap.  The sign hypotheses are stated for the exact two-by-two
determinant and its diagonal corrections, independently of the graph model.
-/

@[expose] public section

namespace ForestCorrelations

/-- The numerator of the three-terminal excess. -/
noncomputable def tripleSpokeExcess (d ab ac bc T : ℝ) : ℝ :=
  d * T - (ab * ac + ab * bc + ac * bc)

/-- The numerator of the two-pair excess. -/
noncomputable def twoPairSpokeExcess (d ab cd T : ℝ) : ℝ :=
  ab * cd - d * T

/-- The elementary symmetric quadratic form occurring in the triple update. -/
noncomputable def spokeE2 (ab ac bc : ℝ) : ℝ := ab * ac + ab * bc + ac * bc

/-- The slope of one normalized pair mass in an affine spoke update. -/
noncomputable def spokeDelta (d e w0 w1 : ℝ) : ℝ := w1 / e - w0 / d

/-- The common positive factor in both finite spoke updates. -/
noncomputable def spokeFactor (d e t : ℝ) : ℝ := t * d * e / (d + t * e)

/-- Row sums for the two `a`-spokes and the negative `bc` derivative turn
the triple correction into the displayed two-by-two determinant. -/
theorem spokeE2_rowSums (bb cc bc sb sc : ℝ) :
    spokeE2 (bb + sb + bc) (cc + sc + bc) (-bc) =
      (bb + sb) * (cc + sc) - bc * bc := by
  unfold spokeE2
  ring

/-- Adding a nonnegative diagonal to a nonnegative two-by-two determinant
preserves nonnegativity.  The two original diagonal entries are explicit
hypotheses; no nonnegativity of the off-diagonal entry is needed. -/
theorem det_two_add_diagonal_nonneg {bb cc bc sb sc : ℝ}
    (hbb : 0 ≤ bb) (hcc : 0 ≤ cc) (hsb : 0 ≤ sb) (hsc : 0 ≤ sc)
    (hdet : 0 ≤ bb * cc - bc * bc) :
    0 ≤ (bb + sb) * (cc + sc) - bc * bc := by
  nlinarith [mul_nonneg hbb hsc, mul_nonneg hsb hcc, mul_nonneg hsb hsc]

/-- A strictly positive original determinant stays strictly positive after
adding a nonnegative diagonal. -/
theorem det_two_add_diagonal_pos {bb cc bc sb sc : ℝ}
    (hbb : 0 ≤ bb) (hcc : 0 ≤ cc) (hsb : 0 ≤ sb) (hsc : 0 ≤ sc)
    (hdet : 0 < bb * cc - bc * bc) :
    0 < (bb + sb) * (cc + sc) - bc * bc := by
  nlinarith [mul_nonneg hbb hsc, mul_nonneg hsb hcc, mul_nonneg hsb hsc]

/-- Strictly positive added diagonal entries also force the corrected
determinant to be strictly positive when the original one is nonnegative. -/
theorem det_two_add_diagonal_pos_of_pos_corrections {bb cc bc sb sc : ℝ}
    (hbb : 0 ≤ bb) (hcc : 0 ≤ cc) (hsb : 0 < sb) (hsc : 0 < sc)
    (hdet : 0 ≤ bb * cc - bc * bc) :
    0 < (bb + sb) * (cc + sc) - bc * bc := by
  nlinarith [mul_nonneg hbb hsc.le, mul_nonneg hsb.le hcc, mul_pos hsb hsc]

/-- The determinant hypothesis gives the weak sign of the triple correction. -/
theorem spokeE2_rowSums_nonneg {bb cc bc sb sc : ℝ}
    (hbb : 0 ≤ bb) (hcc : 0 ≤ cc) (hsb : 0 ≤ sb) (hsc : 0 ≤ sc)
    (hdet : 0 ≤ bb * cc - bc * bc) :
    0 ≤ spokeE2 (bb + sb + bc) (cc + sc + bc) (-bc) := by
  rw [spokeE2_rowSums]
  exact det_two_add_diagonal_nonneg hbb hcc hsb hsc hdet

/-- A strictly positive original determinant gives the strict triple sign. -/
theorem spokeE2_rowSums_pos {bb cc bc sb sc : ℝ}
    (hbb : 0 ≤ bb) (hcc : 0 ≤ cc) (hsb : 0 ≤ sb) (hsc : 0 ≤ sc)
    (hdet : 0 < bb * cc - bc * bc) :
    0 < spokeE2 (bb + sb + bc) (cc + sc + bc) (-bc) := by
  rw [spokeE2_rowSums]
  exact det_two_add_diagonal_pos hbb hcc hsb hsc hdet

/-- Strictly positive added diagonal entries give the strict triple sign
without requiring the original determinant to be strict. -/
theorem spokeE2_rowSums_pos_of_pos_corrections {bb cc bc sb sc : ℝ}
    (hbb : 0 ≤ bb) (hcc : 0 ≤ cc) (hsb : 0 < sb) (hsc : 0 < sc)
    (hdet : 0 ≤ bb * cc - bc * bc) :
    0 < spokeE2 (bb + sb + bc) (cc + sc + bc) (-bc) := by
  rw [spokeE2_rowSums]
  exact det_two_add_diagonal_pos_of_pos_corrections hbb hcc hsb hsc hdet

/-- Exact finite update of the normalized three-terminal excess.  There is
one `product_over_affine` call for each of the three pair products. -/
theorem tripleSpokeExcess_update
    (d e t T0 T1 ab0 ac0 bc0 ab1 ac1 bc1 : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hs : d + t * e ≠ 0) :
    tripleSpokeExcess (d + t * e) (ab0 + t * ab1) (ac0 + t * ac1)
        (bc0 + t * bc1) (T0 + t * T1) / (d + t * e) =
      tripleSpokeExcess d ab0 ac0 bc0 T0 / d +
        t * (tripleSpokeExcess e ab1 ac1 bc1 T1 / e) +
        spokeFactor d e t *
          spokeE2 (spokeDelta d e ab0 ab1) (spokeDelta d e ac0 ac1)
            (spokeDelta d e bc0 bc1) := by
  have hab := product_over_affine d e t ab0 ac0 ab1 ac1 hd he hs
  have hac := product_over_affine d e t ab0 bc0 ab1 bc1 hd he hs
  have hbc := product_over_affine d e t ac0 bc0 ac1 bc1 hd he hs
  unfold tripleSpokeExcess spokeFactor spokeE2 spokeDelta
  rw [sub_div, add_div, add_div, mul_div_cancel_left₀ _ hs, hab, hac, hbc]
  field_simp
  ring

/-- Exact finite update of the normalized two-pair excess, again using the
checked scalar product identity. -/
theorem twoPairSpokeExcess_update
    (d e t T0 T1 ab0 cd0 ab1 cd1 : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hs : d + t * e ≠ 0) :
    twoPairSpokeExcess (d + t * e) (ab0 + t * ab1) (cd0 + t * cd1)
        (T0 + t * T1) / (d + t * e) =
      twoPairSpokeExcess d ab0 cd0 T0 / d +
        t * (twoPairSpokeExcess e ab1 cd1 T1 / e) -
        spokeFactor d e t * spokeDelta d e ab0 ab1 * spokeDelta d e cd0 cd1 := by
  have habcd := product_over_affine d e t ab0 cd0 ab1 cd1 hd he hs
  unfold twoPairSpokeExcess spokeFactor spokeDelta
  rw [sub_div, mul_div_cancel_left₀ _ hs, habcd]
  field_simp
  ring

/-- Abstract weak inequality for a triple spoke update.  The correction can
be supplied by `spokeE2_rowSums_nonneg`. -/
theorem tripleSpokeExcess_update_nonneg
    {d e t T0 T1 ab0 ac0 bc0 ab1 ac1 bc1 : ℝ}
    (hd : 0 < d) (he : 0 < e) (ht : 0 ≤ t)
    (h0 : 0 ≤ tripleSpokeExcess d ab0 ac0 bc0 T0 / d)
    (h1 : 0 ≤ tripleSpokeExcess e ab1 ac1 bc1 T1 / e)
    (hcorr : 0 ≤ spokeE2 (spokeDelta d e ab0 ab1) (spokeDelta d e ac0 ac1)
      (spokeDelta d e bc0 bc1)) :
    0 ≤ tripleSpokeExcess (d + t * e) (ab0 + t * ab1) (ac0 + t * ac1)
      (bc0 + t * bc1) (T0 + t * T1) / (d + t * e) := by
  have hs : 0 < d + t * e := by positivity
  rw [tripleSpokeExcess_update d e t T0 T1 ab0 ac0 bc0 ab1 ac1 bc1
    hd.ne' he.ne' hs.ne']
  have hfactor : 0 ≤ spokeFactor d e t := by
    unfold spokeFactor
    positivity
  exact add_nonneg (add_nonneg h0 (mul_nonneg ht h1)) (mul_nonneg hfactor hcorr)

/-- Abstract strict inequality for a triple spoke update with a strictly
positive determinant correction. -/
theorem tripleSpokeExcess_update_pos
    {d e t T0 T1 ab0 ac0 bc0 ab1 ac1 bc1 : ℝ}
    (hd : 0 < d) (he : 0 < e) (ht : 0 < t)
    (h0 : 0 ≤ tripleSpokeExcess d ab0 ac0 bc0 T0 / d)
    (h1 : 0 ≤ tripleSpokeExcess e ab1 ac1 bc1 T1 / e)
    (hcorr : 0 < spokeE2 (spokeDelta d e ab0 ab1) (spokeDelta d e ac0 ac1)
      (spokeDelta d e bc0 bc1)) :
    0 < tripleSpokeExcess (d + t * e) (ab0 + t * ab1) (ac0 + t * ac1)
      (bc0 + t * bc1) (T0 + t * T1) / (d + t * e) := by
  have hs : 0 < d + t * e := by positivity
  rw [tripleSpokeExcess_update d e t T0 T1 ab0 ac0 bc0 ab1 ac1 bc1
    hd.ne' he.ne' hs.ne']
  have hfactor : 0 < spokeFactor d e t := by
    unfold spokeFactor
    positivity
  have hchange : 0 < spokeFactor d e t *
      spokeE2 (spokeDelta d e ab0 ab1) (spokeDelta d e ac0 ac1)
        (spokeDelta d e bc0 bc1) := mul_pos hfactor hcorr
  nlinarith

/-- The two-pair sign argument: a nonnegative `ab` delta and a delta of the
form `-qcd`, with `qcd` nonnegative, have nonpositive product. -/
theorem twoPairSpokeDelta_product_nonpos {ab qcd cd : ℝ}
    (hab : 0 ≤ ab) (hqcd : 0 ≤ qcd) (hcd : cd = -qcd) : ab * cd ≤ 0 := by
  subst cd
  exact mul_nonpos_of_nonneg_of_nonpos hab (neg_nonpos.mpr hqcd)

/-- Strict form of the two-pair sign argument. -/
theorem twoPairSpokeDelta_product_neg {ab qcd cd : ℝ}
    (hab : 0 < ab) (hqcd : 0 < qcd) (hcd : cd = -qcd) : ab * cd < 0 := by
  subst cd
  exact mul_neg_of_pos_of_neg hab (neg_neg_of_pos hqcd)

/-- Abstract weak inequality for a two-pair spoke update. -/
theorem twoPairSpokeExcess_update_nonneg
    {d e t T0 T1 ab0 cd0 ab1 cd1 : ℝ}
    (hd : 0 < d) (he : 0 < e) (ht : 0 ≤ t)
    (h0 : 0 ≤ twoPairSpokeExcess d ab0 cd0 T0 / d)
    (h1 : 0 ≤ twoPairSpokeExcess e ab1 cd1 T1 / e)
    (hcorr : spokeDelta d e ab0 ab1 * spokeDelta d e cd0 cd1 ≤ 0) :
    0 ≤ twoPairSpokeExcess (d + t * e) (ab0 + t * ab1) (cd0 + t * cd1)
      (T0 + t * T1) / (d + t * e) := by
  have hs : 0 < d + t * e := by positivity
  rw [twoPairSpokeExcess_update d e t T0 T1 ab0 cd0 ab1 cd1
    hd.ne' he.ne' hs.ne']
  have hfactor : 0 ≤ spokeFactor d e t := by
    unfold spokeFactor
    positivity
  have hchange : 0 ≤ -(spokeFactor d e t * spokeDelta d e ab0 ab1 *
      spokeDelta d e cd0 cd1) := by
    nlinarith [mul_nonneg hfactor (neg_nonneg.mpr hcorr)]
  nlinarith

/-- Abstract strict inequality for a two-pair spoke update. -/
theorem twoPairSpokeExcess_update_pos
    {d e t T0 T1 ab0 cd0 ab1 cd1 : ℝ}
    (hd : 0 < d) (he : 0 < e) (ht : 0 < t)
    (h0 : 0 ≤ twoPairSpokeExcess d ab0 cd0 T0 / d)
    (h1 : 0 ≤ twoPairSpokeExcess e ab1 cd1 T1 / e)
    (hcorr : spokeDelta d e ab0 ab1 * spokeDelta d e cd0 cd1 < 0) :
    0 < twoPairSpokeExcess (d + t * e) (ab0 + t * ab1) (cd0 + t * cd1)
      (T0 + t * T1) / (d + t * e) := by
  have hs : 0 < d + t * e := by positivity
  rw [twoPairSpokeExcess_update d e t T0 T1 ab0 cd0 ab1 cd1
    hd.ne' he.ne' hs.ne']
  have hfactor : 0 < spokeFactor d e t := by
    unfold spokeFactor
    positivity
  have hchange : 0 < -(spokeFactor d e t * spokeDelta d e ab0 ab1 *
      spokeDelta d e cd0 cd1) := by
    nlinarith [mul_pos hfactor (neg_pos.mpr hcorr)]
  nlinarith

end ForestCorrelations
