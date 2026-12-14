module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ForestCorrelations.Stability.Biaffine

/-- If `1 / (x - α)` is added with a nonnegative real weight, its imaginary
part is nonpositive above the horizontal line through `α`. -/
private lemma ofReal_div_sub_im_nonpos {w : ℝ} {x α : ℂ}
    (hw : 0 ≤ w) (hx : α.im < x.im) :
    ((w : ℂ) / (x - α)).im ≤ 0 := by
  rw [Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    zero_mul, zero_div, zero_sub]
  exact neg_nonpos.mpr
    (div_nonneg (mul_nonneg hw (sub_nonneg.mpr hx.le)) (Complex.normSq_nonneg _))

/-- The limiting zero in the first variable lies below the admissible
half-plane. An explicit choice of `R` avoids an asymptotic argument. -/
private lemma neg_div_im_le {a b c d : ℂ} {hi hj : ℝ}
    (hf : ∀ x y : ℂ, hi < x.im → hj < y.im →
      a + b * x + c * y + d * x * y ≠ 0)
    (hd : d ≠ 0) : (-c / d).im ≤ hi := by
  by_contra hα
  let α : ℂ := -c / d
  let γ : ℂ := -b / d
  let K : ℂ := a + b * α
  let δ : ℝ := α.im - hi
  have hα' : hi < α.im := lt_of_not_ge hα
  have hδ : 0 < δ := sub_pos.mpr hα'
  let R : ℝ := |γ.im - hj| + ‖K‖ / (‖d‖ * δ) + 1
  have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hR : 0 < R := by
    have hq : 0 ≤ ‖K‖ / (‖d‖ * δ) :=
      div_nonneg (norm_nonneg _) (mul_nonneg hdnorm.le hδ.le)
    dsimp [R]
    linarith [abs_nonneg (γ.im - hj)]
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hy : hj < (γ + (R : ℂ) * Complex.I).im := by
    have habs : hj - γ.im ≤ |γ.im - hj| := by
      simpa only [neg_sub] using neg_le_abs (γ.im - hj)
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    dsimp [R]
    linarith [abs_nonneg (γ.im - hj),
      div_nonneg (norm_nonneg K) (mul_nonneg hdnorm.le hδ.le)]
  have hRδ : ‖K‖ / (‖d‖ * δ) < R := by
    dsimp [R]
    linarith [abs_nonneg (γ.im - hj)]
  have hprod : ‖K‖ < R * (‖d‖ * δ) :=
    (div_lt_iff₀ (mul_pos hdnorm hδ)).mp hRδ
  let q : ℂ := K / (d * (R : ℂ) * Complex.I)
  let x : ℂ := α - q
  have hqnorm : ‖q‖ < δ := by
    dsimp [q]
    rw [Complex.norm_div]
    have hnorm : ‖d * (R : ℂ) * Complex.I‖ = ‖d‖ * R := by
      simp [Complex.norm_mul, abs_of_pos hR]
    rw [hnorm]
    exact (div_lt_iff₀ (mul_pos hdnorm hR)).2 (by
      calc
        ‖K‖ < R * (‖d‖ * δ) := hprod
        _ = δ * (‖d‖ * R) := by ring)
  have hx : hi < x.im := by
    have hdiff : x - α = -q := by
      dsimp [x]
      ring
    have hnorm : ‖x - α‖ < δ := by
      rw [hdiff, norm_neg]
      exact hqnorm
    have him : |(x - α).im| < δ :=
      (Complex.abs_im_le_norm (x - α)).trans_lt hnorm
    have hlow : -δ < x.im - α.im := by
      simpa only [Complex.sub_im] using (abs_lt.mp him).1
    dsimp [δ] at hlow
    simp only [x, Complex.sub_im] at hlow ⊢
    linarith
  have hzero : a + b * x + c * (γ + (R : ℂ) * Complex.I) +
      d * x * (γ + (R : ℂ) * Complex.I) = 0 := by
    dsimp [x, q, K, α, γ]
    field_simp [hd, hR0, Complex.I_ne_zero]; ring
  exact hf x (γ + (R : ℂ) * Complex.I) hx hy hzero

/-- Graph-independent biaffine form of Lemma 2.2: subtracting a nonnegative
real multiple of the mixed coefficient preserves nonvanishing on arbitrary
shifted upper half-planes. This is the operation `f - w * ∂ᵢ∂ⱼ f`. -/
theorem biaffine_sub_weighted_nonzero {a b c d x y : ℂ} {hi hj w : ℝ}
    (hf : ∀ x y : ℂ, hi < x.im → hj < y.im →
      a + b * x + c * y + d * x * y ≠ 0)
    (hw : 0 ≤ w) (hx : hi < x.im) (hy : hj < y.im) :
    a + b * x + c * y + d * x * y - (w : ℂ) * d ≠ 0 := by
  intro hzero
  by_cases hd : d = 0
  · exact hf x y hx hy (by simpa [hd] using hzero)
  let α : ℂ := -c / d
  have hα : α.im ≤ hi := neg_div_im_le hf hd
  have hxa : x - α ≠ 0 := by
    intro h
    have him := congrArg Complex.im (sub_eq_zero.mp h)
    linarith
  have hden : c + d * x ≠ 0 := by
    intro h
    apply hxa
    apply sub_eq_zero.mpr
    apply (eq_div_iff hd).2
    linear_combination h
  have hβ : (-(a + b * x) / (c + d * x)).im ≤ hj := by
    apply le_of_not_gt
    intro hβ'
    apply hf x (-(a + b * x) / (c + d * x)) hx hβ'
    let y₀ : ℂ := -(a + b * x) / (c + d * x)
    have hy₀ : (c + d * x) * y₀ = -(a + b * x) := by
      dsimp [y₀]
      field_simp [hden]
    change a + b * x + c * y₀ + d * x * y₀ = 0
    calc
      a + b * x + c * y₀ + d * x * y₀ =
          (a + b * x) + (c + d * x) * y₀ := by ring
      _ = 0 := by rw [hy₀]; ring
  have hnew : -(a + b * x - (w : ℂ) * d) / (c + d * x) = y := by
    apply (div_eq_iff hden).2
    linear_combination -hzero
  have hdecomp : -(a + b * x - (w : ℂ) * d) / (c + d * x) =
      -(a + b * x) / (c + d * x) + (w : ℂ) / (x - α) := by
    have hc : c = -d * α := by
      dsimp [α]
      field_simp [hd]
    have hnum : a + b * x - (w : ℂ) * d =
        (a + b * x) - (w : ℂ) * (c + d * x) / (x - α) := by
      have hq : (w : ℂ) * (c + d * x) / (x - α) = (w : ℂ) * d := by
        apply (div_eq_iff hxa).2
        rw [hc]
        ring
      rw [hq]
    rw [hnum]
    calc
      -((a + b * x) - (w : ℂ) * (c + d * x) / (x - α)) / (c + d * x) =
          -(a + b * x) / (c + d * x) +
            ((w : ℂ) * (c + d * x) / (x - α)) / (c + d * x) := by ring
      _ = -(a + b * x) / (c + d * x) + (w : ℂ) / (x - α) := by
        congr 1
        apply (div_eq_iff hden).2
        ring
  have hq : ((w : ℂ) / (x - α)).im ≤ 0 :=
    ofReal_div_sub_im_nonpos hw (lt_of_le_of_lt hα hx)
  have hy' : y.im ≤ hj := by
    calc
      y.im = (-(a + b * x - (w : ℂ) * d) / (c + d * x)).im :=
        congrArg Complex.im hnew.symm
      _ = (-(a + b * x) / (c + d * x) + (w : ℂ) / (x - α)).im := by
        rw [hdecomp]
      _ = (-(a + b * x) / (c + d * x)).im + ((w : ℂ) / (x - α)).im := by
        rw [Complex.add_im]
      _ ≤ (-(a + b * x) / (c + d * x)).im := by linarith
      _ ≤ hj := hβ
  exact (not_le_of_gt hy) hy'

end ForestCorrelations.Stability.Biaffine
