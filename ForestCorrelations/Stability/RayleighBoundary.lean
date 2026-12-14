module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ForestCorrelations.Stability.RayleighBoundary

private lemma denominator_at_I_ne_zero {a b c d : ℝ} (h : b * c < a * d) :
    (c : ℂ) + (d : ℂ) * Complex.I ≠ 0 := by
  intro hzero
  have hc : c = 0 := by
    have hc' := congrArg Complex.re hzero
    simpa using hc'
  have hd : d = 0 := by
    have hd' := congrArg Complex.im hzero
    simpa using hd'
  subst c
  subst d
  simp at h

private lemma root_at_I_im_pos {a b c d : ℝ} (h : b * c < a * d) :
    0 < (-((a : ℂ) + (b : ℂ) * Complex.I) /
      ((c : ℂ) + (d : ℂ) * Complex.I)).im := by
  have hden : (c : ℂ) + (d : ℂ) * Complex.I ≠ 0 :=
    denominator_at_I_ne_zero h
  rw [Complex.div_im]
  simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  convert div_pos (sub_pos.mpr h) (Complex.normSq_pos.mpr hden) using 1
  ring

/-- Elementary root test at `s = I`. If `a * d > b * c` for real
coefficients, the biaffine polynomial has a root in the product of the
open upper half-planes, with first coordinate `I`. -/
theorem exists_upper_half_plane_root_at_I {a b c d : ℝ} (h : b * c < a * d) :
    ∃ t : ℂ,
      (a : ℂ) + (b : ℂ) * Complex.I + (c : ℂ) * t +
          (d : ℂ) * Complex.I * t = 0 ∧ 0 < t.im := by
  have hden : (c : ℂ) + (d : ℂ) * Complex.I ≠ 0 :=
    denominator_at_I_ne_zero h
  let t₀ : ℂ := -((a : ℂ) + (b : ℂ) * Complex.I) /
    ((c : ℂ) + (d : ℂ) * Complex.I)
  have hroot : (a : ℂ) + (b : ℂ) * Complex.I + (c : ℂ) * t₀ +
      (d : ℂ) * Complex.I * t₀ = 0 := by
    calc
      (a : ℂ) + (b : ℂ) * Complex.I + (c : ℂ) * t₀ +
          (d : ℂ) * Complex.I * t₀ =
          ((a : ℂ) + (b : ℂ) * Complex.I) +
            ((c : ℂ) + (d : ℂ) * Complex.I) * t₀ := by ring
      _ = 0 := by
        dsimp [t₀]
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden, add_neg_cancel]
  exact ⟨t₀, hroot, root_at_I_im_pos h⟩

/-- Graph-independent boundary form of Corollary 2.4. Four complex
coefficient functions are continuous at zero and have real limiting
values. If their biaffine polynomial is nonzero for every positive
perturbation on the product of open upper half-planes, then the limiting
real coefficients satisfy the Rayleigh inequality. -/
theorem boundary_coefficient_inequality {A B C D : ℝ → ℂ} {a b c d : ℝ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hC : ContinuousAt C 0) (hD : ContinuousAt D 0)
    (hA0 : A 0 = (a : ℂ)) (hB0 : B 0 = (b : ℂ))
    (hC0 : C 0 = (c : ℂ)) (hD0 : D 0 = (d : ℂ))
    (hnonzero : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃s t : ℂ⦄,
      0 < s.im → 0 < t.im → A ε + B ε * s + C ε * t + D ε * s * t ≠ 0) :
    b * c ≥ a * d := by
  by_contra hbc
  have hlt : b * c < a * d := lt_of_not_ge hbc
  have hden0 : (c : ℂ) + (d : ℂ) * Complex.I ≠ 0 :=
    denominator_at_I_ne_zero hlt
  let t₀ : ℂ := -((a : ℂ) + (b : ℂ) * Complex.I) /
    ((c : ℂ) + (d : ℂ) * Complex.I)
  let t : ℝ → ℂ := fun ε => -(A ε + B ε * Complex.I) /
    (C ε + D ε * Complex.I)
  have ht0 : t 0 = t₀ := by
    simp only [t, t₀, hA0, hB0, hC0, hD0]
  have hnum : ContinuousAt (fun ε => -(A ε + B ε * Complex.I)) 0 :=
    (hA.add (hB.mul continuousAt_const)).neg
  have hden : ContinuousAt (fun ε => C ε + D ε * Complex.I) 0 :=
    hC.add (hD.mul continuousAt_const)
  have hden_at_zero : C 0 + D 0 * Complex.I ≠ 0 := by
    simpa only [hC0, hD0] using hden0
  have ht : ContinuousAt t 0 := by
    exact hnum.div hden hden_at_zero
  have ht_im : ContinuousAt (fun ε => (t ε).im) 0 :=
    Complex.continuous_im.continuousAt.comp' ht
  have ht_im0 : 0 < (t 0).im := by
    rw [ht0]
    exact root_at_I_im_pos hlt
  have htendsto : Filter.Tendsto (fun ε => (t ε).im) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((t 0).im)) := ht_im.tendsto.mono_left nhdsWithin_le_nhds
  have heventual : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (t ε).im :=
    htendsto.eventually (Ioi_mem_nhds ht_im0)
  obtain ⟨ε, him, hε⟩ := (heventual.and self_mem_nhdsWithin).exists
  have hdenε : C ε + D ε * Complex.I ≠ 0 := by
    intro hzero
    have htzero : t ε = 0 := by simp [t, hzero]
    rw [htzero] at him
    simp at him
  apply hnonzero hε (s := Complex.I) (t := t ε) (by simp) him
  calc
    A ε + B ε * Complex.I + C ε * t ε + D ε * Complex.I * t ε =
        (A ε + B ε * Complex.I) + (C ε + D ε * Complex.I) * t ε := by ring
    _ = 0 := by
      dsimp [t]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hdenε, add_neg_cancel]

end ForestCorrelations.Stability.RayleighBoundary
