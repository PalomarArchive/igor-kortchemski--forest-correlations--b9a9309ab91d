module

public import ForestCorrelations.Stability.Biaffine

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations.Stability.Operators

universe u

variable {ι : Type u}

/-- A function on a family of complex variables is separately affine when
its value in each coordinate is interpolated by the values at zero and one. -/
def SeparatelyAffine (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ (z : ι → ℂ) (i : ι) (t : ℂ),
    f (Function.update z i t) = f (Function.update z i 0) +
      t * (f (Function.update z i 1) - f (Function.update z i 0))

/-- The diagonal finite difference in one coordinate. -/
def coordinateDifference (f : (ι → ℂ) → ℂ) (i : ι) : (ι → ℂ) → ℂ :=
  fun z => f (Function.update z i 1) - f (Function.update z i 0)

/-- The mixed diagonal finite difference `Δᵢ (Δⱼ f)`. -/
def mixedDifference (f : (ι → ℂ) → ℂ) (i j : ι) : (ι → ℂ) → ℂ :=
  coordinateDifference (coordinateDifference f j) i

/-- The elementary operation `f - w • ΔᵢΔⱼ f`, with a real weight. -/
def elementaryOperator (w : ℝ) (i j : ι) (f : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  fun z => f z - (w : ℂ) * mixedDifference f i j z

/-- Evaluation with two coordinates replaced by prescribed values. -/
def pairEval (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (i j : ι) (x y : ℂ) : ℂ :=
  f (Function.update (Function.update z i x) j y)

/-- On two distinct coordinates, separate affineness gives the four
coefficients of a biaffine polynomial by evaluation at zero and one. -/
theorem separatelyAffine_pairEval {f : (ι → ℂ) → ℂ}
    (hf : SeparatelyAffine f) {i j : ι} (hij : i ≠ j) (z : ι → ℂ) (x y : ℂ) :
    pairEval f z i j x y = pairEval f z i j 0 0 +
      (pairEval f z i j 1 0 - pairEval f z i j 0 0) * x +
      (pairEval f z i j 0 1 - pairEval f z i j 0 0) * y +
      (pairEval f z i j 1 1 - pairEval f z i j 1 0 -
        pairEval f z i j 0 1 + pairEval f z i j 0 0) * x * y := by
  have hx (u : ℂ) : pairEval f z i j x u = pairEval f z i j 0 u +
      x * (pairEval f z i j 1 u - pairEval f z i j 0 u) := by
    simp only [pairEval, Function.update_comm hij]
    exact hf (Function.update z j u) i x
  change f (Function.update (Function.update z i x) j y) = _
  rw [hf (Function.update z i x) j y]
  change pairEval f z i j x 0 +
    y * (pairEval f z i j x 1 - pairEval f z i j x 0) = _
  rw [hx 0, hx 1]
  ring

private lemma separatelyAffine_coordinateDifference {f : (ι → ℂ) → ℂ}
    (hf : SeparatelyAffine f) (i : ι) :
    SeparatelyAffine (coordinateDifference f i) := by
  intro z k t
  by_cases hki : k = i
  · subst k
    simp [coordinateDifference]
  · simp only [coordinateDifference, Function.update_comm hki]
    rw [hf (Function.update z i 1) k t, hf (Function.update z i 0) k t,
      hf (Function.update z i 1) k 0, hf (Function.update z i 0) k 0,
      hf (Function.update z i 1) k 1, hf (Function.update z i 0) k 1]
    ring

private lemma separatelyAffine_mixedDifference {f : (ι → ℂ) → ℂ}
    (hf : SeparatelyAffine f) (i j : ι) :
    SeparatelyAffine (mixedDifference f i j) := by
  exact separatelyAffine_coordinateDifference
    (separatelyAffine_coordinateDifference hf j) i

private lemma separatelyAffine_sub_weighted {f g : (ι → ℂ) → ℂ}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) (w : ℝ) :
    SeparatelyAffine (fun z => f z - (w : ℂ) * g z) := by
  intro z k t
  dsimp only
  rw [hf z k t, hg z k t, hf z k 0, hg z k 0, hf z k 1, hg z k 1]
  ring

/-- The elementary operator preserves separate affineness, including when
its two indices coincide. -/
theorem separatelyAffine_elementaryOperator {f : (ι → ℂ) → ℂ}
    (hf : SeparatelyAffine f) (w : ℝ) (i j : ι) :
    SeparatelyAffine (elementaryOperator w i j f) := by
  change SeparatelyAffine (fun z => f z - (w : ℂ) * mixedDifference f i j z)
  exact separatelyAffine_sub_weighted hf (separatelyAffine_mixedDifference hf i j) w

private lemma elementaryOperator_eq_pairEval (w : ℝ) (i j : ι)
    (f : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    elementaryOperator w i j f z = pairEval f z i j (z i) (z j) -
      (w : ℂ) * (pairEval f z i j 1 1 - pairEval f z i j 1 0 -
        pairEval f z i j 0 1 + pairEval f z i j 0 0) := by
  simp only [elementaryOperator, mixedDifference, coordinateDifference, pairEval,
    Function.update_eq_self]
  ring

/-- The elementary operator preserves nonvanishing on every product of open,
arbitrarily shifted upper half-planes. -/
theorem elementaryOperator_nonzero [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : SeparatelyAffine f) {shift : ι → ℝ}
    (hnonzero : ∀ z : ι → ℂ, (∀ k, shift k < (z k).im) → f z ≠ 0)
    {i j : ι} (hij : i ≠ j) {w : ℝ} (hw : 0 ≤ w)
    {z : ι → ℂ} (hz : ∀ k, shift k < (z k).im) :
    elementaryOperator w i j f z ≠ 0 := by
  let a := pairEval f z i j 0 0
  let b := pairEval f z i j 1 0 - pairEval f z i j 0 0
  let c := pairEval f z i j 0 1 - pairEval f z i j 0 0
  let d := pairEval f z i j 1 1 - pairEval f z i j 1 0 -
    pairEval f z i j 0 1 + pairEval f z i j 0 0
  have hbivariate : ∀ x y : ℂ, shift i < x.im → shift j < y.im →
      a + b * x + c * y + d * x * y ≠ 0 := by
    intro x y hx hy
    dsimp [a, b, c, d]
    rw [← separatelyAffine_pairEval hf hij z x y]
    apply hnonzero
    intro k
    by_cases hkj : k = j
    · subst k
      simpa [pairEval] using hy
    by_cases hki : k = i
    · subst k
      simpa [pairEval, hij] using hx
    simpa [pairEval, hkj, hki] using hz k
  have hnew := Biaffine.biaffine_sub_weighted_nonzero hbivariate hw (hz i) (hz j)
  have heq : elementaryOperator w i j f z =
      a + b * z i + c * z j + d * z i * z j - (w : ℂ) * d := by
    rw [elementaryOperator_eq_pairEval]
    dsimp [a, b, c, d]
    rw [separatelyAffine_pairEval hf hij z (z i) (z j)]
  rw [heq]
  exact hnew

end ForestCorrelations.Stability.Operators

end
