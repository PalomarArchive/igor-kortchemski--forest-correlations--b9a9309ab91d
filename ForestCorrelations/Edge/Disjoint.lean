module

public import ForestCorrelations.Edge.Restriction
public import ForestCorrelations.Edge.Sectors
public import ForestCorrelations.Edge.Degenerate
public import ForestCorrelations.Matrix.PolyStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # The uniform edge bound for labels with disjoint endpoints -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical

namespace ForestCorrelations

open Edge.Scalar

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

private theorem weight_update_nonneg (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
    (e : E) {t : ℝ} (ht : 0 ≤ t) : ∀ g, 0 ≤ Function.update w e t g := by
  intro g
  by_cases hg : g = e
  · subst g
    simpa only [Function.update_self] using ht
  · simpa only [Function.update_of_ne hg] using hw g

private theorem mass_required_label [Fintype E] (w : E → ℝ) (e : E) (P : Finset E → Prop) :
    mass G w (fun F => e ∈ F ∧ P F) = w e *
      mass G (Function.update w e 0) (fun F =>
        ¬ Conn G F (G.src e) (G.dst e) ∧ P (insert e F)) := by
  rw [mass_contains_contract G e w P]
  apply congrArg (fun m => w e * m)
  have h := mass_contract_eq_mass_separated G e (Function.update w e 0) (fun F => P (insert e F))
  have hweights : (fun g : ContractLabel G e => Function.update w e 0 g.val) = fun g => w g.val :=
    funext fun g => Function.update_of_ne (contractLabel_ne G e g) 0 w
  simpa only [hweights, contractRestore] using h

private theorem mass_absence_of_zero [Fintype E] (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
    {e : E} (he : w e = 0) (P : Finset E → Prop) :
    mass G w (fun F => e ∉ F ∧ P F) = mass G w P := by
  have hzero := mass_zero_of_weight_zero G w hw he (A := fun F => e ∈ F ∧ P F) (fun _ h => h.1)
  have h := mass_or_disjoint G w (fun F => e ∉ F ∧ P F) (fun F => e ∈ F ∧ P F)
    (fun _ _ h₁ h₂ => h₁.1 h₂.1)
  rw [hzero, add_zero] at h
  exact h.symm.trans (mass_congr G w _ _ fun _ _ => by tauto)

private theorem mass_only_first [Fintype E] (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
    {e f : E} (hef : e ≠ f) :
    mass G w (fun F => e ∈ F ∧ f ∉ F) = w e *
      mass G (Function.update (Function.update w e 0) f 0) (fun F => ¬ Conn G F (G.src e) (G.dst e)) := by
  rw [mass_required_label G w e (fun F => f ∉ F)]
  apply congrArg (fun m => w e * m)
  let u := Function.update w e 0
  let v := Function.update u f 0
  let P := fun F => ¬ Conn G F (G.src e) (G.dst e)
  calc
    _ = mass G u (fun F => f ∉ F ∧ P F) := by
      apply mass_congr
      intro F _
      simp [P, Ne.symm hef, and_comm]
    _ = mass G v (fun F => f ∉ F ∧ P F) :=
      (mass_update_of_notMem G u f 0 _ (fun _ h => h.1)).symm
    _ = _ := mass_absence_of_zero G v
      (weight_update_nonneg u (weight_update_nonneg w hw e (by norm_num)) f (by norm_num))
      (Function.update_self f 0 u) P

/-- The probability sectors are the insertion sectors of the forest law
with the two specified label weights set to zero. -/
theorem disjoint_sector_masses [Fintype E] (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
    {e f : E} (hef : e ≠ f) :
    let v := Function.update (Function.update w e 0) f 0
    mass G w (fun F => e ∉ F ∧ f ∉ F) = mass G v (fun _ => True) ∧
      mass G w (fun F => e ∈ F ∧ f ∉ F) =
        w e * mass G v (fun F => ¬ Conn G F (G.src e) (G.dst e)) ∧
      mass G w (fun F => e ∉ F ∧ f ∈ F) =
        w f * mass G v (fun F => ¬ Conn G F (G.src f) (G.dst f)) ∧
      mass G w (fun F => e ∈ F ∧ f ∈ F) = w e * (w f * mass G v (fun F =>
        ¬ Conn G F (G.src f) (G.dst f) ∧ ¬ Conn G (insert f F) (G.src e) (G.dst e))) := by
  dsimp only
  let u := Function.update w e 0
  let v := Function.update u f 0
  have hv : ∀ g, 0 ≤ v g :=
    weight_update_nonneg u (weight_update_nonneg w hw e (by norm_num)) f (by norm_num)
  have hve : v e = 0 := by simp [v, u, Function.update_of_ne hef]
  have hvf : v f = 0 := Function.update_self f 0 u
  refine ⟨?_, mass_only_first G w hw hef, ?_, ?_⟩
  · let P := fun F : Finset E => e ∉ F ∧ f ∉ F
    change mass G w P = mass G v (fun _ => True)
    calc
      _ = mass G u P := (mass_update_of_notMem G w e 0 P (fun _ h => h.1)).symm
      _ = mass G v P := (mass_update_of_notMem G u f 0 P (fun _ h => h.2)).symm
      _ = mass G v (fun F => f ∉ F) := mass_absence_of_zero G v hv hve _
      _ = _ := by simpa only [and_true] using mass_absence_of_zero G v hv hvf (fun _ => True)
  · have h := mass_only_first G w hw (Ne.symm hef)
    rw [Function.update_comm (Ne.symm hef)] at h
    simpa only [and_comm] using h
  · rw [mass_required_label G w e (fun F => f ∈ F)]
    apply congrArg (fun m => w e * m)
    let P := fun F => ¬ Conn G F (G.src e) (G.dst e)
    calc
      _ = mass G u (fun F => f ∈ F ∧ P F) := by
        apply mass_congr
        intro F _
        simp [P, Ne.symm hef, and_comm]
      _ = _ := by
        rw [mass_required_label]
        simp [u, P, Function.update_of_ne (Ne.symm hef)]

private theorem local_bound_of_disjoint_rayleigh {n A B U r₀ r₁ z E : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hU : 1 ≤ U) (hE : 0 ≤ E)
    (hUeq : U = 1 + r₀ + r₁) (hBeq : B = (1 + r₀) * (1 + r₁) + U * z + E)
    (hRay : let x := -2 * (1 + r₀)
      let y := -2 * (1 + r₁)
      (A * (2 + x + y)) *
        (2 * B + (B + 1 + z + r₁) * x + (B + 1 + z + r₀) * y + (U + 1) * x * y) ≥
      (n * (1 + x + y) + A * x * y) * (3 * U + 1 + (U + 1) * (x + y))) :
    1 - A * B / (n * U) ≤ scalarLoss U := by
  let x := -2 * (1 + r₀)
  let y := -2 * (1 + r₁)
  let t := (1 + r₀) * (1 + r₁)
  have ht : t = B - U * z - E := by
    change (1 + r₀) * (1 + r₁) = _
    linarith only [hBeq]
  have hCalc :
      (A * (2 + x + y)) *
        (2 * B + (B + 1 + z + r₁) * x + (B + 1 + z + r₀) * y + (U + 1) * x * y) -
      (n * (1 + x + y) + A * x * y) * (3 * U + 1 + (U + 1) * (x + y)) =
        4 * A * (U ^ 2 * B + (U + 1) * (t + U * z)) -
          n * (2 * U + 1) * (2 * U ^ 2 + U + 1) := by
    dsimp only [x, y, t]
    rw [hUeq]
    ring
  have hCertificate := sub_nonneg.mpr hRay
  change 0 ≤ (A * (2 + x + y)) *
        (2 * B + (B + 1 + z + r₁) * x + (B + 1 + z + r₀) * y + (U + 1) * x * y) -
      (n * (1 + x + y) + A * x * y) * (3 * U + 1 + (U + 1) * (x + y)) at hCertificate
  rw [hCalc, certificate_algebra n A B U t z E ht] at hCertificate
  exact local_bound_of_certificate hn hA hE hU hCertificate


/-- The disjoint-endpoint case of Theorem 1.2, assuming the three-terminal
excess theorem. The proof uses only its nonnegative-excess clause. -/
theorem edge_bound_disjoint_of_excess [Fintype V] [Fintype E] (w : E → ℝ)
    (hExcess : Excess.{u, v}) (hw : ∀ g, 0 ≤ w g) {ε : ℝ} (hε : PositiveRoot ε)
    {e f : E} (h : [G.src e,G.dst e,G.src f,G.dst f].Nodup)
    (he : 0 < w e) (hf : 0 < w f) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      (1 + ε) * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  classical
  let ν := Function.update (Function.update w e 0) f 0
  let a := G.src e
  let b := G.dst e
  let c := G.src f
  let d := G.dst f
  let T : Finset V := {a,b,c,d}
  let sep := fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F a d ∧
    ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d
  let D := W G ν T ∅ ∅
  let n₀ := mass G ν (fun _ => True)
  let A₀ := mass G ν (fun F => ¬ Conn G F a b)
  let B₀ := mass G ν (fun F => ¬ Conn G F c d)
  let U₀ := mass G ν (fun F => ¬ Conn G F c d ∧ ¬ Conn G (insert f F) a b)
  let Z₀ := W G ν T {a,b} ∅
  let R₀ := W G ν T {a,c} ∅ + W G ν T {a,d} ∅
  let R₁ := W G ν T {b,c} ∅ + W G ν T {b,d} ∅
  let n := n₀ / D
  let A := A₀ / D
  let B := B₀ / D
  let U := U₀ / D
  let z := Z₀ / D
  let r₀ := R₀ / D
  let r₁ := R₁ / D
  let x := -2 * (1 + r₀)
  let y := -2 * (1 + r₁)
  have hef : e ≠ f := by
    intro hef
    subst f
    simp at h
  have hν : ∀ g, 0 ≤ ν g := weight_update_nonneg _ (weight_update_nonneg w hw e (by norm_num)) f (by norm_num)
  have hD : 0 < D := by
    dsimp only [D, W]
    apply lt_of_lt_of_le zero_lt_one (one_le_mass G ν hν ?_)
    intro i _ j _
    simp [conn_empty_iff]
  have hDmass : D = mass G ν sep := (four_single_sector_masses G ν h).1
  have hA₀ : D ≤ A₀ := by
    rw [hDmass]
    exact mass_mono G ν hν fun _ _ hF => hF.1
  have hB₀ : D ≤ B₀ := by
    rw [hDmass]
    exact mass_mono G ν hν fun _ _ hF => hF.2.2.2.2.2
  have hU₀ : D ≤ U₀ := by
    rw [hDmass]
    apply mass_mono G ν hν
    intro F _ hF
    refine ⟨hF.2.2.2.2.2, ?_⟩
    rw [conn_insert_ends_iff]
    rintro (he' | ⟨hac, _⟩ | ⟨had, _⟩)
    · exact hF.1 he'
    · exact hF.2.1 hac
    · exact hF.2.2.1 had
  have hn : 0 < n := div_pos (total_mass_pos G ν hν) hD
  have hA : 0 < A := div_pos (hD.trans_le hA₀) hD
  have hB : 0 < B := div_pos (hD.trans_le hB₀) hD
  have hU : 1 ≤ U := (le_div_iff₀ hD).mpr (by simpa only [one_mul] using hU₀)
  let q := contractVertex G f
  let _ : DecidableEq (ContractVertex G f) := Classical.decEq _
  let vQ : ContractLabel G f → ℝ := fun g => ν g.val
  let Tq : Finset (ContractVertex G f) := {q a,q b,q c}
  let Nq := N (contract G f) vQ Tq (q a) (q b) (q c)
  have hWeak : 0 ≤ Nq := (hExcess (contract G f) vQ (fun g => hν g.val)
    (q a) (q b) (q c) (quotient_triple_nodup G f h)).1
  let Err := Nq / D ^ 2
  have ⟨hUeq, hBeq, hErr⟩ := disjoint_edge_quotient_identity G f ν hν h hWeak
  change U = 1 + r₀ + r₁ at hUeq
  change B = (1 + r₀) * (1 + r₁) + U * z + Err at hBeq
  change 0 ≤ Err at hErr
  have hscale (m : ℝ) : D * (m / D) = m := mul_div_cancel₀ _ hD.ne'
  have hnScale : D * n = n₀ := hscale n₀
  have hAScale : D * A = A₀ := hscale A₀
  have hBScale : D * B = B₀ := hscale B₀
  have hUScale : D * U = U₀ := hscale U₀
  have hzScale : D * z = Z₀ := hscale Z₀
  have hr₀Scale : D * r₀ = R₀ := hscale R₀
  have hr₁Scale : D * r₁ = R₁ := hscale R₁
  let p := forestPolynomial G Finset.univ ν
  let X := restrictionOffset a b x y
  let H : Matrix V V ℝ := edgeLaplacian a b
  let K : Matrix V V ℝ := edgeLaplacian c d
  have hRay := forestPolynomial_Rayleigh G Finset.univ ν (fun g _ => hν g) X
    (restrictionOffset_isSymm a b x y) (Pi.single a 1 - Pi.single b 1) (Pi.single c 1 - Pi.single d 1)
  change (p (X + H) - p X) * (p (X + K) - p X) ≥
    p X * (p (X + H + K) - p (X + H) - p (X + K) + p X) at hRay
  obtain ⟨hC, hH, hK, hHK⟩ := forestPolynomial_disjoint_edge_coefficients G ν e f h x y
  change p X = n₀ * (1 + x + y) + A₀ * x * y at hC
  change p (X + H) - p X = A₀ * (2 + x + y) at hH
  change p (X + K) - p X =
    2 * B₀ + (B₀ + D + Z₀ + R₁) * x + (B₀ + D + Z₀ + R₀) * y + (U₀ + D) * x * y at hK
  change p (X + H + K) - p (X + H) - p (X + K) + p X =
    3 * U₀ + D + (U₀ + D) * (x + y) at hHK
  rw [hH, hK, hHK, hC, ← hnScale, ← hAScale, ← hBScale, ← hUScale, ← hzScale,
    ← hr₀Scale, ← hr₁Scale] at hRay
  have hRayNormalized : (A * (2 + x + y)) *
      (2 * B + (B + 1 + z + r₁) * x + (B + 1 + z + r₀) * y + (U + 1) * x * y) ≥
      (n * (1 + x + y) + A * x * y) * (3 * U + 1 + (U + 1) * (x + y)) := by
    apply (mul_le_mul_iff_left₀ (show 0 < D ^ 2 by positivity)).mp
    convert hRay using 1 <;> ring
  have hlocal := local_bound_of_disjoint_rayleigh hn hA.le hU hErr hUeq hBeq hRayNormalized
  obtain ⟨hn₀, hA₀mass, hB₀mass, hU₀mass⟩ := disjoint_sector_masses G w hw hef
  change mass G w (fun F => e ∉ F ∧ f ∉ F) = n₀ at hn₀
  change mass G w (fun F => e ∈ F ∧ f ∉ F) = w e * A₀ at hA₀mass
  change mass G w (fun F => e ∉ F ∧ f ∈ F) = w f * B₀ at hB₀mass
  change mass G w (fun F => e ∈ F ∧ f ∈ F) = w e * (w f * U₀) at hU₀mass
  apply joint_bound_of_normalized_sector_masses G w hε hD hn hA hB hU he hf
    (hn₀.trans hnScale.symm) _ _ _ hlocal
  · rw [hA₀mass, ← hAScale]
    ring
  · rw [hB₀mass, ← hBScale]
    ring
  · rw [hU₀mass, ← hUScale]
    ring

end ForestCorrelations

end
