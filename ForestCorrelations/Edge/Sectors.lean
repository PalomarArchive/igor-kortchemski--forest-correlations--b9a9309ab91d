module

public import ForestCorrelations.Forest.Mass
public import ForestCorrelations.Edge.Scalar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

open Edge.Scalar

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E) (w : E → ℝ)

/-- For an event requiring a label, its weight appears as a common factor. -/
theorem mass_update_mem (e : E) (t : ℝ) (A : Finset E → Prop) :
    mass G (Function.update w e t) (fun F => e ∈ F ∧ A F) =
      t * mass G (Function.update w e 1) (fun F => e ∈ F ∧ A F) := by
  classical
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  simp only [Finset.mem_filter] at hF
  have he := hF.2.2.1
  rw [← Finset.mul_prod_erase F (Function.update w e t) he,
    ← Finset.mul_prod_erase F (Function.update w e 1) he]
  simp only [Function.update_self, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun f hf => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hf),
      Function.update_of_ne (Finset.ne_of_mem_erase hf)]

/-- An event excluding a label is independent of its assigned weight. -/
theorem mass_update_notMem (e : E) (t : ℝ) (A : Finset E → Prop) :
    mass G (Function.update w e t) (fun F => e ∉ F ∧ A F) =
      mass G w (fun F => e ∉ F ∧ A F) := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro F hF
  simp only [Finset.mem_filter] at hF
  exact Finset.prod_congr rfl fun f hf => by
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hF.2.2.1 hf

theorem mass_update_of_mem (e : E) (t : ℝ) (A : Finset E → Prop)
    (hA : ∀ F, A F → e ∈ F) :
    mass G (Function.update w e t) A =
      t * mass G (Function.update w e 1) A := by
  have h (u : ℝ) : mass G (Function.update w e u) A =
      mass G (Function.update w e u) (fun F => e ∈ F ∧ A F) :=
    mass_congr G _ _ _ fun F _ => ⟨fun h => ⟨hA F h, h⟩, And.right⟩
  rw [h t, h 1, mass_update_mem]

theorem mass_update_of_notMem (e : E) (t : ℝ) (A : Finset E → Prop)
    (hA : ∀ F, A F → e ∉ F) :
    mass G (Function.update w e t) A = mass G w A := by
  have h (v : E → ℝ) : mass G v A = mass G v (fun F => e ∉ F ∧ A F) :=
    mass_congr G _ _ _ fun F _ => ⟨fun h => ⟨hA F h, h⟩, And.right⟩
  rw [h (Function.update w e t), h w, mass_update_notMem]

/-- Varying two distinct weights multiplies each inclusion sector by the
weights of its required labels, compared with setting both weights to one. -/
theorem two_label_weight_coefficients {e f : E} (hef : e ≠ f) (a b : ℝ) :
    let updated := Function.update (Function.update w e a) f b
    let unit := Function.update (Function.update w e 1) f 1
    mass G updated (fun F => e ∉ F ∧ f ∉ F) =
        mass G unit (fun F => e ∉ F ∧ f ∉ F) ∧
      mass G updated (fun F => e ∈ F ∧ f ∉ F) =
        a * mass G unit (fun F => e ∈ F ∧ f ∉ F) ∧
      mass G updated (fun F => e ∉ F ∧ f ∈ F) =
        b * mass G unit (fun F => e ∉ F ∧ f ∈ F) ∧
      mass G updated (fun F => e ∈ F ∧ f ∈ F) =
        a * b * mass G unit (fun F => e ∈ F ∧ f ∈ F) := by
  classical
  let no : Finset E → Prop := fun F => e ∉ F ∧ f ∉ F
  let left : Finset E → Prop := fun F => e ∈ F ∧ f ∉ F
  let right : Finset E → Prop := fun F => e ∉ F ∧ f ∈ F
  let both : Finset E → Prop := fun F => e ∈ F ∧ f ∈ F
  have absent (p : Finset E → Prop) (hp : ∀ F, p F → f ∉ F) (s t : ℝ) :
      mass G (Function.update (Function.update w e s) f t) p =
        mass G (Function.update w e s) p :=
    mass_update_of_notMem G _ f t p hp
  change (mass G _ no = mass G _ no) ∧ (mass G _ left = a * mass G _ left) ∧
    (mass G _ right = b * mass G _ right) ∧ (mass G _ both = a * b * mass G _ both)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [absent no (fun _ h => h.2) a b, absent no (fun _ h => h.2) 1 1,
      mass_update_of_notMem G w e a no (fun _ h => h.1),
      mass_update_of_notMem G w e 1 no (fun _ h => h.1)]
  · rw [absent left (fun _ h => h.2) a b, absent left (fun _ h => h.2) 1 1,
      mass_update_of_mem G w e a left (fun _ h => h.1)]
  · rw [mass_update_of_mem G _ f b right (fun _ h => h.2),
      Function.update_comm hef, Function.update_comm hef,
      mass_update_of_notMem G _ e a right (fun _ h => h.1),
      mass_update_of_notMem G _ e 1 right (fun _ h => h.1)]
  · rw [mass_update_of_mem G _ f b both (fun _ h => h.2),
      Function.update_comm hef, mass_update_of_mem G _ e a both (fun _ h => h.1),
      Function.update_comm (Ne.symm hef)]
    ring

/-- The probability events for two labels are sums of their four sector masses. -/
theorem two_label_sector_masses (e f : E) :
    let n := mass G w (fun F => e ∉ F ∧ f ∉ F)
    let A := mass G w (fun F => e ∈ F ∧ f ∉ F)
    let B := mass G w (fun F => e ∉ F ∧ f ∈ F)
    let U := mass G w (fun F => e ∈ F ∧ f ∈ F)
    mass G w (fun _ => True) = n + A + B + U ∧
      mass G w (fun F => e ∈ F) = A + U ∧ mass G w (fun F => f ∈ F) = B + U := by
  classical
  dsimp only
  have he : mass G w (fun F => e ∈ F) =
      mass G w (fun F => e ∈ F ∧ f ∉ F) + mass G w (fun F => e ∈ F ∧ f ∈ F) := by
    rw [← mass_or_disjoint G w _ _ (fun _ _ h h' => h.2 h'.2)]
    exact mass_congr G w _ _ fun _ _ => by tauto
  have hf : mass G w (fun F => f ∈ F) =
      mass G w (fun F => e ∉ F ∧ f ∈ F) + mass G w (fun F => e ∈ F ∧ f ∈ F) := by
    rw [← mass_or_disjoint G w _ _ (fun _ _ h h' => h.1 h'.1)]
    exact mass_congr G w _ _ fun _ _ => by tauto
  have hn : mass G w (fun F => e ∉ F) =
      mass G w (fun F => e ∉ F ∧ f ∉ F) + mass G w (fun F => e ∉ F ∧ f ∈ F) := by
    rw [← mass_or_disjoint G w _ _ (fun _ _ h h' => h.2 h'.2)]
    exact mass_congr G w _ _ fun _ _ => by tauto
  refine ⟨?_, he, hf⟩
  calc
    _ = mass G w (fun F => e ∉ F ∨ e ∈ F) := mass_congr G w _ _ fun _ _ => by tauto
    _ = mass G w (fun F => e ∉ F) + mass G w (fun F => e ∈ F) :=
        mass_or_disjoint G w _ _ fun _ _ h h' => h h'
    _ = _ := by rw [he, hn]; ring

/-- The four bivariate coefficients of the partition function obtained by
changing exactly two label weights. -/
theorem two_label_partition_function {e f : E} (hef : e ≠ f) (a b : ℝ) :
    let updated := Function.update (Function.update w e a) f b
    let unit := Function.update (Function.update w e 1) f 1
    let n := mass G unit (fun F => e ∉ F ∧ f ∉ F)
    let A := mass G unit (fun F => e ∈ F ∧ f ∉ F)
    let B := mass G unit (fun F => e ∉ F ∧ f ∈ F)
    let U := mass G unit (fun F => e ∈ F ∧ f ∈ F)
    mass G updated (fun _ => True) = n + a * A + b * B + a * b * U := by
  dsimp only
  have hmass := (two_label_sector_masses G
    (Function.update (Function.update w e a) f b) e f).1
  obtain ⟨hn, hA, hB, hU⟩ := two_label_weight_coefficients G w hef a b
  rw [hmass, hn, hA, hB, hU]

/-- The raw Rayleigh coefficient inequality implies negative pairwise
correlation of the two label-membership events. -/
theorem edge_negative_of_sector_sign {e f : E} (hef : e ≠ f) (hw : ∀ g, 0 ≤ w g)
    (h : let unit := Function.update (Function.update w e 1) f 1
      let n := mass G unit (fun F => e ∉ F ∧ f ∉ F)
      let A := mass G unit (fun F => e ∈ F ∧ f ∉ F)
      let B := mass G unit (fun F => e ∉ F ∧ f ∈ F)
      let U := mass G unit (fun F => e ∈ F ∧ f ∈ F)
      n * U ≤ A * B) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  classical
  let unit := Function.update (Function.update w e 1) f 1
  let n := mass G unit (fun F => e ∉ F ∧ f ∉ F)
  let A := mass G unit (fun F => e ∈ F ∧ f ∉ F)
  let B := mass G unit (fun F => e ∉ F ∧ f ∈ F)
  let U := mass G unit (fun F => e ∈ F ∧ f ∈ F)
  let a := w e
  let b := w f
  let Z := mass G w (fun _ => True)
  have hZpos : 0 < Z := total_mass_pos G w hw
  have hab : 0 ≤ a * b := mul_nonneg (hw e) (hw f)
  obtain ⟨hZ, hPe, hPf⟩ := two_label_sector_masses G w e f
  obtain ⟨hn, hA, hB, hU⟩ := two_label_weight_coefficients G w hef a b
  simp only [a, b, Function.update_eq_self] at hn hA hB hU
  change mass G w (fun F => e ∉ F ∧ f ∉ F) = n at hn
  change mass G w (fun F => e ∈ F ∧ f ∉ F) = a * A at hA
  change mass G w (fun F => e ∉ F ∧ f ∈ F) = b * B at hB
  change mass G w (fun F => e ∈ F ∧ f ∈ F) = a * b * U at hU
  rw [hn, hA, hB, hU] at hZ
  rw [hA, hU] at hPe
  rw [hB, hU] at hPf
  unfold prob
  rw [hU, hPe, hPf]
  change a * b * U / Z ≤ (a * A + a * b * U) / Z * ((b * B + a * b * U) / Z)
  rw [div_mul_div_comm, ← mul_div_mul_right (a * b * U) Z hZpos.ne',
    div_le_div_iff_of_pos_right (mul_pos hZpos hZpos)]
  have hdiff : (a * A + a * b * U) * (b * B + a * b * U) - a * b * U * Z =
      a * b * (A * B - n * U) := by
    change (a * A + a * b * U) * (b * B + a * b * U) -
        a * b * U * mass G w (fun _ => True) = _
    rw [hZ]
    ring
  apply sub_nonneg.mp
  rw [hdiff]
  exact mul_nonneg hab (sub_nonneg.mpr h)

/-- A numerical version of the sector decomposition used in Theorem 1.2. -/
theorem joint_bound_of_sector_masses {e f : E} (hw : ∀ g, 0 ≤ w g)
    {n A B U a b ε : ℝ} (hε : PositiveRoot ε)
    (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hU : 1 ≤ U)
    (ha : 0 < a) (hb : 0 < b)
    (hnEq : mass G w (fun F => e ∉ F ∧ f ∉ F) = n)
    (hAEq : mass G w (fun F => e ∈ F ∧ f ∉ F) = A * a)
    (hBEq : mass G w (fun F => e ∉ F ∧ f ∈ F) = B * b)
    (hUEq : mass G w (fun F => e ∈ F ∧ f ∈ F) = U * a * b)
    (hlocal : 1 - A * B / (n * U) ≤ scalarLoss U) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      (1 + ε) * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  have hU₀ : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let total := mass G w (fun _ : Finset E => True)
  have htotal : 0 < total := total_mass_pos G w hw
  obtain ⟨hZ, hPe, hPf⟩ := two_label_sector_masses G w e f
  rw [hnEq, hAEq, hBEq, hUEq] at hZ
  rw [hAEq, hUEq] at hPe
  rw [hBEq, hUEq] at hPf
  have hden : 0 < (A + U * b) * (B + U * a) := by positivity
  have hratio := transfer_ratio_le_one_add hε hn hA hB hU ha.le hb.le hlocal
  have hmul := (div_le_iff₀ hden).mp hratio
  change U * (n + A * a + B * b + U * a * b) ≤ _ at hmul
  rw [← hZ] at hmul
  change U * total ≤ _ at hmul
  unfold prob
  rw [hUEq, hPe, hPf]
  change U * a * b / total ≤ (1 + ε) * ((A * a + U * a * b) / total) *
    ((B * b + U * a * b) / total)
  have hfac : 0 ≤ a * b / (total * total) := by positivity
  calc
    _ = (U * total) * (a * b / (total * total)) := by field_simp
    _ ≤ ((1 + ε) * ((A + U * b) * (B + U * a))) * (a * b / (total * total)) :=
      mul_le_mul_of_nonneg_right hmul hfac
    _ = _ := by field_simp

/-- The two-edge estimate is unchanged by a common positive normalization
of all four sector coefficients. -/
theorem joint_bound_of_normalized_sector_masses {e f : E}
    {D n A B U a b ε : ℝ} (hε : PositiveRoot ε)
    (hD : 0 < D) (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hU : 1 ≤ U)
    (ha : 0 < a) (hb : 0 < b)
    (hnEq : mass G w (fun F => e ∉ F ∧ f ∉ F) = D * n)
    (hAEq : mass G w (fun F => e ∈ F ∧ f ∉ F) = D * (A * a))
    (hBEq : mass G w (fun F => e ∉ F ∧ f ∈ F) = D * (B * b))
    (hUEq : mass G w (fun F => e ∈ F ∧ f ∈ F) = D * (U * a * b))
    (hlocal : 1 - A * B / (n * U) ≤ scalarLoss U) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤
      (1 + ε) * prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  have hU₀ : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let Z := n + A * a + B * b + U * a * b
  have hZpos : 0 < Z := by dsimp [Z]; positivity
  obtain ⟨hZ, hPe, hPf⟩ := two_label_sector_masses G w e f
  rw [hnEq, hAEq, hBEq, hUEq] at hZ
  rw [hAEq, hUEq] at hPe
  rw [hBEq, hUEq] at hPf
  have hZ' : mass G w (fun _ => True) = D * Z := by rw [hZ]; dsimp [Z]; ring
  have hPe' : mass G w (fun F => e ∈ F) = D * (A * a + U * a * b) := by rw [hPe]; ring
  have hPf' : mass G w (fun F => f ∈ F) = D * (B * b + U * a * b) := by rw [hPf]; ring
  have hden : 0 < (A + U * b) * (B + U * a) := by positivity
  have hmul := (div_le_iff₀ hden).mp (transfer_ratio_le_one_add hε hn hA hB hU ha.le hb.le hlocal)
  change U * Z ≤ _ at hmul
  unfold prob
  rw [hUEq, hPe', hPf', hZ']
  simp only [mul_div_mul_left _ _ hD.ne']
  have hfac : 0 ≤ a * b / (Z * Z) := by positivity
  calc
    _ = (U * Z) * (a * b / (Z * Z)) := by field_simp
    _ ≤ ((1 + ε) * ((A + U * b) * (B + U * a))) * (a * b / (Z * Z)) :=
      mul_le_mul_of_nonneg_right hmul hfac
    _ = _ := by field_simp

end ForestCorrelations
