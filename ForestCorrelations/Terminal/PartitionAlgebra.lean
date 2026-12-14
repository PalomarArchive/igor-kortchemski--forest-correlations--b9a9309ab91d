module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

namespace ForestCorrelations

/-- The covariance numerator for the five partitions of three terminals. -/
theorem triple_covariance_numerator (d x y z t : ℝ) :
    t * (d + x + y + z + t) - (x + t) * (y + t) =
      (d * t - (x * y + x * z + y * z)) + z * (x + y + t) := by
  ring

/-- The five-sector covariance is nonnegative when the triple excess is nonnegative. -/
theorem triple_covariance_nonneg {d x y z t : ℝ} (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hN : 0 ≤ d * t - (x * y + x * z + y * z)) :
    (x + t) / (d + x + y + z + t) * ((y + t) / (d + x + y + z + t)) ≤
      t / (d + x + y + z + t) := by
  let total := d + x + y + z + t
  have htotal : 0 < total := by dsimp [total]; positivity
  change (x + t) / total * ((y + t) / total) ≤ t / total
  rw [div_mul_div_comm, ← mul_div_mul_right t total htotal.ne']
  rw [div_le_div_iff_of_pos_right (mul_pos htotal htotal)]
  have hprod : 0 ≤ z * (x + y + t) := by positivity
  exact sub_nonneg.mp <| by
    dsimp [total]
    rw [triple_covariance_numerator]
    exact add_nonneg hN hprod

/-- Strictness of the five-sector covariance reduces to positive `t` and `z`
when vanishing `z` rules out a positive triple excess. -/
theorem triple_covariance_pos_iff {d x y z t : ℝ} (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hN : 0 ≤ d * t - (x * y + x * z + y * z))
    (hzero : z = 0 → d * t - (x * y + x * z + y * z) = 0) :
    ((x + t) / (d + x + y + z + t) * ((y + t) / (d + x + y + z + t)) <
      t / (d + x + y + z + t)) ↔ (0 < t ∧ 0 < z) := by
  let total := d + x + y + z + t
  have htotal : 0 < total := by dsimp [total]; positivity
  change (x + t) / total * ((y + t) / total) < t / total ↔ _
  rw [div_mul_div_comm, ← mul_div_mul_right t total htotal.ne']
  rw [div_lt_div_iff_of_pos_right (mul_pos htotal htotal)]
  constructor
  · intro h
    have ht' : 0 < t := by
      by_contra! hle
      have heq : t = 0 := le_antisymm hle ht
      rw [heq, zero_mul] at h
      exact (not_lt_of_ge (by positivity : 0 ≤ (x + 0) * (y + 0))) h
    refine ⟨ht', lt_of_le_of_ne hz ?_⟩
    intro hz'
    have heq := hzero hz'.symm
    have hdiff := sub_pos.mpr h
    dsimp [total] at hdiff
    rw [triple_covariance_numerator, heq, ← hz', zero_mul, add_zero] at hdiff
    exact (lt_irrefl 0) hdiff
  · rintro ⟨ht', hz'⟩
    apply sub_pos.mp
    dsimp [total]
    rw [triple_covariance_numerator]
    exact add_pos_of_nonneg_of_pos hN (mul_pos hz' (by positivity))

/-- The joint-to-marginal comparison for the four sectors under separation
is exactly the sign of the two-pair excess. -/
theorem two_pairs_comparison {d x y t : ℝ} (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    let total := d + x + y + t
    (t / total ≤ ((x + t) / total) * ((y + t) / total) ↔ 0 ≤ x * y - d * t) ∧
      (t / total < ((x + t) / total) * ((y + t) / total) ↔ 0 < x * y - d * t) := by
  dsimp only
  let total := d + x + y + t
  have htotal : 0 < total := by dsimp [total]; positivity
  change (t / total ≤ ((x + t) / total) * ((y + t) / total) ↔ _) ∧
    (t / total < ((x + t) / total) * ((y + t) / total) ↔ _)
  have htdiv : t / total = (t * total) / (total * total) :=
    (mul_div_mul_right t total htotal.ne').symm
  rw [div_mul_div_comm, htdiv]
  rw [div_le_div_iff_of_pos_right (mul_pos htotal htotal),
    div_lt_div_iff_of_pos_right (mul_pos htotal htotal), ← sub_nonneg, ← sub_pos]
  have expansion : (x + t) * (y + t) - t * total = x * y - d * t := by
    dsimp [total]
    ring
  simp only [expansion, iff_self, and_self]

end ForestCorrelations
