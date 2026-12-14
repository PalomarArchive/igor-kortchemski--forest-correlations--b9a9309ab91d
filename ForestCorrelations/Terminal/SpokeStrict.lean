module

public import ForestCorrelations.Terminal.SpokeStep
public import ForestCorrelations.Terminal.Isolated
import Mathlib.Algebra.Order.Field.Basic

public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v
variable {V : Type u} {E : Type v} [Fintype E]
variable (G : Network V E)

omit [Fintype E] in
/-- The contracted triple excess written using the transported terminal sets. -/
theorem contracted_triple_excess_eq (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T : Finset V) (a b c : V) :
    tripleSpokeExcess (spokeContractW G g w T ∅ ∅) (spokeContractW G g w T {a,b} ∅)
      (spokeContractW G g w T {a,c} ∅) (spokeContractW G g w T {b,c} ∅)
      (spokeContractW G g w T {a,b,c} ∅) =
    N (contract G g) (fun e => w e.val) (T.image (contractVertex G g))
      (contractVertex G g a) (contractVertex G g b) (contractVertex G g c) := by
  simp only [N, tripleSpokeExcess, spokeContractW, Finset.image_empty,
    Finset.image_insert, Finset.image_singleton]
  congr 10 <;> exact Subsingleton.elim _ _

omit [Fintype E] in
/-- The contracted two-pair excess written using the transported terminals. -/
theorem contracted_twoPair_excess_eq (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (T : Finset V) (a b c d : V) :
    twoPairSpokeExcess (spokeContractW G g w T ∅ ∅) (spokeContractW G g w T {a,b} ∅)
      (spokeContractW G g w T {c,d} ∅) (spokeContractW G g w T {a,b} {c,d}) =
    P (contract G g) (fun e => w e.val) (T.image (contractVertex G g))
      (contractVertex G g a) (contractVertex G g b) (contractVertex G g c)
      (contractVertex G g d) := by
  simp only [P, twoPairSpokeExcess, spokeContractW, Finset.image_empty,
    Finset.image_insert, Finset.image_singleton]
  congr 10 <;> exact Subsingleton.elim _ _

private theorem pair_in_terminals {T : Finset V} {a b : V} (ha : a ∈ T) (hb : b ∈ T) :
    ({a,b} : Finset V) ⊆ T := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> assumption

/-- Restoring a positive-weight spoke with a positive triple correction
forces strictness even with additional terminals. -/
theorem N_pos_of_spoke_correction (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} {a b c : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hg : G.src g ∉ T ∨ G.dst g ∉ T) (ht : 0 < w g)
    (h₀ : 0 ≤ N G (Function.update w g 0) T a b c)
    (h₁ : 0 ≤ N (contract G g) (fun e => w e.val) (T.image (contractVertex G g))
      (contractVertex G g a) (contractVertex G g b) (contractVertex G g c))
    (hcor : let W₀ := W G (Function.update w g 0) T
      let W₁ := spokeContractW G g w T
      let delta := fun i j => spokeDelta (W₀ ∅ ∅) (W₁ ∅ ∅) (W₀ {i,j} ∅) (W₁ {i,j} ∅)
      0 < spokeE2 (delta a b) (delta a c) (delta b c)) :
    0 < N G w T a b c := by
  classical
  let w₀ := Function.update w g 0
  let W₀ := W G w₀ T
  let W₁ := spokeContractW G g w T
  have hw₀ : ∀ e, 0 ≤ w₀ e := by
    intro e
    by_cases h : e = g <;> simp [w₀, h, hw]
  have hD₀ : 0 < W₀ ∅ ∅ := separated_mass_pos G w₀ T hw₀
  have hD₁ : 0 < W₁ ∅ ∅ := spokeContractW_discrete_pos G g w hw T
  have base : 0 ≤ tripleSpokeExcess (W₀ ∅ ∅) (W₀ {a,b} ∅) (W₀ {a,c} ∅)
      (W₀ {b,c} ∅) (W₀ {a,b,c} ∅) / W₀ ∅ ∅ := by
    apply div_nonneg _ hD₀.le
    exact h₀
  have contracted : 0 ≤ tripleSpokeExcess (W₁ ∅ ∅) (W₁ {a,b} ∅) (W₁ {a,c} ∅)
      (W₁ {b,c} ∅) (W₁ {a,b,c} ∅) / W₁ ∅ ∅ := by
    apply div_nonneg _ hD₁.le
    rw [contracted_triple_excess_eq]
    exact h₁
  have hAbc : ({a,b,c} : Finset V) ⊆ T := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have update (A B : Finset V) (hA : A ⊆ T) (hB : B ⊆ T) :
      W G w T A B = W₀ A B + w g * W₁ A B := by
    simpa only [Function.update_eq_self, W₀, W₁, w₀, spokeContractW] using
      W_update_contract G g w T A B hA hB (contractVertex_injOn G g hg) (w g)
  have hpos := tripleSpokeExcess_update_pos hD₀ hD₁ ht base contracted hcor
  have hnum := (div_pos_iff_of_pos_right (add_pos_of_pos_of_nonneg hD₀ (mul_nonneg ht.le hD₁.le))).mp hpos
  unfold N
  dsimp only
  rw [update ∅ ∅ (by simp) (by simp), update {a,b} ∅ (pair_in_terminals ha hb) (by simp),
    update {a,c} ∅ (pair_in_terminals ha hc) (by simp),
    update {b,c} ∅ (pair_in_terminals hb hc) (by simp), update {a,b,c} ∅ hAbc (by simp)]
  exact hnum

/-- Restoring a positive-weight spoke with a negative two-pair correction
forces strictness of the two-pair excess. -/
theorem P_pos_of_spoke_correction (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {T : Finset V} {a b c d : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hg : G.src g ∉ T ∨ G.dst g ∉ T) (ht : 0 < w g)
    (h₀ : 0 ≤ P G (Function.update w g 0) T a b c d)
    (h₁ : 0 ≤ P (contract G g) (fun e => w e.val) (T.image (contractVertex G g))
      (contractVertex G g a) (contractVertex G g b) (contractVertex G g c) (contractVertex G g d))
    (hcor : let W₀ := W G (Function.update w g 0) T
      let W₁ := spokeContractW G g w T
      let delta := fun i j => spokeDelta (W₀ ∅ ∅) (W₁ ∅ ∅) (W₀ {i,j} ∅) (W₁ {i,j} ∅)
      delta a b * delta c d < 0) :
    0 < P G w T a b c d := by
  classical
  let w₀ := Function.update w g 0
  let W₀ := W G w₀ T
  let W₁ := spokeContractW G g w T
  have hw₀ : ∀ e, 0 ≤ w₀ e := by
    intro e
    by_cases h : e = g <;> simp [w₀, h, hw]
  have hD₀ : 0 < W₀ ∅ ∅ := separated_mass_pos G w₀ T hw₀
  have hD₁ : 0 < W₁ ∅ ∅ := spokeContractW_discrete_pos G g w hw T
  have base : 0 ≤ twoPairSpokeExcess (W₀ ∅ ∅) (W₀ {a,b} ∅) (W₀ {c,d} ∅)
      (W₀ {a,b} {c,d}) / W₀ ∅ ∅ := div_nonneg h₀ hD₀.le
  have contracted : 0 ≤ twoPairSpokeExcess (W₁ ∅ ∅) (W₁ {a,b} ∅) (W₁ {c,d} ∅)
      (W₁ {a,b} {c,d}) / W₁ ∅ ∅ := by
    apply div_nonneg _ hD₁.le
    rw [contracted_twoPair_excess_eq]
    exact h₁
  have update (A B : Finset V) (hA : A ⊆ T) (hB : B ⊆ T) :
      W G w T A B = W₀ A B + w g * W₁ A B := by
    simpa only [Function.update_eq_self, W₀, W₁, w₀, spokeContractW] using
      W_update_contract G g w T A B hA hB (contractVertex_injOn G g hg) (w g)
  have hpos := twoPairSpokeExcess_update_pos hD₀ hD₁ ht base contracted hcor
  have hnum := (div_pos_iff_of_pos_right (add_pos_of_pos_of_nonneg hD₀ (mul_nonneg ht.le hD₁.le))).mp hpos
  unfold P
  rw [update ∅ ∅ (by simp) (by simp), update {a,b} ∅ (pair_in_terminals ha hb) (by simp),
    update {c,d} ∅ (pair_in_terminals hc hd) (by simp),
    update {a,b} {c,d} (pair_in_terminals ha hb) (pair_in_terminals hc hd)]
  exact hnum

end ForestCorrelations
