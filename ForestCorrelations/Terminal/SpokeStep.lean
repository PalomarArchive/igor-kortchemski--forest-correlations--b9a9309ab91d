module

public import ForestCorrelations.Forest.Contract
public import ForestCorrelations.Terminal.SpokeAlgebra
import all ForestCorrelations.Terminal.SpokeAlgebra
import Mathlib.Tactic.Positivity

/-!
# One exact spoke step for terminal partition masses

This is the graph specialization of the finite updates in `SpokeAlgebra`.
It implements the deletion/contraction notation of Section 5 of the roadmap:
the subscript zero means weight zero and the subscript one means the graph
with the spoke contracted.  The response-matrix estimates needed to supply
the correction hypotheses are deliberately kept separate.
-/

public section

namespace ForestCorrelations

open scoped Classical

universe u v

/-- A partition mass on the contracted graph, with its terminal and block
sets transported by the contraction map. -/
noncomputable def spokeContractW {V : Type u} {E : Type v} (G : Network V E)
    (g : E) [Fintype (ContractLabel G g)] (w : E → ℝ) (T A B : Finset V) : ℝ :=
  W (contract G g) (fun e => w e.val) (T.image (contractVertex G g))
    (A.image (contractVertex G g)) (B.image (contractVertex G g))

private theorem conn_empty_eq {V : Type u} {E : Type v} (G : Network V E)
    (x y : V) : Conn G (∅ : Finset E) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact (Finset.notMem_empty _ h.choose_spec.1).elim
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact conn_refl G ∅ _

/-- The empty forest gives mass at least one to the completely discrete
partition, for every terminal set. -/
theorem W_discrete_pos {V : Type u} {E : Type v} [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (T : Finset V) :
    0 < W G w T ∅ ∅ := by
  apply lt_of_lt_of_le zero_lt_one
  apply one_le_mass G w hw
  intro i _ j _
  simp only [Finset.notMem_empty, and_false, or_false, conn_empty_eq]

/-- In particular, the contracted discrete mass in a spoke update is
strictly positive, again by the empty forest. -/
theorem spokeContractW_discrete_pos {V : Type u} {E : Type v} (G : Network V E)
    (g : E) [Fintype (ContractLabel G g)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (T : Finset V) : 0 < spokeContractW G g w T ∅ ∅ := by
  exact W_discrete_pos (contract G g) (fun e => w e.val) (fun e => hw e.val)
    (T.image (contractVertex G g))

private theorem update_zero_nonneg {E : Type v} (w : E → ℝ) (g : E)
    (hw : ∀ e, 0 ≤ w e) : ∀ e, 0 ≤ Function.update w g 0 e := by
  intro e
  by_cases h : e = g
  · subst e
    simp
  · simp [Function.update_of_ne h, hw e]

variable {V : Type u} {E : Type v} [Fintype E]

private theorem N_eq_tripleSpokeExcess (G : Network V E) (w : E → ℝ)
    (T : Finset V) (a b c : V) :
    N G w T a b c = tripleSpokeExcess (W G w T ∅ ∅) (W G w T {a,b} ∅)
      (W G w T {a,c} ∅) (W G w T {b,c} ∅) (W G w T {a,b,c} ∅) := by
  unfold N tripleSpokeExcess
  rfl

private theorem P_eq_twoPairSpokeExcess (G : Network V E) (w : E → ℝ)
    (T : Finset V) (a b c d : V) :
    P G w T a b c d = twoPairSpokeExcess (W G w T ∅ ∅) (W G w T {a,b} ∅)
      (W G w T {c,d} ∅) (W G w T {a,b} {c,d}) := by
  unfold P twoPairSpokeExcess
  rfl

/-- The exact affine update of the three-terminal excess numerator. -/
theorem N_update_contract (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (a b c : V)
    (hg : G.src g ∉ ({a,b,c} : Finset V) ∨ G.dst g ∉ ({a,b,c} : Finset V)) (t : ℝ) :
    N G (Function.update w g t) {a,b,c} a b c =
      tripleSpokeExcess
        (W G (Function.update w g 0) {a,b,c} ∅ ∅ + t * spokeContractW G g w {a,b,c} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c} {a,b} ∅ +
          t * spokeContractW G g w {a,b,c} {a,b} ∅)
        (W G (Function.update w g 0) {a,b,c} {a,c} ∅ +
          t * spokeContractW G g w {a,b,c} {a,c} ∅)
        (W G (Function.update w g 0) {a,b,c} {b,c} ∅ +
          t * spokeContractW G g w {a,b,c} {b,c} ∅)
        (W G (Function.update w g 0) {a,b,c} {a,b,c} ∅ +
          t * spokeContractW G g w {a,b,c} {a,b,c} ∅) := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c} ∅ ∅ (by simp) (by simp) hinj t
  have hab := W_update_contract G g w {a,b,c} {a,b} ∅ (by simp) (by simp) hinj t
  have hac := W_update_contract G g w {a,b,c} {a,c} ∅ (by simp) (by simp) hinj t
  have hbc := W_update_contract G g w {a,b,c} {b,c} ∅ (by simp) (by simp) hinj t
  have ht := W_update_contract G g w {a,b,c} {a,b,c} ∅ (by simp) (by simp) hinj t
  unfold N
  dsimp only
  rw [hD, hab, hac, hbc, ht]
  simp only [spokeContractW, tripleSpokeExcess, Finset.image_empty]

/-- The exact affine update of the two-pair excess numerator. -/
theorem P_update_contract (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (a b c d : V)
    (hg : G.src g ∉ ({a,b,c,d} : Finset V) ∨ G.dst g ∉ ({a,b,c,d} : Finset V))
    (t : ℝ) :
    P G (Function.update w g t) {a,b,c,d} a b c d =
      twoPairSpokeExcess
        (W G (Function.update w g 0) {a,b,c,d} ∅ ∅ + t * spokeContractW G g w {a,b,c,d} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c,d} {a,b} ∅ +
          t * spokeContractW G g w {a,b,c,d} {a,b} ∅)
        (W G (Function.update w g 0) {a,b,c,d} {c,d} ∅ +
          t * spokeContractW G g w {a,b,c,d} {c,d} ∅)
        (W G (Function.update w g 0) {a,b,c,d} {a,b} {c,d} +
          t * spokeContractW G g w {a,b,c,d} {a,b} {c,d}) := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c,d} ∅ ∅ (by simp) (by simp) hinj t
  have hab := W_update_contract G g w {a,b,c,d} {a,b} ∅ (by simp) (by simp) hinj t
  have hcdT : ({c,d} : Finset V) ⊆ {a,b,c,d} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  have hcd := W_update_contract G g w {a,b,c,d} {c,d} ∅ hcdT (by simp) hinj t
  have ht := W_update_contract G g w {a,b,c,d} {a,b} {c,d} (by simp) hcdT hinj t
  unfold P
  rw [hD, hab, hcd, ht]
  simp only [spokeContractW, twoPairSpokeExcess, Finset.image_empty]

/-- Exact normalized three-terminal update, matching Section 5 of the
roadmap.  Both denominators `D₀` and `D₁` are positive by the empty forest. -/
theorem N_div_update_contract (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c : V)
    (hg : G.src g ∉ ({a,b,c} : Finset V) ∨ G.dst g ∉ ({a,b,c} : Finset V))
    {t : ℝ} (ht : 0 ≤ t) :
    N G (Function.update w g t) {a,b,c} a b c /
        W G (Function.update w g t) {a,b,c} ∅ ∅ =
      tripleSpokeExcess
          (W G (Function.update w g 0) {a,b,c} ∅ ∅)
          (W G (Function.update w g 0) {a,b,c} {a,b} ∅)
          (W G (Function.update w g 0) {a,b,c} {a,c} ∅)
          (W G (Function.update w g 0) {a,b,c} {b,c} ∅)
          (W G (Function.update w g 0) {a,b,c} {a,b,c} ∅) /
        W G (Function.update w g 0) {a,b,c} ∅ ∅ +
      t * (tripleSpokeExcess
          (spokeContractW G g w {a,b,c} ∅ ∅)
          (spokeContractW G g w {a,b,c} {a,b} ∅)
          (spokeContractW G g w {a,b,c} {a,c} ∅)
          (spokeContractW G g w {a,b,c} {b,c} ∅)
          (spokeContractW G g w {a,b,c} {a,b,c} ∅) /
        spokeContractW G g w {a,b,c} ∅ ∅) +
      spokeFactor (W G (Function.update w g 0) {a,b,c} ∅ ∅)
        (spokeContractW G g w {a,b,c} ∅ ∅) t *
        spokeE2
          (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
            (spokeContractW G g w {a,b,c} ∅ ∅)
            (W G (Function.update w g 0) {a,b,c} {a,b} ∅)
            (spokeContractW G g w {a,b,c} {a,b} ∅))
          (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
            (spokeContractW G g w {a,b,c} ∅ ∅)
            (W G (Function.update w g 0) {a,b,c} {a,c} ∅)
            (spokeContractW G g w {a,b,c} {a,c} ∅))
          (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
            (spokeContractW G g w {a,b,c} ∅ ∅)
            (W G (Function.update w g 0) {a,b,c} {b,c} ∅)
            (spokeContractW G g w {a,b,c} {b,c} ∅)) := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c} ∅ ∅ (by simp) (by simp) hinj t
  simp only [Finset.image_empty] at hD
  change W G (Function.update w g t) {a,b,c} ∅ ∅ =
    W G (Function.update w g 0) {a,b,c} ∅ ∅ + t * spokeContractW G g w {a,b,c} ∅ ∅ at hD
  have h₀ := W_discrete_pos G (Function.update w g 0) (update_zero_nonneg w g hw) {a,b,c}
  have h₁ := spokeContractW_discrete_pos G g w hw ({a,b,c} : Finset V)
  rw [N_update_contract G g w a b c hg t, hD]
  exact tripleSpokeExcess_update _ _ _ _ _ _ _ _ _ _ _ h₀.ne' h₁.ne'
    (by positivity)

/-- Exact normalized two-pair update, again with both discrete denominators
positive from the empty forest. -/
theorem P_div_update_contract (G : Network V E) (g : E) [Fintype (ContractLabel G g)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c d : V)
    (hg : G.src g ∉ ({a,b,c,d} : Finset V) ∨ G.dst g ∉ ({a,b,c,d} : Finset V))
    {t : ℝ} (ht : 0 ≤ t) :
    P G (Function.update w g t) {a,b,c,d} a b c d /
        W G (Function.update w g t) {a,b,c,d} ∅ ∅ =
      twoPairSpokeExcess
          (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
          (W G (Function.update w g 0) {a,b,c,d} {a,b} ∅)
          (W G (Function.update w g 0) {a,b,c,d} {c,d} ∅)
          (W G (Function.update w g 0) {a,b,c,d} {a,b} {c,d}) /
        W G (Function.update w g 0) {a,b,c,d} ∅ ∅ +
      t * (twoPairSpokeExcess
          (spokeContractW G g w {a,b,c,d} ∅ ∅)
          (spokeContractW G g w {a,b,c,d} {a,b} ∅)
          (spokeContractW G g w {a,b,c,d} {c,d} ∅)
          (spokeContractW G g w {a,b,c,d} {a,b} {c,d}) /
        spokeContractW G g w {a,b,c,d} ∅ ∅) -
      spokeFactor (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
        (spokeContractW G g w {a,b,c,d} ∅ ∅) t *
        spokeDelta (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
          (spokeContractW G g w {a,b,c,d} ∅ ∅)
          (W G (Function.update w g 0) {a,b,c,d} {a,b} ∅)
          (spokeContractW G g w {a,b,c,d} {a,b} ∅) *
        spokeDelta (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
          (spokeContractW G g w {a,b,c,d} ∅ ∅)
          (W G (Function.update w g 0) {a,b,c,d} {c,d} ∅)
          (spokeContractW G g w {a,b,c,d} {c,d} ∅) := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c,d} ∅ ∅ (by simp) (by simp) hinj t
  simp only [Finset.image_empty] at hD
  change W G (Function.update w g t) {a,b,c,d} ∅ ∅ =
    W G (Function.update w g 0) {a,b,c,d} ∅ ∅ + t * spokeContractW G g w {a,b,c,d} ∅ ∅ at hD
  have h₀ := W_discrete_pos G (Function.update w g 0) (update_zero_nonneg w g hw) {a,b,c,d}
  have h₁ := spokeContractW_discrete_pos G g w hw ({a,b,c,d} : Finset V)
  rw [P_update_contract G g w a b c d hg t, hD]
  simpa only [sub_eq_add_neg] using
    (twoPairSpokeExcess_update _ _ _ _ _ _ _ _ _ h₀.ne' h₁.ne' (by positivity))

/-- Weak graph-level one-step triple inequality.  The correction sign is
kept explicit so the response-matrix proof can be supplied independently. -/
theorem N_div_update_contract_nonneg (G : Network V E) (g : E)
    [Fintype (ContractLabel G g)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c : V)
    (hg : G.src g ∉ ({a,b,c} : Finset V) ∨ G.dst g ∉ ({a,b,c} : Finset V))
    {t : ℝ} (ht : 0 ≤ t)
    (h₀ : 0 ≤ N G (Function.update w g 0) {a,b,c} a b c /
      W G (Function.update w g 0) {a,b,c} ∅ ∅)
    (h₁ : 0 ≤ tripleSpokeExcess
      (spokeContractW G g w {a,b,c} ∅ ∅)
      (spokeContractW G g w {a,b,c} {a,b} ∅)
      (spokeContractW G g w {a,b,c} {a,c} ∅)
      (spokeContractW G g w {a,b,c} {b,c} ∅)
      (spokeContractW G g w {a,b,c} {a,b,c} ∅) /
      spokeContractW G g w {a,b,c} ∅ ∅)
    (hcorr : 0 ≤ spokeE2
      (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
        (spokeContractW G g w {a,b,c} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c} {a,b} ∅)
        (spokeContractW G g w {a,b,c} {a,b} ∅))
      (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
        (spokeContractW G g w {a,b,c} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c} {a,c} ∅)
        (spokeContractW G g w {a,b,c} {a,c} ∅))
      (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
        (spokeContractW G g w {a,b,c} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c} {b,c} ∅)
        (spokeContractW G g w {a,b,c} {b,c} ∅))) :
    0 ≤ N G (Function.update w g t) {a,b,c} a b c /
      W G (Function.update w g t) {a,b,c} ∅ ∅ := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c} ∅ ∅ (by simp) (by simp) hinj t
  rw [N_update_contract G g w a b c hg t, hD]
  apply tripleSpokeExcess_update_nonneg
      (W_discrete_pos G (Function.update w g 0) (update_zero_nonneg w g hw) {a,b,c})
      (spokeContractW_discrete_pos G g w hw {a,b,c}) ht
  · rw [N_eq_tripleSpokeExcess] at h₀
    exact h₀
  · exact h₁
  · exact hcorr

/-- Strict graph-level one-step triple inequality from a strictly positive
response correction. -/
theorem N_div_update_contract_pos (G : Network V E) (g : E)
    [Fintype (ContractLabel G g)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c : V)
    (hg : G.src g ∉ ({a,b,c} : Finset V) ∨ G.dst g ∉ ({a,b,c} : Finset V))
    {t : ℝ} (ht : 0 < t)
    (h₀ : 0 ≤ N G (Function.update w g 0) {a,b,c} a b c /
      W G (Function.update w g 0) {a,b,c} ∅ ∅)
    (h₁ : 0 ≤ tripleSpokeExcess
      (spokeContractW G g w {a,b,c} ∅ ∅)
      (spokeContractW G g w {a,b,c} {a,b} ∅)
      (spokeContractW G g w {a,b,c} {a,c} ∅)
      (spokeContractW G g w {a,b,c} {b,c} ∅)
      (spokeContractW G g w {a,b,c} {a,b,c} ∅) /
      spokeContractW G g w {a,b,c} ∅ ∅)
    (hcorr : 0 < spokeE2
      (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
        (spokeContractW G g w {a,b,c} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c} {a,b} ∅)
        (spokeContractW G g w {a,b,c} {a,b} ∅))
      (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
        (spokeContractW G g w {a,b,c} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c} {a,c} ∅)
        (spokeContractW G g w {a,b,c} {a,c} ∅))
      (spokeDelta (W G (Function.update w g 0) {a,b,c} ∅ ∅)
        (spokeContractW G g w {a,b,c} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c} {b,c} ∅)
        (spokeContractW G g w {a,b,c} {b,c} ∅))) :
    0 < N G (Function.update w g t) {a,b,c} a b c /
      W G (Function.update w g t) {a,b,c} ∅ ∅ := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c} ∅ ∅ (by simp) (by simp) hinj t
  rw [N_update_contract G g w a b c hg t, hD]
  apply tripleSpokeExcess_update_pos
      (W_discrete_pos G (Function.update w g 0) (update_zero_nonneg w g hw) {a,b,c})
      (spokeContractW_discrete_pos G g w hw {a,b,c}) ht
  · rw [N_eq_tripleSpokeExcess] at h₀
    exact h₀
  · exact h₁
  · exact hcorr

/-- Weak graph-level one-step two-pair inequality. -/
theorem P_div_update_contract_nonpos_correction (G : Network V E) (g : E)
    [Fintype (ContractLabel G g)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c d : V)
    (hg : G.src g ∉ ({a,b,c,d} : Finset V) ∨ G.dst g ∉ ({a,b,c,d} : Finset V))
    {t : ℝ} (ht : 0 ≤ t)
    (h₀ : 0 ≤ P G (Function.update w g 0) {a,b,c,d} a b c d /
      W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
    (h₁ : 0 ≤ twoPairSpokeExcess
      (spokeContractW G g w {a,b,c,d} ∅ ∅)
      (spokeContractW G g w {a,b,c,d} {a,b} ∅)
      (spokeContractW G g w {a,b,c,d} {c,d} ∅)
      (spokeContractW G g w {a,b,c,d} {a,b} {c,d}) /
      spokeContractW G g w {a,b,c,d} ∅ ∅)
    (hcorr : spokeDelta (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
        (spokeContractW G g w {a,b,c,d} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c,d} {a,b} ∅)
        (spokeContractW G g w {a,b,c,d} {a,b} ∅) *
      spokeDelta (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
        (spokeContractW G g w {a,b,c,d} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c,d} {c,d} ∅)
        (spokeContractW G g w {a,b,c,d} {c,d} ∅) ≤ 0) :
    0 ≤ P G (Function.update w g t) {a,b,c,d} a b c d /
      W G (Function.update w g t) {a,b,c,d} ∅ ∅ := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c,d} ∅ ∅ (by simp) (by simp) hinj t
  rw [P_update_contract G g w a b c d hg t, hD]
  apply twoPairSpokeExcess_update_nonneg
      (W_discrete_pos G (Function.update w g 0) (update_zero_nonneg w g hw) {a,b,c,d})
      (spokeContractW_discrete_pos G g w hw {a,b,c,d}) ht
  · rw [P_eq_twoPairSpokeExcess] at h₀
    exact h₀
  · exact h₁
  · exact hcorr

/-- Strict graph-level one-step two-pair inequality from a strictly negative
response-correction product. -/
theorem P_div_update_contract_neg_correction (G : Network V E) (g : E)
    [Fintype (ContractLabel G g)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c d : V)
    (hg : G.src g ∉ ({a,b,c,d} : Finset V) ∨ G.dst g ∉ ({a,b,c,d} : Finset V))
    {t : ℝ} (ht : 0 < t)
    (h₀ : 0 ≤ P G (Function.update w g 0) {a,b,c,d} a b c d /
      W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
    (h₁ : 0 ≤ twoPairSpokeExcess
      (spokeContractW G g w {a,b,c,d} ∅ ∅)
      (spokeContractW G g w {a,b,c,d} {a,b} ∅)
      (spokeContractW G g w {a,b,c,d} {c,d} ∅)
      (spokeContractW G g w {a,b,c,d} {a,b} {c,d}) /
      spokeContractW G g w {a,b,c,d} ∅ ∅)
    (hcorr : spokeDelta (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
        (spokeContractW G g w {a,b,c,d} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c,d} {a,b} ∅)
        (spokeContractW G g w {a,b,c,d} {a,b} ∅) *
      spokeDelta (W G (Function.update w g 0) {a,b,c,d} ∅ ∅)
        (spokeContractW G g w {a,b,c,d} ∅ ∅)
        (W G (Function.update w g 0) {a,b,c,d} {c,d} ∅)
        (spokeContractW G g w {a,b,c,d} {c,d} ∅) < 0) :
    0 < P G (Function.update w g t) {a,b,c,d} a b c d /
      W G (Function.update w g t) {a,b,c,d} ∅ ∅ := by
  have hinj := contractVertex_injOn G g hg
  have hD := W_update_contract G g w {a,b,c,d} ∅ ∅ (by simp) (by simp) hinj t
  rw [P_update_contract G g w a b c d hg t, hD]
  apply twoPairSpokeExcess_update_pos
      (W_discrete_pos G (Function.update w g 0) (update_zero_nonneg w g hw) {a,b,c,d})
      (spokeContractW_discrete_pos G g w hw {a,b,c,d}) ht
  · rw [P_eq_twoPairSpokeExcess] at h₀
    exact h₀
  · exact h₁
  · exact hcorr

end ForestCorrelations
