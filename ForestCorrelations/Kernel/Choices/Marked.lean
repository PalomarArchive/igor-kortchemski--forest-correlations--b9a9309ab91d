module

public import ForestCorrelations.Kernel.Choices.TwoPoint

/-!
# Spoke sums with a specified attachment

Forcing the chosen spoke in one component to lie in a marked set changes that
component’s factor from one plus its weight sum to the marked weight sum.
-/

public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

variable {E ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The factor on a required fiber is the weight sum of its marked labels.
Every other fiber still permits either no label or a single label. -/
theorem sum_prod_injOn_marked_fiber (L A : Finset E) (p : E → ι) (i₀ : ι) (w : E → R) :
    ∑ S ∈ L.powerset.filter (fun (S : Finset E) => Set.InjOn p (S : Set E) ∧
      ∃ e ∈ S, e ∈ A ∧ p e = i₀), ∏ e ∈ S, w e =
      (∑ e ∈ (L ∩ A).filter (fun e => p e = i₀), w e) *
        ∏ i ∈ (Finset.univ : Finset ι).erase i₀, (1 + ∑ e ∈ L.filter (fun e => p e = i), w e) := by
  classical
  let marked := (L ∩ A).filter (fun e => p e = i₀)
  let others := L.powerset.filter (fun (S : Finset E) => Set.InjOn p (S : Set E) ∧
      ∀ e ∈ S, p e ≠ i₀)
  have hm {e : E} (he : e ∈ marked) : e ∈ L ∧ e ∈ A ∧ p e = i₀ := by
    obtain ⟨hl, hp⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_inter.mp hl).1, (Finset.mem_inter.mp hl).2, hp⟩
  have ho {S : Finset E} (hS : S ∈ others) :
      S ⊆ L ∧ Set.InjOn p (S : Set E) ∧ ∀ e ∈ S, p e ≠ i₀ := by
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp hS
    exact ⟨Finset.mem_powerset.mp hs, h⟩
  have hnot {e : E} {S : Finset E} (he : e ∈ marked) (hS : S ∈ others) : e ∉ S :=
    fun heS => (ho hS).2.2 _ heS (hm he).2.2
  rw [← sum_prod_injOn_avoid_fiber L p i₀ w]
  change _ = (∑ e ∈ marked, w e) * ∑ S ∈ others, ∏ e ∈ S, w e
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product' marked others (fun e S => w e * ∏ f ∈ S, w f)]
  symm
  apply Finset.sum_bij (fun p _ => insert p.1 p.2)
  · intro j hj
    obtain ⟨he, hS⟩ := Finset.mem_product.mp hj
    obtain ⟨hSsub, hInj, hnotS⟩ := ho hS
    obtain ⟨heL, heA, heI⟩ := hm he
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset heL hSsub),
      ?_, j.1, Finset.mem_insert_self _ _, heA, heI⟩
    intro x hx y hy hxy
    rcases (Finset.mem_insert.mp hx) with rfl | hx
    · rcases (Finset.mem_insert.mp hy) with rfl | hy
      · rfl
      · exact (hnotS y hy (hxy.symm.trans heI)).elim
    · rcases (Finset.mem_insert.mp hy) with rfl | hy
      · exact (hnotS x hx (hxy.trans heI)).elim
      · exact hInj hx hy hxy
  · intro j hj k hk heq
    obtain ⟨hje, hjS⟩ := Finset.mem_product.mp hj
    obtain ⟨hke, hkS⟩ := Finset.mem_product.mp hk
    have he : j.1 = k.1 := by
      have h : j.1 ∈ insert k.1 k.2 := heq ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp h).elim id (fun h => ((ho hkS).2.2 _ h (hm hje).2.2).elim)
    have hjne : k.1 ∉ j.2 := he ▸ hnot hje hjS
    have hS : j.2 = k.2 := by
      simpa only [he, Finset.erase_insert hjne, Finset.erase_insert (hnot hke hkS)] using
        congrArg (fun S : Finset E => S.erase k.1) heq
    exact Prod.ext he hS
  · intro S hS
    obtain ⟨hsub, hInj, e, he, heA, heI⟩ := Finset.mem_filter.mp hS
    refine ⟨(e, S.erase e), Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.insert_erase he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_powerset.mp hsub) he, heA⟩, heI⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans
        (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
      · exact hInj.mono (Finset.erase_subset _ _)
      · intro f hf hp
        obtain ⟨hne, hfS⟩ := Finset.mem_erase.mp hf
        exact hne (hInj hfS he (hp.trans heI.symm))
  · intro j hj
    obtain ⟨he, hS⟩ := Finset.mem_product.mp hj
    exact (Finset.prod_insert (hnot he hS)).symm

end ForestCorrelations

end
