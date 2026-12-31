import GeneralDeltaChallenges.RepairPinned
import GeneralDeltaIP.RepairBasics.Results

/-! # Bounding three detecting lists by the distance to a pair-generated space -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Function Module Binary
open scoped Classical

theorem kernelSum : KernelSum := by
  intro M _ W B gen apart
  refine gen.trans (Submodule.span_le.mpr ?_)
  intro x hx
  have miss : ∃ i, zeroOn (B i) x := by
    by_contra fail
    have hit (i) : ∃ j ∈ B i, x j ≠ 0 := by
      by_contra! zero
      exact fail ⟨i,zero⟩
    choose f mem nz using hit
    have inj : Injective f := by
      intro i j eq
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
    have sub : Set.range f ⊆ support x := by
      rintro _ ⟨i,rfl⟩
      exact nz i
    have bound := (Set.ncard_le_ncard sub).trans hx.2
    rw [Set.ncard_range_of_injective inj,Nat.card_fin] at bound
    exact (by decide : ¬3 ≤ 2) bound
  obtain ⟨i,zero⟩ := miss
  have mem : x ∈ center W (B i) := mem_cut.mpr ⟨hx.1,zero⟩
  fin_cases i
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left mem)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right mem)
  exact Submodule.mem_sup_right mem

theorem witnessBound : WitnessBound := by
  rintro M _ U k ⟨B,apart,good⟩ ⟨W,gen,dist⟩
  let K (i : Fin 3) := center W (B i)
  -- Each kernel in W misses the intersection because its list detects U.
  have small (i) : finrank (ZMod 2) ↥(U ⊓ W) + finrank (ZMod 2) (K i) ≤
      finrank (ZMod 2) W := by
    have zero : (U ⊓ W) ⊓ K i = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact (good i).2 x hx.1.1 (mem_cut.mp hx.2).2
    rw [← Submodule.finrank_sup_add_finrank_inf_eq,zero,finrank_bot,add_zero]
    exact Submodule.finrank_mono (sup_le inf_le_right (cut_le W _))
  have cover : W ≤ K 0 ⊔ K 1 ⊔ K 2 := kernelSum W B gen apart
  have first := Submodule.finrank_sup_add_finrank_inf_eq (K 0) (K 1)
  have second := Submodule.finrank_sup_add_finrank_inf_eq (K 0 ⊔ K 1) (K 2)
  have bound := (Submodule.finrank_mono cover).trans (Nat.le.intro second)
  have h₀ := small 0
  have h₁ := small 1
  have h₂ := small 2
  unfold distance at dist
  omega

end GroupOptimization.GeneralDeltaIP.PairRepair
