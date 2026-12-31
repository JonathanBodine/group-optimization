import GeneralDeltaChallenges.CliquePlane
import GeneralDeltaIP.CliqueScalar.Basic

/-! # Readings on the projection away from an elementary word -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Grow

open Relations Function

variable {E : Type} {X : Space E} {w z : Bits E} {g : Bits E →ₗ[ZMod 2] ZMod 2}

theorem one {i : E} (hi : i ∈ support w) : w i = 1 :=
  (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi

/-- Every reading that vanishes on the erased elementary word descends. -/
theorem descend [Fintype E] (hw : Pair.Elementary X w) (hg : g w = 0) :
    ∃ h : Bits E →ₗ[ZMod 2] ZMod 2, ∀ x ∈ X, h (eraseWord w x) = g x := by
  have kill : ∀ x ∈ X, eraseWord w x = 0 → g x = 0 := by
    intro x hx vanish
    by_cases zero : x = 0
    · rw [zero,map_zero]
    have sub : support x ⊆ support w := by
      intro i hi
      by_contra out
      exact hi ((Set.indicator_of_mem (show i ∈ (support w)ᶜ from out) x).symm.trans
        (congrFun vanish i))
    have back := hw.2.2 x hx zero sub
    have eq : x = w := by
      funext i
      by_cases hit : i ∈ support x
      · exact (one hit).trans (one (sub hit)).symm
      have miss : i ∉ support w := fun hi ↦ hit (back hi)
      simp only [mem_support,not_not] at hit miss
      rw [hit,miss]
    exact eq.symm ▸ hg
  obtain ⟨σ,hσ⟩ := Scalar.potential kill
  exact ⟨dotProductBilin (ZMod 2) (ZMod 2) σ,
    fun x hx ↦ (dotProduct_comm σ (eraseWord w x)).trans (hσ x hx).symm⟩

/-- An erased word which cannot be lifted unchanged must have both bits
on the erased support in every lift. -/
theorem mixed (hw : w ∈ X) (hz : z ∈ X) (outside : eraseWord w z ∉ X) :
    (∃ i ∈ support w, z i = 1) ∧ (∃ i ∈ support w, z i = 0) := by
  have varies (c : ZMod 2) : ∃ i ∈ support w, z i ≠ c := by
    by_contra! constant
    apply outside
    have eq : eraseWord w z = z - c • w := by
      funext i
      change (support w)ᶜ.indicator z i = z i - c * w i
      by_cases hit : i ∈ support w
      · have out : i ∉ (support w)ᶜ := fun h ↦ h hit
        rw [Set.indicator_of_notMem out,constant i hit,one hit,mul_one,sub_self]
      have zero : w i = 0 := not_not.mp hit
      rw [Set.indicator_of_mem (show i ∈ (support w)ᶜ from hit),zero,mul_zero,sub_zero]
    rw [eq]
    exact X.sub_mem hz (X.smul_mem _ hw)
  obtain ⟨i,hi,ni⟩ := varies 0
  obtain ⟨j,hj,nj⟩ := varies 1
  exact ⟨⟨i,hi,one (w := z) (i := i) ni⟩,⟨j,hj,
    (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ nj⟩⟩

end GroupOptimization.GeneralDeltaIP.Clique.Grow
