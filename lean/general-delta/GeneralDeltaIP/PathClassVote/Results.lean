import GeneralDeltaChallenges.PathClass
import GeneralDeltaIP.PathHit.Results

/-! # Recovering a common correction from disjoint paths -/

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix PathCube

private theorem vote_eq {r n : ℕ} (F : Matrix (Fin r) (Fin n) (ZMod 2))
    (E : Finset (Fin n)) (z : Bits r)
    (few : ∀ i, 2 * #{j ∈ E | F i j ≠ z i} < E.card) : vote F E = z := by
  funext i
  unfold vote
  have small := few i
  by_cases zero : z i = 0
  · rw [zero] at small
    rw [ite_eq_right (by omega),zero]
  have count := card_filter_add_card_filter_not (s := E) (fun j ↦ F i j ≠ 0)
  have bound : #{j ∈ E | ¬ F i j ≠ 0} ≤ #{j ∈ E | F i j ≠ z i} := by
    apply card_le_card
    intro j hj
    obtain ⟨mem,eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem,fun he ↦ zero (he.symm.trans (not_not.mp eq))⟩
  rw [ite_eq_left (by omega)]
  exact (by decide : ∀ x : ZMod 2, x ≠ 0 → 1 = x) _ zero

theorem oneClass : OneClass := by
  intro r n F Y path J z shift
  rcases PathHit.four Y path J with ⟨f,inside,apart⟩ | hit
  · left
    have agrees (i j) (hj : j ∈ J) (zero : Y i j = 0) : F i j = z i := by
      have eq : F i j - Y i j = z i := congrFun (shift j hj) i
      simpa [zero] using eq
    by_cases empty : ∃ j ∈ J, ∀ i, Y i j = 0
    · obtain ⟨j,hj,h⟩ := empty
      refine ⟨{j},singleton_subset_iff.mpr hj,by simp,vote_eq _ _ _ ?_⟩
      intro i
      simp [agrees i j hj (h i)]
    have inj : Function.Injective f := by
      intro a b eq
      by_contra ne
      apply empty
      refine ⟨f a,inside a,fun i ↦ ?_⟩
      by_contra nz
      exact apart a b ne ⟨i,nz,eq ▸ nz⟩
    let E := univ.image f
    have sub : E ⊆ J := by
      intro j hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      exact inside a
    have three : E.card = 3 := by simp [E,card_image_of_injective _ inj]
    refine ⟨E,sub,three.le,vote_eq _ _ _ ?_⟩
    intro i
    have small : #{j ∈ E | F i j ≠ z i} ≤ 1 := by
      apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨mj,dj⟩ := mem_filter.mp hj
      obtain ⟨mk,dk⟩ := mem_filter.mp hk
      obtain ⟨a,_,rfl⟩ := mem_image.mp mj
      obtain ⟨b,_,rfl⟩ := mem_image.mp mk
      by_contra ne
      exact apart a b (fun e ↦ ne (congrArg f e))
        ⟨i,fun h ↦ dj (agrees i _ (inside a) h),fun h ↦ dk (agrees i _ (inside b) h)⟩
    omega
  exact Or.inr hit

end GroupOptimization.GeneralDeltaIP.PathClass
