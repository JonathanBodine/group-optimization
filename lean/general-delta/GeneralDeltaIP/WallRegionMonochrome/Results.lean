import GeneralDeltaChallenges.WallRegionMask
import GeneralDeltaIP.BrickHeight.Results

/-! # A direct split cannot separate the steps of a subdivided wall -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Subdivision Wall Brick
open scoped Classical

theorem monochrome : Monochrome := by
  intro E _ U r d f S high inj eq mask
  obtain ⟨v,e,placed,drawn⟩ := place r
  let b (j : Tile r) := Set.range (e j)
  have size (j) : (b j).ncard ≤ 6 := by
    unfold b
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  obtain ⟨arr,parts⟩ := expand _ _ 6 b d f inj (meet r v e placed drawn) size
    (cover r high v e placed drawn)
  have det : Detects U (expanded f b) shade := by
    apply detect
    apply lift U (fun j ↦ Sigma.fst ⁻¹' b j) shade f inj
    rw [eq]
    exact series _ _ b shade Sigma.fst (fun i ↦ ⟨⟨i,0⟩,rfl⟩)
      (pathDual (lo r) (hi r) d) (hex _ _ e v shade (colour r v e placed drawn))
  have none : mixed (expanded f b) S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨z,hz,sub,x,hx,one,_⟩ := det S j hj
    obtain ⟨y,hy,agree⟩ := mask x hx
    have same : z ⬝ᵥ S.indicator x = z ⬝ᵥ y := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : z i = 0
      · rw [hi,zero_mul,zero_mul]
      obtain ⟨k,_,hk⟩ := sub (show i ∈ Function.support z from hi)
      rw [agree i ⟨k,hk⟩]
    rw [same,dotProduct_comm,mem_dual.mp hz y hy] at one
    exact zero_ne_one one
  have miss (A : Set E) (sparse : Sparse (expanded f b) A 0) : Set.range f ⊆ Aᶜ := by
    have empty := fewHits _ _ _ _ _ parts A _ sparse
    rintro _ ⟨k,rfl⟩ hk
    have pos : 0 < (hit (strands f) A).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨k.1,f k,⟨k,rfl,rfl⟩,hk⟩
    simp only [zero_mul] at empty
    exact pos.not_ge empty
  rcases majority _ _ _ arr S 0 (by rw [none,Set.ncard_empty]) (by omega) (by omega) with h|h
  · exact .inr (miss S h)
  exact .inl (by simpa using miss Sᶜ h)

end GroupOptimization.GeneralDeltaIP.WallRegion
