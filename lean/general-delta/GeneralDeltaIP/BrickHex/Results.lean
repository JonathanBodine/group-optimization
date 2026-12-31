import GeneralDeltaChallenges.BrickHex
import GeneralDeltaIP.Binary.Duality

/-! # Binary cycles on vertex-separated hexagons -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Relations Function Finset Subdivision
open scoped Classical

variable {I J V C : Type} {a z : I → V} {e : J → Fin 6 → I} {v : J → Fin 6 → V}
    {c : J → C} (h : Hexagons a z e v c)

include h

private theorem edge (j : J) (u : Bits V) (i : Fin 6) :
    diff (ZMod 2) a z u (e j i) = u (v j (i+1)) - u (v j i) := by
  change u (z (e j i)) - u (a (e j i)) = _
  rcases h.around j i with ⟨ha,hz⟩ | ⟨ha,hz⟩
  · rw [ha,hz]
  rw [ha,hz]
  exact (by decide : ∀ x y : ZMod 2, x - y = y - x) _ _

variable [Fintype I]

private theorem six (j : J) (g : Bits I) (zero : ∀ x ∉ Set.range (e j), g x = 0) :
    (∑ x, g x) = ∑ i, g (e j i) := by
  rw [← sum_image (h.edges j).injOn]
  apply (sum_subset (subset_univ _) _).symm
  exact fun x _ hx ↦ zero x fun ⟨i,eq⟩ ↦ hx (mem_image.mpr ⟨i,mem_univ _,eq⟩)

private theorem cycle_sum (j : J) :
    (Set.range (e j)).indicator (1 : Bits I) ∈ dual (tension (ZMod 2) a z) := by
  apply mem_dual.mpr
  rintro _ ⟨u,rfl⟩
  rw [dotProduct,six h j _ (by intro x hx; simp [hx])]
  have one (k) : (Set.range (e j)).indicator (1 : Bits I) (e j k) = 1 :=
    Set.indicator_of_mem (Set.mem_range_self k) _
  simp only [one,mul_one,edge h,sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) (fun i ↦ u (v j i))

private theorem consecutive (j : J) (y : Bits I) (hy : y ∈ dual (tension (ZMod 2) a z))
    (sub : support y ⊆ zone (fun l ↦ Set.range (e l)) c (c j)) (i : Fin 6) :
    y (e j i) = y (e j (i+1)) := by
  let u : Bits V := Pi.single (v j (i+1)) 1
  have zero (x) (hx : x ∉ Set.range (e j)) :
      diff (ZMod 2) a z u x * y x = 0 := by
    by_cases vanish : y x = 0
    · rw [vanish,mul_zero]
    obtain ⟨l,same,k,rfl⟩ := sub vanish
    have ne (r) : v l r ≠ v j (i+1) := by
      intro eq
      have hit := h.apart l j same r (i+1) eq
      exact hx ⟨k,by rw [hit]⟩
    rw [edge h]
    simp [u,ne]
  have test := mem_dual.mp hy _ ⟨u,rfl⟩
  rw [dotProduct,six h j _ zero] at test
  simp [edge h,u,Pi.single_apply,(h.vertices j).eq_iff,sub_mul,sum_sub_distrib] at test
  exact sub_eq_zero.mp test

omit h in
theorem hex : Hex := by
  intro I J V C _ a z e v c h
  refine ⟨cycle_sum h,?_,?_⟩
  · intro j l ne same
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨k,eq⟩
    have hit := congrArg a eq
    rcases h.around j i with ⟨hj,_⟩|⟨hj,_⟩ <;>
      rcases h.around l k with ⟨hl,_⟩|⟨hl,_⟩ <;>
      exact ne (h.apart j l same _ _ (hj.symm.trans (hit.symm.trans hl)))
  rintro j y hy sub _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
  have same (r : Fin 6) : y (e j 0) = y (e j r) := by
    induction r using Fin.induction with
    | zero => rfl
    | succ r ih =>
      have step := consecutive h j y hy sub r.castSucc
      rw [(by decide : ∀ q : Fin 5, q.castSucc + 1 = q.succ) r] at step
      exact ih.trans step
  exact (same i).symm.trans (same k)

end GroupOptimization.GeneralDeltaIP.Brick
