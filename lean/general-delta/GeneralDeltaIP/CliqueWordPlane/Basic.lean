import GeneralDeltaChallenges.CliquePlane
import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.WingCost.Basic

/-! # The two fibers of erasure on a binary word plane -/

namespace GroupOptimization.GeneralDeltaIP.Clique.WordPlane

open Relations Function Block
open scoped Classical

variable {E : Type} {X : Space E} {w z x : Bits E}

theorem erase_support (w x : Bits E) :
    support (eraseWord w x) = support x \ support w := by
  ext i
  change (support w)ᶜ.indicator x i ≠ 0 ↔ x i ≠ 0 ∧ i ∉ support w
  by_cases h : i ∈ support w <;> simp [h]

theorem erase_zero (w x : Bits E) : eraseWord w x = 0 ↔ support x ⊆ support w := by
  rw [← support_eq_empty_iff,erase_support,Set.sdiff_eq_empty]

theorem tiny (hw : Pair.Elementary X w) (hx : x ∈ X) (sub : support x ⊆ support w) :
    x = 0 ∨ x = w := by
  by_cases zero : x = 0
  · exact .inl zero
  exact .inr (bits_equal (Set.Subset.antisymm sub (hw.2.2 _ hx zero sub)))

theorem mem_section :
    x ∈ center X (support w ∪ support z)ᶜ ↔
      x ∈ X ∧ support x ⊆ support w ∪ support z := by
  rw [Wing.mem_center_iff]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ by
    by_contra bad
    exact hi (h i bad),fun h i hi ↦ by
    by_contra bad
    exact hi (h bad)⟩

theorem four (hw : Pair.Elementary X w) (hz : CrossesWord X w z)
    (hx : x ∈ center X (support w ∪ support z)ᶜ) :
    x = 0 ∨ x = w ∨ x = z ∨ x = z + w := by
  obtain ⟨mem,sub⟩ := mem_section.mp hx
  have le : support (eraseWord w x) ⊆ support (eraseWord w z) := by
    rw [erase_support,erase_support]
    exact fun _ h ↦ ⟨(sub h.1).resolve_left h.2,h.2⟩
  rcases tiny hz.2.1 (Submodule.mem_map_of_mem mem) le with zero|eq
  · exact (tiny hw mem ((erase_zero _ _).mp zero)).imp_right Or.inl
  have diff : support (x-z) ⊆ support w := by
    rw [← erase_zero,map_sub,eq,sub_self]
  rcases tiny hw (X.sub_mem mem hz.1) diff with a|a
  · exact .inr (.inr (.inl (sub_eq_zero.mp a)))
  exact .inr (.inr (.inr ((sub_eq_iff_eq_add.mp a).trans (add_comm _ _))))

theorem elementary (hw : Pair.Elementary X w) (hx : x ∈ X)
    (proj : Pair.Elementary (X.map (eraseWord w)) (eraseWord w x))
    (miss : ¬ support w ⊆ support x) : Pair.Elementary X x := by
  have zero {y : Bits E} (hy : y ∈ X) (sub : support y ⊆ support x)
      (eq : eraseWord w y = 0) : y = 0 :=
    (tiny hw hy ((erase_zero _ _).mp eq)).resolve_right (fun h ↦ miss (h ▸ sub))
  refine ⟨hx,fun e ↦ proj.2.1 (by rw [e,map_zero]),?_⟩
  intro y hy ny sub
  have le : support (eraseWord w y) ⊆ support (eraseWord w x) := by
    rw [erase_support,erase_support]
    exact fun _ h ↦ ⟨sub h.1,h.2⟩
  have eq := (tiny proj (Submodule.mem_map_of_mem hy) le).resolve_left
    (fun e ↦ ny (zero hy sub e))
  have same : y = x := by
    apply sub_eq_zero.mp
    apply zero (X.sub_mem hy hx)
    · intro i h
      by_contra no
      have a : x i = 0 := not_ne_iff.mp no
      have b : y i = 0 := not_ne_iff.mp (fun t ↦ no (sub t))
      exact h (by rw [Pi.sub_apply,a,b,sub_self])
    rw [map_sub,eq,sub_self]
  exact same ▸ Set.Subset.rfl

end GroupOptimization.GeneralDeltaIP.Clique.WordPlane
