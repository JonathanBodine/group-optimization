import GeneralDeltaIP.CellMinor.Merge

/-! # Clearing the public image of discarded private words

Split a word vanishing on the retained labels into its cell pieces.
A nonzero public reading is already nonzero on one of these pieces.
Its even parity and the three-vertex bound allow one pair elimination.
-/

namespace GroupOptimization.GeneralDeltaIP.Pair.CellMinor

open Function Binary Finset
open scoped Classical

variable {ι V C : Type} [Fintype C] [Fintype V]
    {A : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)} {S : Set ι}

private theorem find_pair (h : Cells A tag f) {x : ι → ZMod 2} (hx : x ∈ A)
    (hs : restrictCoords (ZMod 2) S x = 0) (hne : f x ≠ 0) :
    ∃ y ∈ A, restrictCoords (ZMod 2) S y = 0 ∧
      Nat.card (support (f y)) ≤ 2 ∧ ∃ u, f y u ≠ 0 := by
  let part := fun c : C ↦ (tag ⁻¹' {c}).indicator x
  have add : ∑ c, part c = x := by
    funext i
    simp only [Finset.sum_apply]
    rw [sum_eq_single (tag i)]
    · exact Set.indicator_of_mem (show i ∈ tag ⁻¹' {tag i} from rfl) x
    · exact fun c _ hn ↦ Set.indicator_of_notMem (fun hi ↦ hn (Eq.symm hi)) _
    simp
  have some : ∃ c, f (part c) ≠ 0 := by
    by_contra! all
    apply hne
    rw [← add,map_sum]
    exact sum_eq_zero fun i _ ↦ all i
  obtain ⟨c,hc⟩ := some
  have hy := h.1 {c} x hx
  refine ⟨part c,hy,?_,support_le_two (h.2.1 _ hy) ?_,Function.ne_iff.mp hc⟩
  · funext i
    have zero : x i = 0 := congrFun hs i
    simp [part,Set.indicator,zero]
  obtain ⟨W,hw,sub⟩ := h.2.2 c
  apply le_trans _ hw
  refine Set.ncard_le_ncard ?_
  apply sub _ hy
  intro i hi
  exact by_contra fun hn ↦ hi (Set.indicator_of_notMem hn _)

/-- Eliminate pairs until the public map factors through the retained
coordinates on the private domain. The projected kernel is unchanged. -/
theorem clear (h : Cells A tag f) (S : Set ι) :
    ∃ g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2), Cells A tag g ∧
      (∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → g x = 0) ∧
      project (A ⊓ LinearMap.ker g) S = project (A ⊓ LinearMap.ker f) S := by
  suffices aux : ∀ T : Finset V, (∀ v ∉ T, ∀ x, f x v = 0) →
      ∃ g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2), Cells A tag g ∧
        (∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → g x = 0) ∧
        project (A ⊓ LinearMap.ker g) S = project (A ⊓ LinearMap.ker f) S from
    aux univ (by simp)
  intro T
  induction T using Finset.strongInductionOn generalizing f with
  | _ T ih =>
    intro hz
    by_cases done : ∀ x ∈ A, restrictCoords (ZMod 2) S x = 0 → f x = 0
    · exact ⟨f,h,done,rfl⟩
    push Not at done
    obtain ⟨x,hx,hs,hn⟩ := done
    obtain ⟨y,hy,he,pair,u,hu⟩ := find_pair h hx hs hn
    have mem : u ∈ T := by_contra fun hm ↦ hu (hz u hm y)
    have zero : ∀ v ∉ T.erase u, ∀ w, merge f y u w v = 0 := by
      intro v hv w
      by_cases eq : v = u
      · exact eq.symm ▸ merge_zero hu w
      have out : v ∉ T := fun hin ↦ hv (mem_erase.mpr ⟨eq,hin⟩)
      simp [merge_apply,hz v out]
    obtain ⟨g,hg,kill,eq⟩ := ih _ (erase_ssubset mem) (cells_merge h hy hu pair) zero
    exact ⟨g,hg,kill,eq.trans (project_merge hy he u)⟩

end GroupOptimization.GeneralDeltaIP.Pair.CellMinor
