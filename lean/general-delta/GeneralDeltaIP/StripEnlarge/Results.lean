import GeneralDeltaChallenges.StripUnique
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.LinearWidth.Basic

/-! # Enlarging the observed border of a unique minor -/

namespace GroupOptimization.GeneralDeltaIP.Strip

open Binary Block Relations PairRepair

/-- A comparison on a larger border persists after imposing the same new
pins on that border and reading a subset of its coordinates. -/
private theorem compare {I : Type} {U : Space I} {S T P Q A : Set I}
    (sub : S ⊆ T) (pins : A ⊆ T) (incl : response U P T ≤ response U Q T) :
    response U (P ∪ A) S ≤ response U (Q ∪ A) S := by
  rintro _ ⟨x,hx,rfl⟩
  rw [cut_union] at hx
  obtain ⟨mem,zero⟩ := mem_cut.mp hx
  obtain ⟨y,hy,same⟩ := mem_project.mp
    (incl (show restrictCoords (ZMod 2) T x ∈ response U P T from ⟨x,mem,rfl⟩))
  have eq (i) (hi : i ∈ T) : y i = x i := congrFun same ⟨i,hi⟩
  refine ⟨y,?_,funext fun i ↦ eq i (sub i.property)⟩
  rw [cut_union]
  exact mem_cut.mpr ⟨hy,fun i hi ↦ (eq i (pins hi)).trans (zero i hi)⟩

theorem enlarge : Enlarge := by
  intro I U S C T sub unique
  refine ⟨fun i hi ↦ hi.2,?_⟩
  intro D off eq
  have lifted : response U (D ∪ (C ∩ T)) S = response U ((C \ T) ∪ (C ∩ T)) S :=
    le_antisymm (compare sub Set.inter_subset_right eq.le)
      (compare sub Set.inter_subset_right eq.ge)
  have split : (C \ T) ∪ (C ∩ T) = C := by ext; simp
  rw [split] at lifted
  have same := unique.2 _ (Set.union_subset (off.trans (Set.compl_subset_compl.mpr sub))
    (Set.inter_subset_left.trans unique.1)) lifted
  ext i
  rw [← same]
  exact ⟨fun hi ↦ ⟨.inl hi,off hi⟩, fun hi ↦ hi.1.resolve_right (fun h ↦ hi.2 h.2)⟩

theorem smallBorder : SmallBorder := by
  intro bound h
  obtain ⟨w,limit⟩ := bound (h+3) (by omega)
  refine ⟨max 3 w,?_⟩
  intro I _ U S C size unique
  by_cases big : 3 ≤ Nat.card I
  · obtain ⟨A,three,_⟩ := linearWidth_bisect U 3 big
    rw [Nat.card_coe_set_eq] at three
    have lower : 3 ≤ (S ∪ A).ncard := three ▸ Set.ncard_le_ncard Set.subset_union_right
    have upper := (Set.ncard_union_le S A).trans (Nat.add_le_add size three.le)
    exact (limit U _ _ lower upper (enlarge U S C _ Set.subset_union_left unique)).trans
      (le_max_right _ _)
  exact (linearWidth_le_card U).trans ((le_of_not_ge big).trans (le_max_left _ _))

end GroupOptimization.GeneralDeltaIP.Strip
