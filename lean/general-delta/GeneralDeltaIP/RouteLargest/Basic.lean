import GeneralDeltaChallenges.RouteEnclose

/-! # Largest first sides of minimum-order terminal enclosures -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed

/-- Among least enclosures maximize the first side. Taking the union corner
with any other least enclosure preserves the order by the opposite corner. -/
theorem largest_of_corner (corners : Corner) : Largest := by
  classical
  intro V I _ _ G C Z r full low size
  have existsLow : ∃ n, Low G C Z n := ⟨r,low⟩
  obtain ⟨S,T,encl,le⟩ := Nat.find_spec existsLow
  have least : Least G C Z S T := by
    refine ⟨encl,fun X Y h ↦ le.trans ?_⟩
    exact Nat.find_min' existsLow ⟨X,Y,h,le_rfl⟩
  let sides : Set (Set V) := {A | ∃ B, Least G C Z A B}
  obtain ⟨A,⟨B,best⟩,maximal⟩ := Set.exists_max_image sides Set.ncard sides.toFinite
    ⟨S,T,least⟩
  have bound := (best.2 S T encl).trans (le.trans (Nat.find_min' existsLow low))
  refine ⟨A,B,best,bound,?_⟩
  intro X Y other
  have small := other.2 A B best.1
  obtain ⟨join,meet,order⟩ := corners G C Z Z A B X Y full best.1 other.1 (by omega)
  rw [Set.union_self] at join
  rw [Set.inter_self] at meet
  have lower := best.2 _ _ meet
  have good : A ∪ X ∈ sides := by
    refine ⟨B ∩ Y,join,?_⟩
    intro P Q h
    exact le_trans (by omega : ((A ∪ X) ∩ (B ∩ Y)).ncard ≤ (A ∩ B).ncard)
      (best.2 P Q h)
  have same := Set.eq_of_subset_of_ncard_le Set.subset_union_left (maximal _ good)
  exact Set.subset_union_right.trans same.symm.subset

/-- A terminal outside the largest minimum enclosure can be added freely,
since any obstruction to adding it would be another minimum enclosure. -/
theorem extendFree_of_largest (greatest : Largest)
    (self : ∀ {V I : Type} [Fintype V] [Fintype I] {G : Net V} {C : I → Set V}
      {Z : Set V}, Full G C → Z.ncard < Fintype.card I → Low G C Z Z.ncard) :
    ExtendFree := by
  intro V I _ _ G C Z T full free size notLow
  obtain ⟨A,B,best,bound,maximal⟩ := greatest G C Z _ full (self full (by omega)) size
  have miss : ¬ T ⊆ A :=
    fun sub ↦ notLow ⟨A,B,⟨best.1.1,sub,best.1.2.2⟩,bound⟩
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp miss
  have fresh : x ∉ Z := fun h ↦ out (best.1.2.1 h)
  refine ⟨x,hx,fresh,?_⟩
  intro X Y enc
  by_contra! smaller
  rw [Set.ncard_insert_of_notMem fresh] at smaller
  obtain ⟨inX,sub⟩ := Set.insert_subset_iff.mp enc.2.1
  have other : Least G C Z X Y :=
    ⟨⟨enc.1,sub,enc.2.2⟩,fun P Q h ↦ (Nat.le_of_lt_succ smaller).trans (free P Q h)⟩
  exact out (maximal X Y other inX)

end GroupOptimization.GeneralDeltaIP.Routing
