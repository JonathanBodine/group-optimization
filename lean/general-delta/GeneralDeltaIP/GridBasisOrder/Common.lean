import GeneralDeltaChallenges.GridBasisOrder
import GeneralDeltaIP.GridBase.Results
import GeneralDeltaIP.GridPrefix.Results
import GeneralDeltaIP.GridSample.Link
import GeneralDeltaIP.GridPrune.Results

/-! # The common basis extension of a prepared bundle -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y C : Set E} {P : Set (Set E)} {t : ℕ}

/-- Contracting a common basis extension leaves the two terminals spanning
the same space of dimension equal to the terminal size. -/
theorem common_capacity (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    capacity U X Y C = X.ncard := by
  have ind := Capacity.sub_ind first.1 (show C ⊆ X ∪ C from Set.subset_union_right)
  have left := first.1
  rw [Set.ncard_union_eq (off.mono_left Set.subset_union_left)] at left
  have span : rk U (Y ∪ C) = rk U Set.univ := last.2
  have both := Linking.mono U (show Y ∪ C ⊆ X ∪ Y ∪ C from
    Set.union_subset_union_left _ Set.subset_union_right)
  have bound := Linking.mono U (Set.subset_univ (X ∪ Y ∪ C))
  have := Outside.pin_rank U C X
  have := Outside.pin_rank U C Y
  have := Outside.pin_rank U C (X ∪ Y)
  unfold capacity overlap
  omega

/-- Each extension label can be pinned. Every exterior nonmember can be
deleted and leaves a whole basis. Preparedness therefore fixes the extension. -/
theorem Prepared.extension_eq (p : Prepared U X Y P t) (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    C = ordinary X Y P := by
  have cap := (common_capacity off first last).trans p.left
  apply Set.Subset.antisymm
  · intro e he
    rintro (xy|strand)
    · exact Set.disjoint_left.mp off xy he
    apply p.pin e strand
    have con := Capacity.connects_overlap (center U C) X Y
    rw [show overlap (center U C) X Y = t from cap] at con
    have same : center (center U {e}) C = center U C := by
      rw [← center_union,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr he)]
    exact Connects.unpin (J := C) (by rwa [same])
  intro e he
  by_contra miss
  have absent : e ∉ X ∪ Y ∪ C := fun m ↦ m.elim (fun xy ↦ he (.inl xy)) miss
  have dis : Disjoint (X ∪ Y ∪ C) {e} := Set.disjoint_singleton_right.mpr absent
  have con := connects_capacity (free U {e}) X Y C
  rw [Sample.retained_capacity U dis,cap] at con
  have sub : X ∪ C ⊆ {e}ᶜ := fun _ h ↦ Set.disjoint_left.mp dis
    (Set.union_subset_union_left _ Set.subset_union_left h)
  exact (p.drop e he con).not_ge ((show rk U (X ∪ C) = rk U Set.univ from first.2).symm.trans_le
    (Linking.mono U sub))

theorem Prepared.bases (p : Prepared U X Y P t) :
    IsBasis U (X ∪ ordinary X Y P) ∧ IsBasis U (Y ∪ ordinary X Y P) := by
  obtain ⟨C,off,ix,iy,sx,sy⟩ := commonBasis U X Y p.sep (p.left.trans p.right.symm)
    (by rw [p.left]; exact p.link)
  have first : IsBasis U (X ∪ C) := ⟨ix,by rw [Spans,rank_univ,sx]⟩
  have last : IsBasis U (Y ∪ C) := ⟨iy,by rw [Spans,rank_univ,sy]⟩
  rw [← p.extension_eq off first last]
  exact ⟨first,last⟩

theorem prepareOrder : PrepareOrder := by
  intro E _ U X Y P t p
  obtain ⟨first,last⟩ := p.bases
  suffices OrderedCuts U X Y t by
    obtain ⟨f,inj,tight⟩ := this
    exact ⟨f,p.toLinkedBundle,first,last,inj,tight⟩
  apply paddedOrder U X Y t p.sep p.link p.left p.right
  intro e he
  by_cases mem : e ∈ ⋃₀ P
  · exact Or.inr (Or.inl (p.pin e mem))
  by_cases con : Connects (free U {e}) X Y t
  · left
    have low := p.drop e (fun h ↦ h.elim he mem) con
    have one := Capacity.card U {e}
    rw [Set.ncard_singleton] at one
    have eq : cutOrder U {e} + rk U Set.univ = rk U {e} + rk U {e}ᶜ := by
      rw [rank_univ]
      exact cutOrder_add_finrank U _
    omega
  exact Or.inr (Or.inr con)

end GroupOptimization.GeneralDeltaIP.Grid
