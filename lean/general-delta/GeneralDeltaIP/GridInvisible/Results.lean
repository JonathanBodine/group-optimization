import GeneralDeltaChallenges.GridCells
import GeneralDeltaIP.GridDepend.Results
import GeneralDeltaIP.GridCapacity.Results

/-! # Independent labels that are constant on every cell -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C Y L : Set E} {M : E → Set E}

/-- Pinning the other coordinates gives a dependency on the label and
exactly the part of its mask in C. -/
theorem Describes.pin_mask (h : Describes U Y L M) (C : Set E) {e : E} (he : e ∈ L) :
    Dep (center U (Y \ C)) (insert e (C ∩ M e)) := by
  obtain ⟨off,sub,dep⟩ := h e he
  have eq : insert e (M e) \ (Y \ C) = insert e (C ∩ M e) := by
    ext x
    have inside : x ∈ M e → x ∈ Y := fun hx ↦ sub hx
    have away : x = e → x ∉ Y := by rintro rfl; exact off
    simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [← eq]
  exact dep.pin _

theorem Describes.inj_mask (h : Describes U Y L M) (sub : C ⊆ Y)
    (ind : rk (center U (Y \ C)) L = L.ncard) : Set.InjOn (fun e ↦ C ∩ M e) L := by
  intro e he i hi same
  by_contra ne
  change C ∩ M e = C ∩ M i at same
  have left := h.pin_mask C he
  rw [same] at left
  have dep := left.symmDiff (h.pin_mask C hi)
  have off : e ∉ insert i (C ∩ M i) :=
    fun hit ↦ hit.elim ne fun mem ↦ (h e he).1 (sub mem.1)
  obtain ⟨T,ts,circ⟩ := dep.exists_circuit ⟨e,.inl ⟨Set.mem_insert _ _,off⟩⟩
  have incl : T ⊆ L := by
    intro x hx
    rcases ts hx with ⟨(rfl|mem),miss⟩|⟨(rfl|mem),miss⟩
    · exact he
    · exact (miss (.inr mem)).elim
    · exact hi
    exact (miss (.inr mem)).elim
  exact circ.dep.ne (Capacity.sub_ind ind incl)

theorem invisibleCount : InvisibleCount := by
  intro E _ U Y C L I M sub desc ind
  let A := {e ∈ L | ¬ Visible M I C e}
  let code (e : A) := {s : patternsAt M I C | s.val ∈ signsAt M I '' (C ∩ M e.val)}
  have incl (e i : A) (le : code e ⊆ code i) : C ∩ M e.val ⊆ C ∩ M i.val := by
    rintro x ⟨xc,xe⟩
    let s : patternsAt M I C := ⟨signsAt M I x,x,xc,rfl⟩
    obtain ⟨y,⟨yc,yi⟩,same⟩ := le (show s ∈ code e from ⟨x,⟨xc,xe⟩,rfl⟩)
    refine ⟨xc,?_⟩
    by_contra miss
    exact i.property.2 ⟨s.val,s.property,⟨y,⟨yc,same⟩,yi⟩,x,⟨xc,rfl⟩,miss⟩
  have inj : Function.Injective code := by
    intro e i eq
    exact Subtype.ext (desc.inj_mask sub ind e.property.1 i.property.1
      (Set.Subset.antisymm (incl e i eq.subset) (incl i e eq.symm.subset)))
  have bound := Fintype.card_le_of_injective code inj
  rw [Fintype.card_set] at bound
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact bound

end GroupOptimization.GeneralDeltaIP.Grid
