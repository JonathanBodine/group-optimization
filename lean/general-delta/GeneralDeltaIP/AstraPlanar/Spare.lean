import GeneralDeltaIP.AstraPlanar.RideCycles
import GeneralDeltaIP.Paper6.TableFlow

/-! # The combined bound for cycles and zero-trace moves (12.4) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

open Flow.Trail

lemma marks_iff {V : Type} {δ : I → V → ℤ} {g : I → G} {x : G} :
    x ∈ marks δ g S ↔ ∃ T ⊆ S, (∑ i ∈ T, δ i) = 0 ∧ ∑ i ∈ T, g i = x := by
  simp only [marks,mem_image,mem_filter,mem_powerset,and_assoc]

lemma marks_quiet {V : Type} {δ : I → V → ℤ} {g : I → G}
    (h : Thin δ g S) (fl : (∑ i ∈ S, δ i) = 0)
    (sub : T ⊆ S) (zero : ∀ i ∈ T, δ i = 0) :
    (marks δ g (S \ T)).card + T.card ≤ (marks δ g S).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T ne ih =>
    have t := (insert_subset_iff.mp sub).2
    have q : ∀ j ∈ T, δ j = 0 := fun j m ↦ zero j (mem_insert_of_mem m)
    have bal : ∑ j ∈ S \ T, δ j = 0 := by rw [sum_sdiff_eq_sub t,fl,sum_eq_zero q,sub_zero]
    have dec : S \ insert i T ⊂ S \ T := by
      refine ⟨sdiff_subset_sdiff (Subset.refl S) (subset_insert _ _),?_⟩
      intro u
      exact (mem_sdiff.mp (u (mem_sdiff.mpr ⟨(insert_subset_iff.mp sub).1,ne⟩))).2
        (mem_insert_self _ _)
    have a := (h.hereditary sdiff_subset).strict bal dec
    have b := ih t q
    rw [card_insert_of_notMem ne]
    omega

/- Compare Paper6.TableCycles. No separation of the sites is used,
and the last inequality includes the charges for zero steps. -/
theorem ends (placed : ∀ j k, J.A j k = none → ∀ a, J.move j a k = 0) (h : D.Tight S z) :
    ∃ f, Endpoints D S f := by
  obtain ⟨y,conf⟩ := h.directions
  have exists_dart (l : ↥(used D S)) : ∃ d : Pair (Fin J.n), ∃ a b,
      a ≠ b ∧ D.step l = rootKey a b ∧ J.A (D.slot l) a = some d.tail ∧
        J.A (D.slot l) b = some d.head := by
    obtain ⟨a,b,ne,step⟩ := root_of_unit (conf l).1 (mem_filter.mp l.property).2
    have miss (k) (e : J.A (D.slot l) k = none) : rootKey a b k = 0 := by
      rw [← step]
      exact ((conf l).2 k).1 (placed _ _ e _)
    cases aPlaced : J.A (D.slot l) a with
    | none => simpa [rootKey,ne] using miss a aPlaced
    | some x =>
      cases bPlaced : J.A (D.slot l) b with
      | none => simpa [rootKey,ne.symm] using miss b bPlaced
      | some y =>
        exact ⟨⟨x,y⟩,a,b,ne,step,aPlaced,bPlaced⟩
  choose f ok using exists_dart
  exact ⟨f,ok⟩

theorem decompose [Fintype G] (placed : ∀ j k, J.A j k = none → ∀ a, J.move j a k = 0) (h : D.Tight S z) : Decomposed D S := by
  obtain ⟨f,hf⟩ := ends placed h
  let g := fun l : ↥(used D S) ↦ D.gain l
  have eq (l) : Ride.changeAt f l = D.delta l.val := by
    obtain ⟨a,b,_,step,x,y⟩ := hf l
    rw [Series.delta,step,root_emit,x,y,pin_atom,pin_atom]
    rfl
  have fl : ∑ l ∈ (used D S).attach, Ride.changeAt f l = 0 := by
    simp_rw [eq]
    rw [sum_attach]
    change ∑ l ∈ D.active S, D.delta l = 0
    rw [Series.active_eq (D := D) D.delta (fun i hi ↦ by simp [Series.delta,hi,emit_zero])]
    exact h.zero
  have sm : Trail.Thin (Ride.changeAt f) g (used D S).attach := by
    intro T _ flow gain
    have sub : T.image Subtype.val ⊆ S := by
      intro i hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp l.property).1
    refine image_eq_empty.mp (h.minimal (T.image Subtype.val) sub ?_ ?_)
    · rw [sum_image Subtype.val_injective.injOn]
      simp_rw [eq] at flow
      exact flow
    rw [sum_image Subtype.val_injective.injOn]
    exact gain
  obtain ⟨L,le,w⟩ := Ride.count f g _ sm fl
  refine ⟨f,L,hf,?_,w⟩
  have inc : marks (Ride.changeAt f) g (used D S).attach ⊆
      marks D.delta D.gain (used D S) := by
    intro x m
    obtain ⟨T,_,zero,rfl⟩ := marks_iff.mp m
    refine marks_iff.mpr ⟨T.image Subtype.val,?_,?_,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    · rw [sum_image Subtype.val_injective.injOn]
      simp_rw [eq] at zero
      exact zero
    rw [sum_image Subtype.val_injective.injOn]
  have lt := le.trans_le (card_le_card inc)
  have budget := marks_quiet h.minimal h.zero
    (filter_subset (fun i ↦ D.step i = 0) S)
    (fun i hi ↦ by simp [Series.delta,(mem_filter.mp hi).2,emit_zero])
  have eq' : S \ S.filter (fun i ↦ D.step i = 0) = used D S := by
    ext i
    simp only [mem_sdiff,mem_filter,used]
    tauto
  rw [eq'] at budget
  have hi := budget.trans (card_le_univ _)
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Planar
