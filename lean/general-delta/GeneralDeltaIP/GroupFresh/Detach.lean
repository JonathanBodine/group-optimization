import GeneralDeltaIP.GroupFresh.Extension
import GeneralDeltaIP.GroupFresh.Results
import GeneralDeltaIP.PairDetach.Results

/-! # Splitting off all new marks simultaneously -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}

theorem weight_eq (x : Bits (E ⊕ M)) :
    wt (marks E M x) = (support x ∩ Set.range (Sum.inr : M → E ⊕ M)).ncard := by
  have eq : support x ∩ Set.range (Sum.inr : M → E ⊕ M) =
      Sum.inr '' support (marks E M x) := by
    ext j
    constructor
    · rintro ⟨h,a,rfl⟩
      exact ⟨a,h,rfl⟩
    rintro ⟨a,h,rfl⟩
    exact ⟨h,a,rfl⟩
  rw [eq,Set.ncard_image_of_injective _ Sum.inr_injective]
  rfl

variable [Fintype E] [Fintype M] [Fintype I]

theorem detach_marks (even : EvenMarks T) (mx : Maximum T s r) (grp : Grouped T L s r g C)
    (maximal : MaxGroup T L s r) :
    ∃ H : Set (E ⊕ M), Disjoint H (live L) ∧
      (∀ y ∈ T, H.indicator y ∈ T) ∧ active L = active (center T H) ∧
      ∀ x, Pair.Elementary T x → support x ⊆ H → wt (marks E M x) ≤ 2 := by
  let U := keep T (live L)ᶜ
  let F := Set.range (Sum.inr : M → E ⊕ M)
  have carriers : ∀ x ∈ carrying U F, (support x ∩ F).ncard = 2 ∧ x ∈ T := by
    rintro x ⟨el,j,hj,b,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_keep_iff.mp el.1
    have no : Sum.inr b ∉ live L := fun h ↦ hj (Set.indicator_of_notMem
      (Set.notMem_compl_iff.mpr h) _)
    have nz : y (.inr b) ≠ 0 := by
      rwa [mem_support,Set.indicator_of_mem (Set.mem_compl no)] at hj
    rw [← weight_eq]
    exact fresh T L s r g C y even mx grp maximal (exterior_step grp.sectioned hy el)
      ⟨b,no,nz⟩
  obtain ⟨H,dis,lifts,small⟩ := detach T (live L) F U (fun _ ↦ mem_keep_iff) carriers
  refine ⟨H,dis,fun y hy ↦ (lifts y hy).1,?_,fun x el sub ↦ by
    rw [weight_eq]; exact small x el sub⟩
  ext b
  constructor
  · rintro ⟨x,hx,nz⟩
    exact ⟨x,mem_center_iff.mpr ⟨grp.le hx,fun j hj ↦ by_contra fun n ↦
      Set.disjoint_left.mp dis hj ⟨x,hx,n⟩⟩,nz⟩
  rintro ⟨x,hx,nz⟩
  by_contra no
  obtain ⟨ht,zero⟩ := mem_center_iff.mp hx
  apply nz
  apply zero
  apply (lifts x ht).2
  refine ⟨?_,b,rfl⟩
  rwa [mem_support,Set.indicator_of_mem (show Sum.inr b ∈ (live L)ᶜ from no)]

end GroupOptimization.GeneralDeltaIP.Relations
