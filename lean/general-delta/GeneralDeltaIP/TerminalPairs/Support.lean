import GeneralDeltaIP.TerminalPairs.Lift
import GeneralDeltaIP.GroupFresh.Basic

/-! # Transferring subwords to marker coordinates

Each nonzero part of a supported subword must equal the entire chosen
elementary part. Retaining markers of precisely these parts preserves
the local traces of the subword.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal.LocalLift

open Function Clique Relations
open scoped Classical

variable {E J C R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {x u : Bits E}

theorem full_part (stage : Stage A p g X c) (red : Reduced X c g x)
    (mem : u ∈ A) (sub : support u ⊆ support x) (j : J) (nz : part c u j ≠ 0) :
    part c u j = part c x j ∧ g (part c u j) ≠ 0 := by
  have inside : part c u j ∈ piece X c j :=
    mem_piece.mpr ⟨stage.split _ _ (stage.contains mem),Set.support_indicator_subset ..⟩
  have le : support (part c u j) ⊆ support (part c x j) := by
    intro i hi
    have hit : i ∈ c ⁻¹' {j} := (mem_piece.mp inside).2 hi
    exact (Set.indicator_of_mem hit x).trans_ne
      (sub (show i ∈ support u from (Set.indicator_of_mem hit u).symm.trans_ne hi))
  have nx : part c x j ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact fun eq ↦ le hi (congrFun eq i)
  obtain ⟨elem,nonzero⟩ := red j nx
  have eq := bits_equal (Set.Subset.antisymm le (elem.2.2 _ inside nz le))
  exact ⟨eq,eq.symm ▸ nonzero⟩

variable [Fintype E] [Fintype J] {w : Bits (Marker X c)}

theorem restrict_word (stage : Stage A p g X c)
    (match_x : Matches g w x) (red : Reduced X c g x)
    (mem : u ∈ A) (sub : support u ⊆ support x) :
    ∃ t, support t ⊆ support w ∧ Matches g t u := by
  let t : Bits (Marker X c) := fun a ↦ if part c u a.1 = 0 then 0 else w a
  have local_eq (j : J) : part (tag X c) t j =
      if part c u j = 0 then 0 else part (tag X c) w j := by
    funext a
    by_cases hit : a.1 = j
    · subst j
      have ha : a ∈ tag X c ⁻¹' {a.1} := rfl
      split <;> simp only [part,Set.indicator_of_mem ha,Pi.zero_apply] <;> simp_all only [t,ite_true,ite_false]
    have off : a ∉ tag X c ⁻¹' {j} := hit
    split <;> simp only [part,Set.indicator_of_notMem off,Pi.zero_apply]
  refine ⟨t,?_,?_⟩
  · intro a ha zero
    apply ha
    simp [t,zero]
  intro j
  rw [local_eq]
  split
  · next h => rw [h,map_zero,map_zero,map_zero]
  · next h => rw [(full_part stage red mem sub j h).1,match_x j]

theorem recover (stage : Stage A p g X c)
    (match_x : Matches g w x) (red : Reduced X c g x)
    (mem : u ∈ A) (sub : support u ⊆ support x) (nz : u ≠ 0)
    {t : Bits (Marker X c)} (match_u : Matches g t u) :
    t ≠ 0 ∧ (t = w → u = x) := by
  constructor
  · intro zero
    obtain ⟨i,ne⟩ := Function.ne_iff.mp nz
    have hit : part c u (c i) ≠ 0 := fun h ↦ ne ((at_label c u i).symm.trans (congrFun h i))
    apply (full_part stage red mem sub _ hit).2
    rw [match_u _,zero]
    simp [part]
  intro eq
  funext i
  rw [← at_label c u i,← at_label c x i]
  by_cases zero : part c u (c i) = 0
  · have vanish : part c x (c i) = 0 := by
      by_contra ne
      apply (red _ ne).2
      rw [match_x _,← eq,← match_u _,zero,map_zero]
    rw [zero,vanish]
  rw [(full_part stage red mem sub _ zero).1]

end GroupOptimization.GeneralDeltaIP.Terminal.LocalLift
