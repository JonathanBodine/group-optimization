import GeneralDeltaIP.TerminalBranch.Vertices

/-! # Extending a drawing across a hyperplane by splitting a vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem branch : Branch := by
  intro K _ _ _ M V _ _ S Q H e t h hyp he inj acts simple centered
  obtain ⟨c,star⟩ := centered
  obtain ⟨p,pivot⟩ := choosePivot S Q H e hyp he
  obtain ⟨χ,hχ⟩ := hyp.bit he
  let w : Bits (M ⊕ (V ⊕ Unit)) := pair (older c) (.inr (.inr ()))
  let f := (collapse older).comp (h.comp p) + χ.smulRight w
  have val (x) : f x = collapse older (h (p x)) + χ x • w := rfl
  have stay (x) (hx : x ∈ H) : f x = collapse older (h x) := by
    rw [val,pivot.fixes _ hx,(hχ _ (hyp.sub hx)).mpr hx,zero_smul,add_zero]
  refine ⟨V ⊕ Unit,inferInstance,f,?_,?_,?_⟩
  · have kill (x) (hx : x ∈ whole S Q) (zero : f x = 0) : x = 0 := by
      have inside : x ∈ H := by
        apply (hχ _ hx).mp
        have miss : (Sum.inr (.inr ()) : M ⊕ (V ⊕ Unit)) ≠ older c := (older_misses c).symm
        simpa [val,rename_unused older_misses,w,pair,miss] using congrFun zero (.inr (.inr ()))
      rw [stay _ inside,← map_zero (collapse older)] at zero
      exact inj inside H.zero_mem ((rename_inj older_inj zero).trans (map_zero h).symm)
    intro x hx y hy eq
    exact sub_eq_zero.mp (kill _ ((whole S Q).sub_mem hx hy) (by rw [map_sub,eq,sub_self]))
  · intro x hx
    rw [stay _ (hyp.public_le hx),acts _ hx,older_terminal]
  intro x hx
  by_cases inside : x ∈ H
  · rw [stay _ inside]
    exact (simple _ hx inside).rename _
  have out : x ∈ outside S H := ⟨hx,inside⟩
  obtain ⟨a,ha⟩ := star x out
  have bit := nz_one (mt (hχ x (Near.member hx)).mp inside)
  exact .inr ⟨older a,.inr (.inr ()),by
    rw [val,bit,one_smul,pivot.shifts _ out,ha,collapse_pair]
    exact pair_chain ..⟩

end GroupOptimization.GeneralDeltaIP.Terminal
