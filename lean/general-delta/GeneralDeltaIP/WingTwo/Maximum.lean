import GeneralDeltaIP.WingMerge.Results
import GeneralDeltaIP.BlockSimple.Results
import GeneralDeltaIP.BlockSimplify.Results

/-! # A maximal system has an internally four-connected simplification -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {P : Set ι → Prop}

theorem maximize (t : Flag.Tangle U 2 P) :
    ∃ p : ι → ι, ∃ I, System U P p I ∧
      ∀ q : ι → ι, ∀ J, System U P q J → Nat.card J ≤ Nat.card I := by
  obtain ⟨J,hj⟩ := pivots_exists U (id : ι → ι)
  have start : System U P (id : ι → ι) J := by
    refine ⟨?_,hj,?_⟩
    · intro i
      change cutOrder U {i} ≤ 2 ∧ P {i}
      exact ⟨(cutOrder_le_card U {i}).trans (by simp),t.single i⟩
    intro c
    change 2 ≤ Nat.card ↥({c} : Set ι) → _
    simp
  let s := univ.filter fun I : Set ι ↦ ∃ p : ι → ι, System U P p I
  have hn : s.Nonempty := ⟨J,mem_filter.mpr ⟨mem_univ _,id,start⟩⟩
  obtain ⟨I,hi,hmax⟩ := s.exists_max_image (fun I ↦ Nat.card I) hn
  obtain ⟨p,hp⟩ := (mem_filter.mp hi).2
  exact ⟨p,I,hp,fun q K hk ↦ hmax K (mem_filter.mpr ⟨mem_univ _,q,hk⟩)⟩

theorem twoStep : TwoStep := by
  intro ex ι _ U P h3 t
  obtain ⟨p,I,sys,hmax⟩ := maximize t
  refine ⟨p,I,sys,?_⟩
  intro R hr h4
  by_contra bad
  obtain ⟨A,ht,hl,hm⟩ := violating bad h4
  have left := hr.simple.rank_gap hl
  have right := hr.simple.rank_gap (X := Aᶜ) (by rw [cutOrder_compl]; exact hm)
  rw [cutOrder_compl] at right
  obtain ⟨X,hs,_,hx,hy,hd,he⟩ := lift_eq U p I R A sys.pins hr
    (majority U P p I R sys hr A) left right
  obtain ⟨q,J,hq,hg⟩ := sys.improve ex h3 t hr hs hx hy hd he ht hl hm
  exact hg.not_ge (hmax q J hq)

end GroupOptimization.GeneralDeltaIP.Wing
