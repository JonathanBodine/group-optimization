import GeneralDeltaIP.TerminalAssign.Unfuse
import GeneralDeltaIP.TerminalPrune.Results
import GeneralDeltaIP.TerminalLeaf.Results

/-! # Assigning the last marked nonterminals to terminal neighbors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem lastAssign : LastAssign := by
  intro V _ U N T J z board sub
  obtain ⟨L,⟨thin,slack⟩,degree⟩ := prune U N board.slack
  have allowed (u) (hu : u ∈ U) (v) (hv : v ∈ L u) : v ∈ T ∧ v ∉ J := by
    have hit := board.targets u hu (thin u hu hv)
    exact ⟨hit.1.resolve_left (fun h ↦ hit.2 (sub h)),hit.2⟩
  let b : Bits V := U.indicator (fun _ ↦ 1)
  let w := z + b
  have off (x) (hx : x ∉ U) : b x = 0 := Set.indicator_of_notMem hx _
  have stay : support w ⊆ T := by
    intro x hx
    by_cases inside : x ∈ U
    · have h : z x = 1 := nz_one (board.marks (sub inside))
      exact (hx (show w x = 0 by
        change z x + b x = 0
        rw [h,show b x = 1 from Set.indicator_of_mem inside _,double_zero])).elim
    exact (board.bits (show z x ≠ 0 by simpa [w,mem_support,off _ inside] using hx)).resolve_left inside
  obtain ⟨f,hf,count⟩ := assignOdd U L w slack degree
  let g := fun x ↦ if x ∈ U then f x else x
  have fixes (x) (hx : x ∈ T) : g x = x :=
    ite_eq_right (fun hu ↦ Set.disjoint_left.mp board.apart hu hx)
  have sends (x) (hx : x ∈ U) : g x = f x := ite_eq_left hx
  have dest (x) (hx : x ∈ U) := (allowed x hx _ (hf x hx)).1
  refine ⟨g,fixes,fun x hx ↦ by rw [sends _ hx]; exact dest _ hx,?_,?_⟩
  · intro x hx
    have mem : g x ∈ T := by rw [sends _ hx]; exact dest _ hx
    exact bond hx (thin _ hx (by rw [sends _ hx]; exact hf _ hx)) (fixes _ mem).symm
  have agree : collapse g b = collapse f b := send_congr fun x hx ↦
    sends _ (by_contra fun no ↦ hx (off x no))
  have eq : collapse g z = w + collapse f b := by
    have part : z = w + b := by rw [show w = z + b from rfl,add_assoc,twice,add_zero]
    rw [part,map_add,agree,send_same (fun x hx ↦ fixes x (stay hx))]
  unfold wt
  rw [eq]
  let R := J \ U
  have avoid : Disjoint R (hood L U) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨u,hu,hx'⟩
    exact (allowed u hu x hx').2 hx.1
  have still : R ⊆ support (w + collapse f b) := by
    intro x hx
    have zero : collapse f b x = 0 := by
      refine send_away fun i hi hit ↦ ?_
      have mem : i ∈ U := by_contra fun no ↦ hi (off i no)
      exact (allowed i mem _ (hf i mem)).2 (hit.symm ▸ hx.1)
    change w x + collapse f b x ≠ 0
    rw [zero,add_zero,show w x = z x + b x from rfl,off x hx.2,add_zero]
    exact board.marks hx.1
  have union : R ∪ U = J := Set.sdiff_union_of_subset sub
  have sum : R.ncard + U.ncard = J.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left,union]
  change U.ncard ≤ (hood L U ∩ support (w + collapse f b)).ncard at count
  rw [← sum]
  refine le_trans (Nat.add_le_add_left count _) ?_
  rw [← Set.ncard_union_eq (avoid.mono_right Set.inter_subset_left)]
  exact Set.ncard_le_ncard (Set.union_subset still Set.inter_subset_right)

end GroupOptimization.GeneralDeltaIP.Terminal
