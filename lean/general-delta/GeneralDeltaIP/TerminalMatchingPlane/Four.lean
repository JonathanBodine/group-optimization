import GeneralDeltaChallenges.TerminalMatchings
import GeneralDeltaIP.TerminalBlock.Sketch

/-! # The unique nonsimple even word on four vertices -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Function Relations
open scoped Classical

theorem Simple.two {M : Type} {x : Bits M} (s : Simple x) (nz : x ≠ 0) :
    wt x = 2 := by
  obtain ⟨a,b,rfl⟩ := s.resolve_left nz
  have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
  exact Set.ncard_eq_two.mpr ⟨a,b,ne,support_pair ne⟩

theorem fourWord : FourWord := by
  intro K _ _ _ N _ X B v intf
  let u : Bits N := fun _ ↦ 1
  have card : wt u = 4 := by
    rw [wt,show support u = Set.univ by ext; simp [u,mem_support],
      Set.ncard_univ,Nat.card_eq_fintype_card,intf.card]
  have even_u : u ∈ even N := by
    apply LinearMap.mem_ker.mpr
    simp [parity,u,intf.card]
    decide
  obtain ⟨w,hw,eq⟩ := intf.pub.full.ge even_u
  have nz : w ≠ 0 := by
    intro zero
    rw [← eq,zero,map_zero] at card
    simp [wt] at card
  refine ⟨w,hw,nz,eq,fun x hx ↦ ⟨?_,?_⟩⟩
  · rintro s rfl
    rw [eq] at s
    have low := s.light
    omega
  intro ne
  have ev := intf.pub.full.le (show v x ∈ B.map v from ⟨x,hx,rfl⟩)
  apply of_light_even ev
  have off : Disjoint (support (v x)) (support (v x + u)) := by
    refine Set.disjoint_left.mpr fun i hi hit ↦ hit ?_
    exact sum_zero.mpr (nz_one hi)
  have total : wt (v x) + wt (v x + u) ≤ 4 := by
    unfold wt
    rw [← Set.ncard_union_eq off,← intf.card,← Nat.card_eq_fintype_card,← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  by_contra! high
  have s := of_light_even ((even N).add_mem ev even_u) (by omega)
  have n : v x + u ≠ 0 := fun zero ↦ ne (intf.pub.inj hx hw
    (((eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)).trans eq.symm))
  have two := s.two n
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
