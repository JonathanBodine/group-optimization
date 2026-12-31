import GeneralDeltaChallenges.WallGraphLink

/-! # Common vertices of independent connected edge sets -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Relations Clique
open scoped Classical

theorem joint : Joint := by
  intro M V a b X Y left right apart u hu v hv
  by_contra ne
  let w : Bits V := Pi.single u 1
  obtain ⟨_,⟨p,rfl⟩,matchX,flatY⟩ := apart (cuts a b w) ⟨w,rfl⟩
  have py : p u = p v := by
    refine right p ?_ u hu.2 (by simp) v hv.2 (by simp)
    intro e he _ _
    exact (by decide : ∀ i j : ZMod 2, i+j = 0 → i = j) _ _ (flatY e he)
  have px : (p-w) u = (p-w) v := by
    refine left (p-w) ?_ u hu.1 (by simp) v hv.1 (by simp)
    intro e he _ _
    exact (by decide : ∀ i j k l : ZMod 2, i+j = k+l → i-k = j-l)
      (p (a e)) (p (b e)) (w (a e)) (w (b e)) (matchX e he)
  simp [Pi.sub_apply,w,py,Ne.symm ne] at px

theorem survives : Survives := by
  intro V _ n B D few separate
  by_contra no
  have pair (i) : ∃ p : D × D, p.1.val ∈ B i ∧ p.2.val ∈ B i ∧ p.1.val ≠ p.2.val := by
    by_contra miss
    apply no
    refine ⟨i,?_⟩
    intro x hx y hy
    exact Classical.byContradiction fun ne ↦
      miss ⟨(⟨x,hx.2⟩,⟨y,hy.2⟩),hx.1,hy.1,ne⟩
  choose p first second diff using pair
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    apply diff i
    apply separate i j ne
    · exact ⟨first i,by rw [eq]; exact first j⟩
    exact ⟨second i,by rw [eq]; exact second j⟩
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fin,Nat.card_prod,Nat.card_coe_set_eq] at bound
  exact few.not_ge bound

end GroupOptimization.GeneralDeltaIP.WallGraph
