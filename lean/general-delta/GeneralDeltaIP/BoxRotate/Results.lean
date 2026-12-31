import GeneralDeltaChallenges.BoxSelect

/-! # Orienting a long edge inside one tile -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior Relations Function

variable {E : Type} {n k d : ℕ}

private def swapEdge : Edge n → Edge n
  | .inl p => .inr p.swap
  | .inr p => .inl p.swap

private theorem swap_inj : Injective (swapEdge (n := n)) := by
  have inv : Involutive (swapEdge (n := n)) := by rintro (x|x) <;> rfl
  exact inv.injective

theorem rotation : Rotation := by
  intro E n a z b ord
  have inv (v : Vertex n) : turn b (turn b v) = v := by cases b <;> rfl
  constructor
  · cases b with
    | false => exact ord
    | true =>
      obtain ⟨l,inj,links⟩ := ord
      refine ⟨l ∘ swapEdge,inj.comp swap_inj,?_⟩
      intro e
      have fst : turn true (left (swapEdge e)) = left e := by cases e <;> rfl
      have snd : turn true (right (swapEdge e)) = right e := by cases e <;> rfl
      rcases links (swapEdge e) with ⟨s,t⟩|⟨s,t⟩
      · exact .inl ⟨(congrArg (turn true) s).trans fst,(congrArg (turn true) t).trans snd⟩
      exact .inr ⟨(congrArg (turn true) s).trans snd,(congrArg (turn true) t).trans fst⟩
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u ∘ turn b,rfl⟩
  rintro ⟨u,rfl⟩
  refine ⟨u ∘ turn b,funext fun e ↦ ?_⟩
  change u (turn b (turn b (a e))) + u (turn b (turn b (z e))) = u (a e) + u (z e)
  rw [inv,inv]

private theorem jump_row {a z : E → Vertex (size d k)} {i j : Fin (k+1)}
    {e : E} {v w : Vertex (size d k)} (link : join a z e v w)
    (hv : (tile (full _) (i,j)).closed v) (hw : (tile (full _) (i,j)).closed w)
    (gap : v.1.val + 1 < w.1.val) : ∃ t, JumpAt a z d i j t := by
  let r := tileStart 0 d i
  have lo : r ≤ v.1.val := hv.1
  have hi : w.1.val ≤ r+d := hw.2.1
  refine ⟨⟨v.1.val + 1 - r,by omega⟩,v,w,e,link,⟨hv.1,hv.2.1⟩,⟨hw.1,hw.2.1⟩,
    hv.2.2,hw.2.2,?_⟩
  change v.1.val < r + (v.1.val + 1 - r) ∧ r + (v.1.val + 1 - r) < w.1.val
  omega

private theorem swap_closed {i j : Fin (k+1)} {v : Vertex (size d k)}
    (hv : (tile (full _) (i,j)).closed v) : (tile (full _) (j,i)).closed (turn true v) :=
  ⟨hv.2.2.1,hv.2.2.2,hv.1,hv.2.1⟩

theorem identify : Identify := by
  intro E d k a z i j unsafeTile
  unfold Safe at unsafeTile
  push Not at unsafeTile
  obtain ⟨e,ha,hz,far⟩ := unsafeTile
  unfold near at far
  have gap : (a e).1.val + 1 < (z e).1.val ∨ (z e).1.val + 1 < (a e).1.val ∨
      (a e).2.val + 1 < (z e).2.val ∨ (z e).2.val + 1 < (a e).2.val := by omega
  rcases gap with g|g|g|g
  · exact ⟨false,jump_row (a := a) (z := z) (e := e) (.inl ⟨rfl,rfl⟩) ha hz g⟩
  · exact ⟨false,jump_row (a := a) (z := z) (e := e) (.inr ⟨rfl,rfl⟩) hz ha g⟩
  · exact ⟨true,jump_row (a := turn true ∘ a) (z := turn true ∘ z) (e := e)
      (.inl ⟨rfl,rfl⟩) (swap_closed ha) (swap_closed hz) g⟩
  exact ⟨true,jump_row (a := turn true ∘ a) (z := turn true ∘ z) (e := e)
    (.inr ⟨rfl,rfl⟩) (swap_closed hz) (swap_closed ha) g⟩

end GroupOptimization.GeneralDeltaIP.BoxGrid
