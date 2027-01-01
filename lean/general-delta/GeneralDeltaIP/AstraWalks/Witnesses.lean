import GeneralDeltaIP.AstraWalks.Palette

/-! # The sharp stated bound on pairwise disjoint witnesses -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Tour

variable {S : Finset I} {T : Tour f S} {J : Type} [Fintype J]

private theorem negative_limit (w : FewWords f a) (h : FewCycles f q)
    (P : J → Bool → Finset ℕ)
    (valid : ∀ i, P i false ∪ P i true ⊆ range S.card)
    (int : ∀ i b, Interval (P i b))
    (d : Pairwise fun i j ↦ Disjoint (P i false ∪ P i true) (P j false ∪ P j true))
    (W : J → Finset I) (sub : ∀ i, W i ⊆ T.innerEdges (P i false ∪ P i true))
    (neg : ∀ i, Negative f (W i)) : Fintype.card J < 18^(17 * height a q + 1) := by
  by_contra! big
  obtain ⟨p,c,mono⟩ := homogeneous big T P int d
  have enough : q+1 ≤ height a q := le_max_left _ _
  have many : 4*(a+1) ≤ height a q := le_max_right _ _
  cases c with
  | none =>
    have dis {i j} (lt : i < j) : Disjoint (vertices f (W (p i))) (vertices f (W (p j))) := by
      refine disjoint_left.mpr fun v x y ↦ ?_
      obtain ⟨u,hu,a⟩ := inner_vertex (valid _) (sub _) x
      obtain ⟨t,ht,b⟩ := inner_vertex (valid _) (sub _) y
      exact mono i j lt u hu t ht (a.trans b.symm)
    have small := h (fun i ↦ W (p i)) (fun i ↦ neg (p i))
      (fun _ _ ne ↦ (lt_or_gt_of_ne ne).elim dis fun u ↦ (dis u).symm)
    rw [Fintype.card_fin] at small
    omega
  | some c =>
    obtain ⟨u,v,b,r⟩ := c
    let lo (i : Fin (2*(a+1))) : Fin (height a q+1) := ⟨i.val,by omega⟩
    let hi (i : Fin (2*(a+1))) : Fin (height a q+1) := ⟨i.val+2*(a+1),by omega⟩
    let X i := P (p (lo i)) u
    let Y i := P (p (hi i)) v
    have dx : Pairwise fun i j ↦ Disjoint (X i) (X j) := fun _ _ ne ↦
      (d (p.injective.ne (fun e ↦ ne (Fin.ext (congrArg (@Fin.val (height a q+1)) e))))).mono (part _ _) (part _ _)
    have dy : Pairwise fun i j ↦ Disjoint (Y i) (Y j) := by
      intro i j ne
      have diff : hi i ≠ hi j := by
        intro e
        exact ne (Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val (height a q+1)) e)))
      exact (d (p.injective.ne diff)).mono (part _ _) (part _ _)
    have m (i j) := mono (lo i) (hi j) (by change i.val < j.val+2*(a+1); omega)
    cases b
    · exact rectangle w r Y X (fun i ↦ int _ _) (fun i ↦ int _ _) dy dx
        (fun i ↦ (part _ _).trans (valid _)) (fun i j ↦ (m j i).1)
        (fun i j ↦ (m j i).2.symm)
    exact rectangle w r X Y (fun i ↦ int _ _) (fun i ↦ int _ _) dx dy
      (fun i ↦ (part _ _).trans (valid _)) (fun i j ↦ (m i j).1)
      (fun i j ↦ (m i j).2)

theorem disjointWitnesses : DisjointWitnesses := by
  intro V I f S T a q w h J _ X wit d
  choose P int eq using fun i ↦ (wit i).2.1
  choose W sub what using fun i ↦ (wit i).2.2
  let good i := Word f (W i)
  have low : Fintype.card {i // good i} ≤ a := by
    apply w (fun i : {i // good i} ↦ W i.1) (fun i ↦ i.2)
    exact fun i j ne ↦ (T.inner_disjoint (wit i.1).1 (wit j.1).1
      (d (mt Subtype.ext ne))).mono (sub _) (sub _)
  have high : Fintype.card {i // ¬good i} < 18^(17 * height a q + 1) := by
    refine negative_limit (T := T) w h (fun i : {i // ¬good i} ↦ P i.1)
      (fun i ↦ ?_) (fun i ↦ int i.1) ?_ (fun i ↦ W i.1) (fun i ↦ ?_)
      (fun i ↦ (what i.1).resolve_left i.2)
    · rw [← eq]
      exact (wit _).1
    · intro i j ne
      rw [← eq,← eq]
      exact d (mt Subtype.ext ne)
    rw [← eq]
    exact sub _
  rw [← Fintype.card_congr (Equiv.sumCompl good),Fintype.card_sum]
  exact Nat.add_lt_add_of_le_of_lt low high

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
