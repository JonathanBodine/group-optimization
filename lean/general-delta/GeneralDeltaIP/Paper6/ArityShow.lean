import GeneralDeltaIP.Paper6.ArityResidual

/-! # An exposed triangle in the exterior of every order-two wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} [Fintype E] {U : Rows E} {K D I R : Set E} {q : E → E}

namespace Core

variable (h : Core U K q I R) (w : Whole q D)
  {P : Set R} (inn : P ⊆ view R D)
include h w inn

theorem supply {i : E} (hi : i ∈ D) :
    (∀ x ∈ center U (slots I D P), x i = 0) ∨
    (∃ j ∈ view R D, ∀ x ∈ center U (slots I D P), x i = x j.val) := by
  rcases h.simple.cover i with dead|⟨j,hj,link⟩
  · left
    intro x hx
    obtain ⟨y,hy,eq,_⟩ := h.reduce_word w inn _ hx
    exact (eq i hi).symm.trans (dead y hy)
  have same := h.lower.local_copy h.anchor h.pivot i j (h.simple.live j hj) link
  have hit : j ∈ D := w same hi
  refine .inr ⟨⟨j,hj⟩,hit,fun x hx ↦ ?_⟩
  obtain ⟨y,hy,eq,_⟩ := h.reduce_word w inn _ hx
  exact (eq _ hi).symm.trans ((link y hy).trans (eq _ hit))

theorem sums (shown : Wing.Shows (center (project (center U I) R) P) (view R D) (view R D)) :
    Wing.Sums (center U (slots I D P)) D D := by
  rintro i hi j hj ⟨x,hx,ne⟩
  rcases h.supply w inn hi with a|⟨u,hu,a⟩
  · exact ⟨j,hj,fun y hy ↦ by simp [a y hy]⟩
  rcases h.supply w inn hj with b|⟨v,hv,b⟩
  · exact ⟨i,hi,fun y hy ↦ by simp [b y hy]⟩
  obtain ⟨z,_,eq,mem⟩ := h.reduce_word w inn _ hx
  have diff : z u ≠ z v := by
    rw [eq _ hu,eq _ hv,← a _ hx,← b _ hx]
    exact ne
  obtain ⟨t,ht,sum⟩ := shown.sums _ hu _ hv ⟨_,mem,diff⟩
  refine ⟨t,ht,fun y hy ↦ ?_⟩
  obtain ⟨r,_,keep,m⟩ := h.reduce_word w inn _ hy
  rw [a _ hy,b _ hy,← keep _ hu,← keep _ hv,← keep _ ht]
  exact sum _ m

omit inn in
theorem exposed (incl : K ⊆ D) (two : cutOrder U D = 2) :
    ∃ J, J ⊆ D ∧ Private U D J ∧ Wing.Sums (center U J) D D := by
  let B := project (center U I) R
  let Y := view R D
  have large : 6 ≤ Nat.card Y := h.enough w incl
  have cut : cutOrder B Y = 2 := (h.order w).trans two
  have active : Wing.Active B Y := by
    have gap := h.simple.simple.rank_gap (X := Y) (by
      rw [cut]
      exact (show 2^2 ≤ 6 by decide).trans large)
    change cutOrder B Y < finrank F (project B Y) at gap
    rw [← cutOrder_add_finrank_sectionSpace B Y] at gap
    exact ⟨(by omega),cut,Nat.pos_of_lt_add_right gap⟩
  obtain ⟨P,sub,priv,shown⟩ := Wing.exposure B Y h.three active (by omega)
  exact ⟨_,slots_sub sub,h.recover w sub priv,h.sums w sub shown⟩

end Core

theorem Lower.exterior (l : Lower U K q) (a : Anchors U K) (w : Whole q D)
    (incl : K ⊆ D) (_two : cutOrder U D ≤ 2) :
    ∃ P : Wing.Chart U D, cutOrder U D = 2 → Wing.Sums P.space D D := by
  by_cases eq : cutOrder U D = 2
  · obtain ⟨I,R,h⟩ := l.core a
    obtain ⟨J,sub,priv,shows⟩ := h.exposed w incl eq
    obtain ⟨P,rfl⟩ := Wing.Chart.of_private sub priv
    exact ⟨P,fun _ ↦ shows⟩
  obtain ⟨P⟩ := Wing.chart_exists U D
  exact ⟨P,fun t ↦ (eq t).elim⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
