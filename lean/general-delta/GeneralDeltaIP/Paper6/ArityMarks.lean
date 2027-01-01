import GeneralDeltaIP.Paper6.ArityShow

/-! # Zero, one or two boundary channels from an exposed chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {U : Rows E} {D : Set E}

abbrev Marks (E : Type) := Fin 3 → E ⊕ Unit

def reading (x : E → F) (t : Marks E) : PortChart.Triple :=
  Sum.elim x 0 ∘ t

structure Covers (U : Rows E) (D : Set E) (t : Marks E) : Prop where
  even : ∀ x ∈ U, PortChart.even (reading x t)
  exact : ∀ x ∈ U, reading x t = 0 ↔ ∀ i ∈ D, x i = 0

theorem exists_marks [Fintype E] (P : Wing.Chart U D)
    (le : cutOrder U D ≤ 2) (sum : cutOrder U D = 2 → Wing.Sums P.space D D) :
    ∃ t, Covers P.space D t := by
  by_cases live : ∃ i ∈ D, Live P.space i
  swap
  · refine ⟨fun _ ↦ Sum.inr (),fun x _ ↦ show (0 : F) = 0+0 from (zero_add _).symm,
      fun x hx ↦ ⟨fun _ i hi ↦ by_contra fun ne ↦ live ⟨i,hi,x,hx,ne⟩,fun _ ↦ rfl⟩⟩
  obtain ⟨i,hi,li⟩ := live
  by_cases all : Tests P.space D i
  · refine ⟨![.inl i,.inr (),.inl i],fun x _ ↦
      show x i = x i + 0 from (add_zero _).symm,fun x hx ↦ ⟨?_,?_⟩⟩
    · exact fun zero ↦ all x hx (congrFun zero 0)
    intro z
    funext k
    fin_cases k
    · exact z i hi
    · rfl
    exact z i hi
  have eq : cutOrder U D = 2 := by
    by_contra ne
    exact all (li.tests hi (P.rank.trans_le (by omega)))
  unfold Tests at all
  push Not at all
  obtain ⟨y,hy,yi,j,hj,nj⟩ := all
  have yj : y j = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ nj
  have diff : ∃ x ∈ P.space, x i ≠ x j :=
    ⟨y,hy,by rw [yi,yj]; exact zero_ne_one⟩
  obtain ⟨k,hk,plus⟩ := sum eq _ hi _ hj diff
  obtain ⟨x,hx,xi,xj⟩ := Wing.Pattern.unit (P := P) li diff
  have coord := Wing.Pattern.coordinates eq hi hj hx hy xi xj yi yj
  refine ⟨![.inl i,.inl j,.inl k],fun w hw ↦ plus w hw,fun w hw ↦ ⟨?_,?_⟩⟩
  · intro zero e he
    have wi : w i = 0 := congrFun zero 0
    have wj : w j = 0 := congrFun zero 1
    rw [coord _ hw _ he,wi,wj,zero_mul,zero_mul,zero_add]
  intro z
  funext v
  fin_cases v
  · exact z i hi
  · exact z j hj
  exact z k hk

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
