import GeneralDeltaIP.Paper6.ArityCore
import GeneralDeltaIP.WingExposure.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Lifting the exterior triangle across private pivots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {U : Rows E} {K D I R : Set E} {q : E → E}

def slots (I D : Set E) {R : Set E} (P : Set R) := I ∩ D ∪ Subtype.val '' P

theorem slots_sub {P : Set R} (inn : P ⊆ view R D) : slots I D P ⊆ D := by
  rintro i (hi|⟨j,hj,rfl⟩)
  · exact hi.2
  exact inn hj

variable [Fintype E]

namespace Core

variable (h : Core U K q I R) (w : Whole q D)
  {P : Set R} (inn : P ⊆ view R D)
include h w

theorem pull {x : E → F} (hx : x ∈ center U I)
    (sub : support (restrictCoords F R x) ⊆ view R D) : support x ⊆ D := by
  intro i hi
  by_contra miss
  exact hi (h.determines w.compl x hx (fun j hj ↦ by_contra fun ne ↦ hj (sub ne)) i miss)

include inn

theorem recover (priv : Private (project (center U I) R) (view R D) P) :
    Private U D (slots I D P) := by
  intro x
  obtain ⟨a,ha,sa,ea⟩ := h.pivot.clear_on w x
  let f := restrictCoords F R
  obtain ⟨v,⟨y,hy,ev⟩,sv,pv⟩ := (priv (f (x - a))).exists
  subst v
  have sy := h.pull w hy sv
  have answer : ∀ i ∈ D ∩ slots I D P, (a + y) i = x i := by
    rintro i ⟨hi,(m|⟨j,hj,rfl⟩)⟩
    · simp [ea i ⟨hi,m.1⟩,(Wing.mem_center_iff.mp hy).2 _ m.1]
    have value : y j = x j - a j := pv _ ⟨inn hj,hj⟩
    simp [value]
  refine ⟨a+y,⟨U.add_mem ha hy.1,?_,answer⟩,?_⟩
  · intro i hi
    by_contra miss
    exact hi (show a i + y i = 0 by
      rw [(by_contra (fun ne ↦ miss (sa ne)) : a i = 0),
        (by_contra (fun ne ↦ miss (sy ne)) : y i = 0),add_zero])
  rintro z ⟨hz,sz,ez⟩
  have center' : z - a ∈ center U I := by
    refine Wing.mem_center_iff.mpr ⟨U.sub_mem hz ha,fun i hi ↦ ?_⟩
    by_cases hit : i ∈ D
    · exact sub_eq_zero.mpr ((ez i ⟨hit,Or.inl ⟨hi,hit⟩⟩).trans (ea i ⟨hit,hi⟩).symm)
    exact sub_eq_zero.mpr ((by_contra fun ne ↦ hit (sz ne) : z i = 0).trans
      (by_contra fun ne ↦ hit (sa ne) : a i = 0).symm)
  have same : f (z - a) = f y := by
    refine (priv (f (x-a))).unique ⟨mem_project.mpr ⟨_,center',rfl⟩,?_,?_⟩
      ⟨mem_project.mpr ⟨_,hy,rfl⟩,sv,pv⟩
    · intro j hj
      by_contra no
      exact hj (sub_eq_zero.mpr ((by_contra fun ne ↦ no (sz ne) : z j = 0).trans
        (by_contra fun ne ↦ no (sa ne) : a j = 0).symm))
    intro j hj
    exact congrArg (· - a j) (ez _ ⟨hj.1,Or.inr ⟨j,hj.2,rfl⟩⟩)
  have eq : z - a = y := by
    funext i
    rcases h.simple.cover i with dead|⟨j,hj,c⟩
    · exact (dead _ center').trans (dead _ hy).symm
    exact (c _ center').trans ((congrFun same ⟨j,hj⟩).trans (c _ hy).symm)
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm ..)

theorem reduce_word (x : E → F) (hx : x ∈ center U (slots I D P)) :
    ∃ y ∈ center U I, (∀ i ∈ D, y i = x i) ∧
      restrictCoords F R y ∈ center (project (center U I) R) P := by
  obtain ⟨a,ha,sa,ea⟩ := h.pivot.clear_on w.compl x
  have z := (Wing.mem_center_iff.mp hx).2
  have keep (i) (hi : i ∈ D) : (x-a) i = x i := by
    have zero : a i = 0 := by_contra fun ne ↦ sa ne hi
    simp [zero]
  have mem : x-a ∈ center U I := by
    refine Wing.mem_center_iff.mpr ⟨U.sub_mem hx.1 ha,fun i hi ↦ ?_⟩
    by_cases hit : i ∈ D
    · exact (keep _ hit).trans (z i (.inl ⟨hi,hit⟩))
    exact sub_eq_zero.mpr (ea _ ⟨hit,hi⟩).symm
  exact ⟨_,mem,keep,Wing.mem_center_iff.mpr ⟨mem_project.mpr ⟨_,mem,rfl⟩,
    fun i hi ↦ (keep _ (inn hi)).trans (z _ (.inr ⟨i,hi,rfl⟩))⟩⟩

end Core

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
