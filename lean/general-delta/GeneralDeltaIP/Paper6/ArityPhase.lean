import GeneralDeltaIP.Paper6.ArityConstruct

/-! # Reading the orientation already determined by the first two star links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Draw
open Input (physical anchor)
namespace Plan

variable {k v : ℕ} {e : Labels m n ≃ Fin k} (R : Plan B e v)

def x0 : Fin m := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) R.large⟩
def x1 : Fin m := ⟨1,lt_of_lt_of_le (by decide : 1 < 3) R.large⟩

abbrev keep := R.endpt R.a R.z (star R.x0) = R.endpt R.a R.z (star R.x1)

def siteMap := anchorMap R.x0 R.x1 (R.endpt R.z R.a) (R.endpt R.a R.z)

def selected : Plan B e v := if R.keep then R else R.turn

theorem phase : Injective R.siteMap ∧ R.selected.Oriented R.siteMap := by
  let u := R.endpt R.z R.a
  let w := R.endpt R.a R.z
  have h := R.anchor_spec
  have complete (q : Site m → ℚ) :
      ∃ x : Price v, ∀ i, x (u i) - x (w i) = q i.val.1 - q i.val.2 := by
    obtain ⟨y,x,actual,cost⟩ := R.range q
    exact ⟨x,fun i ↦ ((h i x y).mp (actual _)).symm.trans (cost i)⟩
  have only (x : Price v) :
      ∃ q : Site m → ℚ, ∀ i, x (u i) - x (w i) = q i.val.1 - q i.val.2 := by
    obtain ⟨y,q,actual,cost⟩ := R.all x
    exact ⟨q,fun i ↦ ((h i x y).mp (actual _)).symm.trans (cost i)⟩
  have ne : R.x0 ≠ R.x1 := fun eq ↦ by have := congrArg Fin.val eq; simp [x0,x1] at this
  have read := anchor_readout complete only R.x0 R.x1 ne
  have test (x : Price v) (b : Link m) :
      x (R.endpt R.z R.a b) - x (R.endpt R.a R.z b) =
        (if R.keep then 1 else -1) * voltage (x ∘ R.siteMap) b := by
    simpa only [keep,siteMap,voltage,Function.comp_apply,anchorSign,u,w] using read x b
  constructor
  · have sep (i j : Site m) (lt : i < j) : R.siteMap i ≠ R.siteMap j := by
      intro eq
      let b : Link m := ⟨(i,j),lt⟩
      obtain ⟨x,h⟩ := complete fun z ↦ if z = i then 1 else 0
      have bad := (h b).symm.trans (test x b)
      simp [b,eq,voltage,lt.ne'] at bad
    exact fun i j eq ↦ le_antisymm (le_of_not_gt fun h ↦ sep j i h eq.symm)
      (le_of_not_gt fun h ↦ sep i j h eq)
  intro x y i
  by_cases positive : R.keep
  · rw [selected,ite_eq_left positive,R.anchor_spec,test,ite_eq_left positive,one_mul]
  rw [selected,ite_eq_right positive,R.turned,R.anchor_spec,test,ite_eq_right positive]
  simp [voltage,add_comm,sub_eq_add_neg]

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
