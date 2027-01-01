import GeneralDeltaIP.Paper6.ArityAxes
import GeneralDeltaIP.Paper6.AnchorLiftResults

/-! # Fixing the global orientation on all original sites -/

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

open Subdivision

theorem reverse (a z : End k v) : tension ℚ a z = tension ℚ z a := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨-x,by ext i; simp [Subdivision.diff]; ring⟩
  rintro ⟨x,rfl⟩
  exact ⟨-x,by ext i; simp [Subdivision.diff]; ring⟩

def turn : Plan B e v :=
  { R with
    a := R.z
    z := R.a
    result := { R.result with graph := R.result.graph.trans (reverse R.a R.z) } }

theorem turned (x : Price v) (y : Fin k → ℚ) (i : Fin k) :
    FitsAt R.turn.S R.turn.D R.turn.a R.turn.z x y i ↔
      FitsAt R.S R.D R.a R.z (-x) y i := by
  have h : field R.S R.D R.z R.a x i = field R.S R.D R.a R.z (-x) i := by
    ext j
    simp [field,Charts.diff]
    ring
  change y ∘ Shore.label R.S i - field R.S R.D R.z R.a x i ∈ Cap.rowSpace (R.D i).T ↔ _
  rw [h]
  rfl

def Oriented (f : Site m → Fin (v+1)) :=
  ∀ x y (b : Link m), FitsAt R.S R.D R.a R.z x y (e (anchor n b)) ↔
    y (e (anchor n b)) = voltage (x ∘ f) b

theorem orient :
    ∃ (Q : Plan B e v) (f : Site m → Fin (v+1)),
      (Q = R ∨ Q = R.turn) ∧ Injective f ∧ Q.Oriented f := by
  choose u w h using R.one_anchor
  have complete (q : Site m → ℚ) :
      ∃ x : Price v, ∀ i, x (u i) - x (w i) = q i.val.1 - q i.val.2 := by
    obtain ⟨y,x,actual,cost⟩ := R.range q
    exact ⟨x,fun i ↦ ((h i x y).mp (actual _)).symm.trans (cost i)⟩
  have only (x : Price v) :
      ∃ q : Site m → ℚ, ∀ i, x (u i) - x (w i) = q i.val.1 - q i.val.2 := by
    obtain ⟨y,q,actual,cost⟩ := R.all x
    exact ⟨q,fun i ↦ ((h i x y).mp (actual _)).symm.trans (cost i)⟩
  obtain ⟨f,s,inj,pos|neg,eq⟩ := orientAnchors R.large u w complete only
  · refine ⟨R,f,.inl rfl,inj,fun x y i ↦ ?_⟩
    rw [h,eq,pos,one_mul]
    rfl
  refine ⟨R.turn,f,.inr rfl,inj,fun x y i ↦ ?_⟩
  rw [R.turned,h,eq,neg]
  simp [voltage,sub_eq_add_neg,add_comm]

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
