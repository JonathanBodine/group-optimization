import GeneralDeltaIP.AstraWalks.OuterJourney
import GeneralDeltaIP.AstraWalks.Turn
import GeneralDeltaIP.AstraWalks.BetweenTiles

/-! # Transfer in a clean band disjoint from the box -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}

variable {K : Cut F O} {J : Split f (Port O)} {p q : Port O}

open AstraWalks.Returns.Mosaic
variable {i u v : Fin r} {j k : Fin w}


def Corridor (O : Box r w) (i u : Fin r) := (u < O.first ∨ O.last < i) ∧ O.first ≤ O.last

theorem Corridor.disjoint (h : Corridor O i u)
    (sub : ∀ a ∈ C, i ≤ a.1 ∧ a.1 ≤ u) :
    F.Support C ⊆ (O.forbidden F)ᶜ := by
  have out (a : Cell r w) (m : a ∈ C) : a.1.val ∉ O.rows 0 := by
    have := sub a m
    simp only [Box.rows,Set.mem_Icc]
    unfold Corridor at h
    omega
  rintro _ ⟨a,p,d,q,x,m,rfl⟩ (k|⟨a',d',⟨_,_,b⟩,y,z,e⟩)
  · exact out a p (m.iff_support.mp k).1.1
  obtain ⟨rfl,rfl,_⟩ := m.unique z e.symm
  have := sub a p
  have := sub d q
  unfold Corridor at h
  omega

theorem Corridor.protect (h : Corridor O i u) (sub : ∀ a ∈ C, i ≤ a.1 ∧ a.1 ≤ u)
    (k : F.Support C ⊆ (X : Set V)ᶜ) :
    F.Support C ⊆ grounds F O X :=
  fun _ m e ↦ e.elim (k m) (h.disjoint sub m)

theorem Corridor.shaft (h : Corridor O i u) (a : i ≤ v)
    (b : F.column j ⊆ (X : Set V)ᶜ) :
    F.Support (Mosaic.shaft v u j) ⊆ grounds F O X :=
  h.protect (fun _ m ↦ ⟨a.trans m.1,m.2.1⟩) (shaftIn.trans b)

theorem Corridor.plank (h : Corridor O i u) (a : i ≤ v) (b : v ≤ u)
    (k' : F.row v ⊆ (X : Set V)ᶜ) :
    F.Support (Mosaic.plank v j k) ⊆ grounds F O X :=
  h.protect (fun _ m ↦ by rw [m.1];exact ⟨a,b⟩) (plankIn.trans k')

theorem highway (h : Corridor O i u) (room : i.val + 2*(X.card+1) ≤ u.val+1)
    (a : F.column j ⊆ (X : Set V)ᶜ) (b : F.column k ⊆ (X : Set V)ᶜ) :
    Crawl F.graph (grounds F O X) (F.recv (i,j)) (F.send (u,k)) := by
  obtain ⟨t,l,d,e,y⟩ := freeRow (X := X) F j k (l := i.val) (u := u.val+1) room u.isLt
  apply turn (F := F.tight) (i := i) (u := u) (by omega) (by omega) e
  · exact h.protect (C := shaft i t j) (fun _ m ↦ ⟨m.1,m.2.1.trans (by omega)⟩) (shaftIn.trans a)
  · exact h.plank (by omega) (by omega) y
  exact h.shaft (by omega) b

theorem twoRows (l : ℕ) (h : l+2 ≤ r) (j k : Fin w) :
    ∃ i : Fin r, l ≤ i.val ∧ i.val < l+2 ∧ leads i j k := by
  let n := if j ≤ k then 0 else 1
  have t : n ≤ 1 := by unfold n; split <;> omega
  let x := if l%2 = n then l else l+1
  have g : l ≤ x ∧ x < l+2 ∧ x%2 = n := by unfold x;split <;>omega
  exact ⟨⟨x,by omega⟩,g.1,g.2.1,by simp [leads,g.2.2,n]; omega⟩

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
