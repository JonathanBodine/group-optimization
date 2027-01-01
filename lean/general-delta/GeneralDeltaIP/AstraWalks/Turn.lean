import GeneralDeltaIP.AstraWalks.RoutesGrid
import GeneralDeltaIP.AstraWalks.TightGraph

/-! # Descend, transfer on a row, and descend again within a prescribed region -/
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


namespace Mosaic
variable {i t u : Fin r} {j k : Fin w}

def shaft (i t : Fin r) (j : Fin w) := {a : Cell r w | i ≤ a.1 ∧ a.1 ≤ t ∧ a.2 = j}
def plank (t : Fin r) (j k : Fin w) := {a : Cell r w | a.1 = t ∧ Between j k a.2}

theorem subSupport {C H : Set (Cell r w)} (p : C ⊆ H) : F.Support C ⊆ F.Support H := by
  rintro _ ⟨_,a,_,b,_,m,rfl⟩
  exact m.inside (p a) (p b)

theorem shaftIn : F.Support (shaft i t j) ⊆ F.column j := subSupport fun _ m ↦ m.2.2
theorem plankIn : F.Support (plank t j k) ⊆ F.row t := subSupport fun _ m ↦ m.1

theorem downRecv (h : F.Support (shaft i t j) ⊆ A) (e : i ≤ t) :
    Crawl D A (F.recv (i,j)) (F.recv (t,j)) := by
  have a := useCore h (i,j) ⟨le_rfl,e,rfl⟩
  rcases e.eq_or_lt with m|m
  · rw [← m];exact .refl a.1
  exact a.trans (descending h m fun _ l r ↦ ⟨l,r,rfl⟩)

theorem downSend (h : F.Support (shaft i t j) ⊆ A) (e : i ≤ t) :
    Crawl D A (F.send (i,j)) (F.send (t,j)) := by
  have a := useCore h (t,j) ⟨e,le_rfl,rfl⟩
  rcases e.eq_or_lt with m|m
  · rw [m];exact .refl a.end_mem
  exact (descending h m (fun _ l r ↦ ⟨l,r,rfl⟩)).trans a

theorem crossPlank (h : F.Support (plank t j k) ⊆ A) (e : leads t j k) :
    Crawl D A (F.recv (t,j)) (F.send (t,k)) := by
  have a := useCore h (t,j) ⟨rfl,by dsimp only [Between]; omega⟩
  have b := useCore h (t,k) ⟨rfl,by dsimp only [Between]; omega⟩
  by_cases m : j = k
  · rw [← m];exact a
  have d : RunsRight t j k := by
    unfold leads at e
    unfold RunsRight
    split at e <;> rename_i z <;> simp only [z,↓reduceIte] <;> omega
  exact a.trans ((along h d fun _ v ↦ ⟨rfl,v⟩).trans b)

theorem turn (e : i ≤ t) (d : t ≤ u) (r : leads t j k)
    (a : F.Support (shaft i t j) ⊆ A) (b : F.Support (plank t j k) ⊆ A)
    (c : F.Support (shaft t u k) ⊆ A) :
    Crawl D A (F.recv (i,j)) (F.send (u,k)) :=
  (downRecv a e).trans ((crossPlank b r).trans (downSend c d))

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
