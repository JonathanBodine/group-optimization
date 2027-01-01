import GeneralDeltaIP.AstraWalks.Extreme

/-! # From a bottom to an outer ring and from an outer ring to a top -/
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

open LinkageWall RootedWall
namespace Drum

variable {U : WallSubdivision D q} {u v e j : Cell (2*q) q} {i k : Fin q}

open Tape
variable {Y : Mosaic D (2*q) q} {L : Named f D}
  {M : Finset (Mosaic.Tag (2*q) q)}

variable {lo left : ℕ}

variable {E : Fin w ↪o Fin q} {O : Box r w}


theorem straight {a b : Fin (2*q)}
    (h : loop U i ⊆ (X : Set V)ᶜ) (tube : Rolled U Y) (m : a < b)
    (o : b.val ≤ lo ∨ lo+r ≤ a.val+1) :
    Crawl D (Clear Y X lo left r n) (Y.send (a,i)) (Y.recv (b,i)) := by
  let C := {u : Cell (2*q) q | u.2 = i ∧ a ≤ u.1 ∧ u.1 ≤ b}
  have p : Y.Support C ⊆ Clear Y X lo left r n := by
    intro t k
    rintro (hit|hit)
    · obtain ⟨u,v,d,w,x,m,rfl⟩ := k
      exact h (tube.subset i (m.inside v.1 w.1)) hit
    have dis : Disjoint C (field q lo left r n) := by
      apply Set.disjoint_left.mpr
      simp only [C,field,Set.mem_ofPred_eq]
      intro z
      omega
    exact Set.disjoint_left.mp (Mosaic.apart dis) k hit
  exact Mosaic.descending p m fun _ g h ↦ ⟨rfl,g,h⟩

theorem ends (tube : Rolled U Y) (sel : SectorAt q l r n lo left M)
    (rect : Rectangle Y F lo left n E) (h : 2*(X.card+1) ≤ l) (hw : X.card < w)
    (pos : 0 < r) :
    ∃ j, Out U (Clear Y X lo left r n) (F.bottom pos j) ∧
      Into U (Clear Y X lo left r n) (F.top pos j) := by
  obtain ⟨j,z⟩ := freeIn tube.loops E E.injective hw
  have u := sel.first
  have v := sel.last
  have y := sel.start
  have t := sel.stop
  have e := rect.bound j
  obtain ⟨a,_,b,g,k⟩ := freeRow (X := X) Y (E j) (E j) (l := 0) (u := lo)
    (by omega) (by omega)
  obtain ⟨c,m,_,_,s⟩ := freeRow (X := X) Y (E j) (E j) (l := lo+r) (u := 2*q)
    (by omega) le_rfl
  have p := sideAccess tube sel (by omega) a (clearRow (.inl b) k) (E j) (by omega) (by omega)
  have d := sideAccess tube sel (by omega) c (clearRow (.inr m) s) (E j) (by omega) (by omega)
  refine ⟨j,?_,?_⟩
  · rw [Mosaic.bottom,rect.send]
    exact d.2.before ((straight z tube (by simp only [Fin.lt_def]; omega)
      (.inr (by dsimp only; omega))).trans (Mosaic.useCore (clearRow (.inr m) s) _ rfl))
  rw [Mosaic.top,rect.recv]
  exact p.1.after ((Mosaic.useCore (clearRow (.inl b) k) _ rfl).trans
    (straight z tube (by simp only [Fin.lt_def]; omega) (.inl (by dsimp only; omega))))

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
