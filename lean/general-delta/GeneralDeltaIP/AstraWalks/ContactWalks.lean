import GeneralDeltaIP.AstraWalks.Extreme
import GeneralDeltaIP.AstraWalks.BetweenTiles

/-! # Local access to the extreme rings at surviving switch contacts -/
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


theorem contact (tube : Rolled U Y) (sel : SectorAt q l r n lo left M) (h : X.card < l)
    (t : Touch Y (inner q l) M X (live U X) x) :
    ∃ y, Y.Uses y ∧ y.1 = x.1 ∧ Into U (Clear Y X lo left r n) y ∧
      Out U (Clear Y X lo left r n) y := by
  obtain ⟨a,d,y,m,g,i,j,t,s⟩ := t
  obtain ⟨u,v⟩ := sel.marked _ t
  change a.1.val+1 < lo ∨ lo+r < a.1.val at u
  change a.2.val+1 < left ∨ left+n < a.2.val at v
  have p := m.step.dist
  have ar : Outside a.1 lo r := by unfold Outside; omega
  have dr : Outside d.1 lo r := by unfold Outside; omega
  have ac : Outside a.2 left n := by unfold Outside; omega
  have dc : Outside d.2 left n := by unfold Outside; omega
  have clear : Y.Support {u | u = a ∨ u = d} ⊆ Clear Y X lo left r n := by
    intro v z
    rintro (hit|hit)
    · exact s.region m.step z hit
    have dis : Disjoint {u | u = a ∨ u = d} (field q lo left r n) := by
      apply Set.disjoint_left.mpr
      simp only [Set.mem_ofPred_eq,field]
      rintro _ (rfl|rfl) <;> omega
    exact Set.disjoint_left.mp (Mosaic.apart dis) z hit
  obtain ⟨b,e⟩ := Mosaic.throughCells (C := {u | u = a ∨ u = d}) m (Or.inl rfl) (Or.inr rfl) clear
  refine ⟨y,m.used,g,?_⟩
  rcases s with s|s
  · have f := clearRow (left := left) (n := n) ar
      (Mosaic.firsts_row _ (s a.1 (by omega) (by omega)))
    have z := clearRow (left := left) (n := n) dr
      (Mosaic.firsts_row _ (s d.1 (by omega) (by omega)))
    exact ⟨(sideAccess tube sel h _ f a.2 i.1 i.2).1.after b,
      (sideAccess tube sel h _ z d.2 j.1 j.2).2.before e⟩
  have f := clearLoop (lo := lo) (r := r) tube ac (intact (s a.2 (by omega) (by omega)).2)
  have z := clearLoop (lo := lo) (r := r) tube dc (intact (s d.2 (by omega) (by omega)).2)
  exact ⟨⟨_,⟨_,tube.recv _ _,f⟩,b⟩,⟨_,⟨_,tube.send _ _,z⟩,e⟩⟩

def Access (U : WallSubdivision D q) (A : Set V) (x : State V) :=
  Into U A x ∧ Out U A x

theorem forward (tube : Rolled U Y) (sel : SectorAt q l r n lo left M) (h : X.card < l)
    (t : Touch Y (inner q l) M X (live U X) x) (p : Y.Uses x) :
    Access U (Clear Y X lo left r n) x := by
  obtain ⟨y,m,g,ok⟩ := contact tube sel h t
  obtain rfl := m.unique p g
  exact ok

theorem backward (tube : Rolled U Y) (sel : SectorAt q l r n lo left M) (h : X.card < l)
    (t : Touch Y (inner q l) M X (live U X) x) (p : ¬Y.Uses x) :
    Access U (Clear Y X lo left r n) (mate x) := by
  obtain ⟨y,m,g,ok⟩ := contact tube sel h t
  rcases mate_cases g with rfl|e
  · exact (p m).elim
  rw [← e]
  exact ok

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
