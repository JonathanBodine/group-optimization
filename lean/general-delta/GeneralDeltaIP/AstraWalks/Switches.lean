import GeneralDeltaIP.AstraWalks.ContactWalks
import GeneralDeltaIP.AstraWalks.EndWalks

/-! # Concatenation with a marked piece outside the selected sector -/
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

variable [AddCommGroup G] [Fintype V]

theorem usable (L : Named f D) (γ : I → G) (tube : Rolled U Y)
    (sel : SectorAt q l r n lo left M) (rect : Rectangle Y F lo left n E)
    (large : 2*(m+1) ≤ l) (hw : m < w) (pos : 0 < r) (hq : 2 ≤ q)
    (b : O.Proper l l l)
    (c : ∀ j : Fin 2, Extract Y (inner q l) M f γ (condition Y j) m) :
    Usable F pos f O m := by
  intro X small
  have h : X.card < l := by omega
  let A := Clear Y X lo left r n
  have inc : A ⊆ ((X : Set V) ∪ O.forbidden F)ᶜ :=
    Set.compl_subset_compl.mpr (Set.union_subset_union_right _ (avoids rect b (by omega)))
  obtain ⟨j,d,t⟩ := ends tube sel rect (X := X) (by omega) (by omega) pos
  have chain {x y} (o : Out U A x) (i : Into U A y) :
      Crawl (directed f) A x y :=
    (join tube sel (by omega) hq o i).mono L.le le_rfl
  constructor
  · obtain ⟨x,y,z,v,o,i,p,k,g⟩ := c 0 _ sel.inner sel.noMarks X small _ (live_le tube X)
    have a := chain d (forward tube sel h o (by simpa [condition] using p)).1
    have b := chain d (backward tube sel h i (by simpa [condition] using k)).1
    have b' := b.rev
    rw [mate_twice] at b'
    have t := a.trans (g.project.trans b')
    exact ⟨j,j, t.mono le_rfl inc⟩
  obtain ⟨x,y,z,v,o,i,p,k,g⟩ := c 1 _ sel.inner sel.noMarks X small _ (live_le tube X)
  have a := chain (backward tube sel h o (by simpa [condition] using p)).2 t
  have b := chain (forward tube sel h i (by simpa [condition] using k)).2 t
  have z := a.rev
  rw [mate_twice] at z
  exact ⟨j,j,(z.trans (g.project.trans b)).mono le_rfl inc⟩

theorem nail (L : Named f D) (tube : Rolled U Y)
    (fam : Family f γ Ω (s-1)) (root : Rooted U Ω s)
    (rect : Rectangle Y F lo left n E) (hq : 2 ≤ q) (hs : s ≤ q) (hp : p < s)
    (hw : p < w) (hr : 2*l < r) : F.nailProperty Ω l l p := by
  intro X n
  obtain ⟨j,g⟩ := freeIn tube.loops E E.injective (n.trans_lt hw)
  let a : Cell r w := (⟨l,by omega⟩,j)
  refine ⟨a,le_rfl,by dsimp [a]; omega,F.recv a,?_,.inl rfl⟩
  rw [rect.recv]
  exact ringLive L tube hq fam root (by omega) hs (tube.recv _ _) g

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
