import GeneralDeltaIP.AstraWalks.Side

/-! # Outer rings and the entrance and exit columns -/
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

def Hub (U : WallSubdivision D q) (A : Set V) (x : State V) :=
  ∃ i, x ∈ ringVertices U i ∧ loop U i ⊆ A

def Out (U : WallSubdivision D q) (A : Set V) (x : State V) :=
  ∃ y, Hub U A y ∧ Crawl D A x y

def Into (U : WallSubdivision D q) (A : Set V) (x : State V) :=
  ∃ y, Hub U A y ∧ Crawl D A y x

theorem Hub.free (h : Hub U A x) : x.1 ∈ A := by
  obtain ⟨i,p,g⟩ := h
  exact g ⟨x,p,rfl⟩

theorem Hub.out (h : Hub U A x) : Out U A x := ⟨x,h,.refl h.free⟩
theorem Hub.into (h : Hub U A x) : Into U A x := ⟨x,h,.refl h.free⟩

theorem Out.before (h : Out U A y) (p : Crawl D A x y) : Out U A x := by
  obtain ⟨z,m,t⟩ := h
  exact ⟨z,m,p.trans t⟩

theorem Into.after (h : Into U A x) (p : Crawl D A x y) : Into U A y := by
  obtain ⟨z,m,t⟩ := h
  exact ⟨z,m,t.trans p⟩

theorem join [Fintype V] (tube : Rolled U Y) (sel : SectorAt q l r n lo left M)
    (h : 2*(X.card+1) ≤ l) (hq : 2 ≤ q)
    (a : Out U (Clear Y X lo left r n) x) (b : Into U (Clear Y X lo left r n) y) :
    Crawl D (Clear Y X lo left r n) x y := by
  obtain ⟨z,⟨i,c,s⟩,p⟩ := a
  obtain ⟨t,⟨j,d,u⟩,w⟩ := b
  obtain ⟨a,_,v,r',g⟩ := freeRow (X := X) Y i j (l := 0) (u := l)
    (by omega) (by have := sel.last; omega)
  exact p.trans ((tube.transfer hq c d s u
    ⟨a,r',clearRow (.inl (v.trans_le sel.first)) g⟩).trans w)

theorem extreme (tube : Rolled U Y) (sel : SectorAt q l r n lo left M)
    (h : X.card < l) :
    ∃ i j : Fin q, i.val < l ∧ q ≤ j.val+l ∧
      loop U i ⊆ Clear Y X lo left r n ∧ loop U j ⊆ Clear Y X lo left r n := by
  have t := sel.stop
  have e := sel.start
  let a (i : Fin l) : Fin q := ⟨i.val,by omega⟩
  let b (i : Fin l) : Fin q := ⟨q-l+i.val,by omega⟩
  obtain ⟨i,p⟩ := freeIn tube.loops a (by intro i j k; simpa [Fin.ext_iff,a] using k) h
  obtain ⟨j,z⟩ := freeIn tube.loops b (by intro i j k; simpa [Fin.ext_iff,b] using k) h
  have v : (b j).val = q-l+j.val := rfl
  exact ⟨a i,b j,i.isLt,by omega,clearLoop tube (.inl (i.isLt.trans_le e)) p,
    clearLoop tube (.inr (by omega)) z⟩

theorem sideAccess (tube : Rolled U Y) (sel : SectorAt q l r n lo left M)
    (h : X.card < l) (a : Fin (2*q)) (row : Y.row a ⊆ Clear Y X lo left r n)
    (i : Fin q) (li : l ≤ i.val) (ri : i.val+l < q) :
    Into U (Clear Y X lo left r n) (Y.recv (a,i)) ∧
    Out U (Clear Y X lo left r n) (Y.send (a,i)) := by
  obtain ⟨k,j,lk,rj,s,t⟩ := extreme tube sel h
  by_cases e : a.val % 2 = 0
  · exact ⟨⟨_,⟨_,tube.send a k,s⟩,Mosaic.across row (by simp [RunsRight,e];omega)⟩,
      ⟨_,⟨_,tube.recv a j,t⟩,Mosaic.across row (by simp [RunsRight,e];omega)⟩⟩
  exact ⟨⟨_,⟨_,tube.send a j,t⟩,Mosaic.across row (by simp [RunsRight,e];omega)⟩,
    ⟨_,⟨_,tube.recv a k,s⟩,Mosaic.across row (by simp [RunsRight,e];omega)⟩⟩

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
