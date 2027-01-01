import GeneralDeltaIP.AstraWalks.Sectors

/-! # Region in which switch walks must stay -/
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

def field (q lo left r n : ℕ) := {a : Cell (2*q) q |
  lo < a.1.val ∧ a.1.val+1 < lo+r ∧ left ≤ a.2.val ∧ a.2.val < left+n}

def Outside (a : Fin w) (lo r : ℕ) := a.val < lo ∨ lo+r ≤ a.val

theorem SectorAt.noMarks (sel : SectorAt q l r n lo left M) :
    ∀ z ∈ M, z.1 ∉ field q lo left r n := by
  intro z h t
  have := sel.marked z h
  unfold field at t
  simp only [Set.mem_ofPred_eq] at t
  omega

theorem SectorAt.inner (sel : SectorAt q l r n lo left M) :
    field q lo left r n ⊆ inner q l := by
  have := sel.start
  have := sel.stop
  simp only [field,Drum.inner,Set.ofPred_subset_ofPred]
  intro a
  omega

theorem avoids (rect : Rectangle Y F lo left n E) (b : O.Proper l l l) (hl : 0 < l) :
    O.forbidden F ⊆ Y.Support (field q lo left r n) := by
  intro v t
  obtain ⟨a,u,d,v,x,m,rfl⟩ := b.inner hl t
  obtain ⟨i,j,h,g,k,w⟩ := rect.tiles m
  apply h.inside <;> simp only [field,Set.mem_ofPred_eq] at u v ⊢ <;> omega

def Clear (Y : Mosaic D (2*q) q) (X : Finset V) (lo left r n : ℕ) :=
  ((X : Set V) ∪ Y.Support (field q lo left r n))ᶜ

theorem clearRow {a : Fin (2*q)} (o : Outside a lo r)
    (p : Y.row a ⊆ (X : Set V)ᶜ) : Y.row a ⊆ Clear Y X lo left r n := by
  intro x m
  rintro (t|t)
  · exact p m t
  apply Set.disjoint_left.mp (Mosaic.apart (F := Y)
    (C := {u | u.1 = a}) (B := field q lo left r n) ?_) m t
  apply Set.disjoint_left.mpr
  simp only [field,Set.mem_ofPred_eq]
  unfold Outside at o
  intro i
  omega

theorem clearLoop (tube : Rolled U Y) (o : Outside i left n)
    (p : loop U i ⊆ (X : Set V)ᶜ) : loop U i ⊆ Clear Y X lo left r n := by
  intro t m
  rintro (z|z)
  · exact p m z
  obtain ⟨x,m,rfl⟩ := m
  obtain ⟨a,u,d,v,y,g,e⟩ := z
  have := tube.chart g m e
  simp only [field,Set.mem_ofPred_eq] at u
  unfold Outside at o
  omega

theorem outsideTile {P Q : ℕ} (Y : Mosaic D P Q) {a d : Cell P Q} (k : a.Next d)
    {C : Set (Cell P Q)} (t : a ∉ C) (s : d ∉ C)
    (m : ∀ x ∈ (Y.path a d k).verts, x.1 ∉ X) :
    ∀ x ∈ (Y.path a d k).verts, x.1 ∈ ((X : Set V) ∪ Y.Support C)ᶜ := by
  intro x h
  rintro (e|e)
  · exact m _ h e
  rcases Mosaic.classify h with b|b|b
  · exact t (b.iff_support.mp e).1
  · exact s (b.iff_support.mp e).1
  exact t (b.iff_support.mp e).1

def live (U : WallSubdivision D q) (X : Finset V) := hits (loop U) univ X

theorem live_le (tube : Rolled U Y) (X : Finset V) : (live U X).card ≤ X.card :=
  hits_bound _ _ _ tube.loops

theorem intact (m : i ∉ live U X) : loop U i ⊆ (X : Set V)ᶜ := by
  by_contra n
  exact m (mem_filter.mpr ⟨mem_univ _,n⟩)

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
