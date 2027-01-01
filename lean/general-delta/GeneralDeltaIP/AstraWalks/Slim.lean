import GeneralDeltaIP.AstraWalks.CutOut
import GeneralDeltaIP.AstraWalks.Offsets
import GeneralDeltaIP.AstraWalks.GlueTiles

/-! # Thinning in the elementary representation -/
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

variable {R W : ℕ} {u v : Cell R W}

variable {N : Narrow r w R W} {Y : Mosaic D R W}

namespace Narrow
open Relation


variable [AddCommGroup G] [Fintype G]

def trim (e : Fin w ↪o Fin W) : Narrow r w r W :=
  ⟨(OrderIso.refl _).toOrderEmbedding,e,fun _ _ h ↦ h,fun _ ↦ rfl⟩

theorem slim {Y : Mosaic D r W} (L : Named f D) (γ : I → G) (hn : w * Fintype.card G ^ r ≤ W) :
    ∃ (e : Fin w ↪o Fin W) (F : Mosaic D r w) (φ : State V → G),
      (trim e).CutOut Y F ∧ Potential φ ∧ F.Blank (L.cost (shift f γ φ)) := by
  obtain ⟨J,p⟩ := Y.localValues (L.cost γ)
  obtain ⟨e,u,q⟩ := Mosaic.offsets
    (fun a d ↦ Mosaic.level J Y a + J a d (Y.recv d)) hn
  obtain ⟨φ,h,g⟩ := Y.flatten _ J p u
  obtain ⟨F,t⟩ := (trim e).select Y
  refine ⟨e,F,φ,t,h,?_⟩
  rintro x y ⟨a,d,i,k⟩
  obtain ⟨j,l,m,n,v⟩ := t.arcs _ _ _ _ _ k
  have o := (is_arc v).1
  rw [Named.cost,dite_eq_left o,shifted h (L.valid o)]
  have z : j = l ∨ j.Across l ∨ j.Down l ∧ ∃ t, j.2 = e t := by
    rcases n with rfl|ac|dn
    · exact .inl rfl
    · exact .inr (.inl ac)
    refine .inr (.inr ⟨dn,?_⟩)
    rcases m with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,m⟩
    · exact ⟨a.2,rfl⟩
    · exact ⟨a.2,rfl⟩
    have same := m.1.1.trans m.2.1.1.symm
    have := dn.1
    omega
  have b := g j l n (z.imp_right (q _ _)) x y v
  unfold Flat Named.cost at b
  rwa [dite_eq_left o] at b

end Narrow
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
