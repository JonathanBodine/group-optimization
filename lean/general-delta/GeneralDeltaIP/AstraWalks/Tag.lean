import GeneralDeltaIP.AstraWalks.Mosaic
import GeneralDeltaIP.AstraWalks.Damage

/-! # Coordinates for marking a fence -/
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

abbrev Tag (r w : ℕ) := Cell r w × Cell r w × Fin 3
variable {u v : Tag r w} {t : V}


def tag (F : Mosaic D r w) (a d : Cell r w) (x : State V) : Tag r w :=
  (a,d,if x = F.recv a then 0 else if x = F.send a then 1 else 2)

def HasTag (F : Mosaic D r w) (t : V) (u : Tag r w) :=
  ∃ x : State V, x.1 = t ∧ F.On u.1 u.2.1 x ∧ u = F.tag u.1 u.2.1 x

def atom (F : Mosaic D r w) (t : V) :=
  if h : ∃ u, F.HasTag t u then some h.choose else none

theorem HasTag.eq (p : F.HasTag t u) (g : F.HasTag t v) : u = v := by
  obtain ⟨x,a,b,c⟩ := p
  obtain ⟨y,d,e,f⟩ := g
  obtain ⟨m,n,rfl⟩ := b.unique e (a.trans d.symm)
  exact c.trans (by rw [m,n]; exact f.symm)

theorem atom_iff : F.atom t = some u ↔ F.HasTag t u := by
  unfold atom
  split
  · rename_i h
    exact ⟨fun e ↦ Option.some.inj e ▸ h.choose_spec,
      fun k ↦ congrArg some (h.choose_spec.eq k)⟩
  rename_i h
  exact ⟨by simp, fun k ↦ (h ⟨_,k⟩).elim⟩

theorem On.atom (m : F.On a d x) : F.atom x.1 = some (F.tag a d x) :=
  atom_iff.mpr ⟨x,rfl,m,rfl⟩

theorem Nails.on (m : F.Nails a x) : F.On a a x := by
  rcases m with rfl|rfl
  · exact F.receive _
  exact F.sent _

theorem Nails.singleton (m : F.Nails a x) (k : F.atom t = some (F.tag a a x)) : t = x.1 := by
  obtain ⟨y,rfl,_,b⟩ := atom_iff.mp k
  have p := congrArg (fun z : Tag r w ↦ z.2.2) b
  by_cases h : x = F.recv a
  · have v : y = F.recv a := by
      by_contra n
      simp [tag,h,n] at p
      split at p <;> contradiction
    rw [v,h]
  have z := m.resolve_left h
  by_cases i : y = F.recv a
  · simp [tag,z,i,show F.send a ≠ F.recv a from z ▸ h] at p
  have v : y = F.send a := by
    by_contra n
    simp [tag,i,z,n,show F.send a ≠ F.recv a from z ▸ h] at p
  rw [v,z]

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
