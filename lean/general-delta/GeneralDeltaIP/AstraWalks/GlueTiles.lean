import GeneralDeltaIP.AstraWalks.Crawl
import GeneralDeltaIP.AstraWalks.Thinning

/-! # Joining the local path potentials -/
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


variable [AddCommGroup G]
open private line change_values from GeneralDeltaIP.AstraWalks.Integrate

namespace Mosaic

def level (J : Cell r w → Cell r w → State V → G) (F : Mosaic D r w) (a : Cell r w) :=
  J a a (F.send a)

theorem localValues (F : Mosaic D r w) (c : State V → State V → G) :
    ∃ J : Cell r w → Cell r w → State V → G, ∀ a d h,
      (F.path a d h).verts.IsChain (Flat c (J a d)) ∧ J a d (F.path a d h).start = 0 := by
  choose Q g using fun a d h ↦ line c _ (F.path a d h).nodup
  let J (a d : Cell r w) x := if h : a.Next d then Q a d h x - Q a d h (F.path a d h).start else 0
  refine ⟨J,?_⟩
  intro a d h
  exact ⟨change_values (g a d h) (Q a d h (F.path a d h).start) (fun _ _ ↦ dite_eq_left h),
    by simp [J,h]⟩

theorem onPotential (F : Mosaic D r w) (Q : Cell r w → Cell r w → State V → G) :
    ∃ φ, Potential φ ∧ ∀ a d x, F.On a d x → φ x = Q a d x := by
  let R (x : State V) := ∃ p : Cell r w × Cell r w, F.On p.1 p.2 x
  let U x := if h : R x then Q h.choose.1 h.choose.2 x else 0
  obtain ⟨φ,p,v⟩ := extend F.Uses (fun _ h ↦ h.ne) U
  refine ⟨φ,p,?_⟩
  intro a d x m
  have h : R x := ⟨(a,d),m⟩
  obtain ⟨s,t,_⟩ := m.unique h.choose_spec rfl
  rw [v _ m.used,show U x = _ from dite_eq_left h,s,t]

theorem flatten (F : Mosaic D r w) (c : State V → State V → G)
    (J : Cell r w → Cell r w → State V → G)
    (p : ∀ a d h, (F.path a d h).verts.IsChain (Flat c (J a d)) ∧
      J a d (F.path a d h).start = 0)
    (u : Cell r w → G) :
    ∃ φ, Potential φ ∧ ∀ a d h, (a = d ∨ u d = u a + (level J F a + J a d (F.recv d))) →
      ∀ x y, (F.path a d h).toDirWalk.HasArc x y → Flat c φ x y := by
  let b a d := if a = d then u a else u a + level J F a
  obtain ⟨φ,k,v⟩ := F.onPotential (fun a d x ↦ J a d x - (-b a d))
  have l a : φ (F.recv a) = u a := by
    have z := (p a a a.refl).2
    rw [F.start,ite_eq_left rfl] at z
    rw [v _ _ _ (F.receive _),z]
    simp [b]
  have r a : φ (F.send a) = u a + level J F a := by
    rw [v _ _ _ (F.sent _)]
    simp [b,level,add_comm]
  refine ⟨φ,k,?_⟩
  intro a d h g x y e
  refine follow (p _ _ h).1 (-b a d) ?_ e
  intro t m
  by_cases n : a = d
  · exact v _ _ _ ⟨h,m,.inl n⟩
  by_cases i : t = (F.path a d h).start
  · rw [i,(p _ _ h).2,F.start,ite_eq_right n,r]
    simp [b,n]
  by_cases j : t = (F.path a d h).finish
  · rw [j,F.stop,ite_eq_right n,l,g.resolve_left n]
    simp only [b,n,↓reduceIte]
    abel
  exact v _ _ _ ⟨h,m,.inr ⟨i,j⟩⟩

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
