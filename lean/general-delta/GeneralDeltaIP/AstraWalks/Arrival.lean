import GeneralDeltaIP.AstraWalks.Corridor

/-! # Approach to, and departure from, an undamaged marked tile -/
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


theorem arrive (s : F.Safe X ∅ a) (h : Corridor O i a.1)
    (room : i.val + 2*(X.card+1) ≤ a.1.val) (k : F.column j ⊆ (X : Set V)ᶜ) :
    Crawl F.graph (grounds F O X) (F.recv (i,j)) (F.recv a) := by
  obtain ⟨t,p,q,e,u,v⟩ : ∃ t : Fin r, i ≤ t ∧ t < a.1 ∧ leads t j a.2 ∧
      F.row t ⊆ (X : Set V)ᶜ ∧ F.Support (shaft t a.1 a.2) ⊆ (X : Set V)ᶜ := by
    rcases s with rows|cols
    · obtain ⟨t,p,q,e⟩ := twoRows (r := r) (a.1.val-2) (by omega) j a.2
      refine ⟨t,by omega,by omega,e,firsts_row t (rows t (by omega) (by omega)),?_⟩
      apply firsts_clear
      rintro d ⟨g,z,_⟩
      exact .inl (rows _ (by omega) (by omega))
    obtain ⟨t,p,q,e,y⟩ := freeRow (X := X) F j a.2 (l := i.val) (u := a.1.val)
      room a.1.isLt.le
    exact ⟨t,p,q,e,y,shaftIn.trans (firsts_column _ (cols _ (by omega) (by omega)).1)⟩
  have b : F.tight.Support (shaft i t j) ⊆ grounds F O X :=
    h.protect (C := shaft i t j) (fun _ m ↦ ⟨m.1,m.2.1.trans q.le⟩) (shaftIn.trans k)
  have c : F.tight.Support (plank t j a.2) ⊆ grounds F O X := h.plank p q.le u
  have d : F.tight.Support (shaft t a.1 a.2) ⊆ grounds F O X :=
    h.protect (C := shaft t a.1 a.2) (fun _ m ↦ ⟨p.trans m.1,m.2.1⟩) v
  exact (downRecv b p).trans ((crossPlank c e).trans
    (descending d q fun _ l r ↦ ⟨l,r,rfl⟩))

theorem leave (s : F.Safe X ∅ a) (m : a.Next d) (h : Corridor O d.1 i)
    (room : d.1.val + 2*(X.card+1) ≤ i.val) (k : F.column j ⊆ (X : Set V)ᶜ) :
    Crawl F.graph (grounds F O X) (F.send d) (F.send (i,j)) := by
  have n := m.dist
  obtain ⟨t,p,q,e,u,v⟩ : ∃ t : Fin r, d.1 < t ∧ t ≤ i ∧ leads t d.2 j ∧
      F.row t ⊆ (X : Set V)ᶜ ∧ F.Support (shaft d.1 t d.2) ⊆ (X : Set V)ᶜ := by
    rcases s with rows|cols
    · obtain ⟨t,p,q,e⟩ := twoRows (r := r) (d.1.val+1) (by omega) d.2 j
      refine ⟨t,by omega,by omega,e,firsts_row t (rows t (by omega) (by omega)),?_⟩
      apply firsts_clear
      rintro v ⟨g,z,_⟩
      exact .inl (rows _ (by omega) (by omega))
    obtain ⟨t,p,q,e,y⟩ := freeRow (X := X) F d.2 j (l := d.1.val+1) (u := i.val+1)
      (by omega) i.isLt
    exact ⟨t,by omega,by omega,e,y,shaftIn.trans
      (firsts_column _ (cols d.2 (by omega) (by omega)).1)⟩
  have b : F.tight.Support (shaft d.1 t d.2) ⊆ grounds F O X :=
    h.protect (C := shaft d.1 t d.2) (fun _ m ↦ ⟨m.1,m.2.1.trans q⟩) v
  have c : F.tight.Support (plank t d.2 j) ⊆ grounds F O X := h.plank p.le q u
  have y : F.tight.Support (shaft t i j) ⊆ grounds F O X := h.shaft p.le k
  exact (descending b p (fun _ l r ↦ ⟨l,r,rfl⟩)).trans
    ((crossPlank c e).trans (downSend y q))

theorem atContact (s : F.Safe X ∅ a) (m : F.On a d x) (h : Corridor O a.1 d.1) :
    Crawl F.graph (grounds F O X) (F.recv a) x ∧ Crawl F.graph (grounds F O X) x (F.send d) := by
  have v := m.step.dist
  exact throughCells (F := F.tight) (C := {u | u = a ∨ u = d}) m (Or.inl rfl) (Or.inr rfl)
    (h.protect (F := F) (C := {u | u = a ∨ u = d}) (by rintro u (rfl|rfl) <;> omega)
      (s.region m.step))

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
