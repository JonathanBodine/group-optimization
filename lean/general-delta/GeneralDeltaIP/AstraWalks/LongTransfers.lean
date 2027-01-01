import GeneralDeltaIP.AstraWalks.OuterStub
import GeneralDeltaIP.AstraWalks.Arrival
import GeneralDeltaIP.AstraWalks.UnmarkedBox

/-! # The four types of forward transfers at surviving contacts -/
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

variable {X : Finset (Site V O)} {j k : Fin w} {i t : Fin r}

variable [AddCommGroup G] {χ : AddChar G ℂ} {g g' : G}

namespace Routing
variable (cfg : Routing N K J γ X l τ υ) {pos : 0 < r}
include cfg


theorem toBottom (pos : 0 < r) (a : intact F X p.1.val) (b : p.2 = true)
    (u : intact F X j) :
    Walk N K J γ X (depart p) (old (F.bottom pos j)) 0 := by
  have eq := (K p).after b
  have d := (K p).down.1
  rw [eq] at d
  dsimp only at d
  have o := cfg.box.2.2.2.1
  have k := cfg.room
  have h : Corridor O (K p).low.1 ⟨r-1,by omega⟩ := ⟨.inr (by omega),cfg.ord⟩
  have z := cfg.step (highway h (by dsimp only; omega) a.free u.free)
  rw [← (K p).bottom] at z
  simpa [Mosaic.bottom] using (cfg.departOut a b).trans z

theorem fromTop (pos : 0 < r) (a : intact F X p.1.val) (b : p.2 = false)
    (u : intact F X j) :
    Walk N K J γ X (old (F.top pos j)) (mate (depart p)) 0 := by
  have eq := (K p).before b
  have d := (K p).down.1
  rw [eq] at d
  dsimp only at d
  have o := cfg.box.2.2.1
  have k := cfg.room
  have h : Corridor O ⟨0,pos⟩ (K p).up.1 := ⟨.inl (by omega),cfg.ord⟩
  have z := cfg.step (highway h (by dsimp only; omega) u.free a.free)
  rw [← (K p).col] at z
  simpa [Mosaic.top] using z.trans (cfg.enterIn a b)

theorem below (pos : 0 < r) (e : intact F X p.1.val) (b : p.2 = true)
    (m : F.On a d x) (s : F.Safe X.toLeft ∅ a)
    (t : O.last.val+l < a.1.val) (v : d.1.val+υ < r) :
    Walk N K J γ X (depart p) (old x) 0 ∧
    ∀ j, intact F X j → Walk N K J γ X (old x) (old (F.bottom pos j)) 0 := by
  have eq := (K p).after b
  have z := (K p).down.1
  rw [eq] at z
  dsimp only at z
  have c := cfg.room
  have y := cfg.lower
  have u := m.step.dist
  obtain ⟨l',r'⟩ := atContact s m (O := O) ⟨.inr (by omega),cfg.ord⟩
  have k := arrive (i := (K p).low.1) s (O := O) ⟨.inr (by omega),cfg.ord⟩ (by omega) e.free
  rw [← (K p).bottom] at k
  refine ⟨by simpa using (cfg.departOut e b).trans (cfg.step (k.trans l')),?_⟩
  intro j g
  exact cfg.step (r'.trans (leave (i := ⟨r-1,by omega⟩) s m.step ⟨.inr (by omega),cfg.ord⟩
    (by dsimp only;omega) g.free))

theorem above (pos : 0 < r) (e : intact F X p.1.val) (b : p.2 = false)
    (m : F.On a d x) (s : F.Safe X.toLeft ∅ a)
    (t : d.1.val+l < O.first.val) (v : τ ≤ a.1.val) :
    Walk N K J γ X (old x) (mate (depart p)) 0 ∧
    ∀ j, intact F X j → Walk N K J γ X (old (F.top pos j)) (old x) 0 := by
  have eq := (K p).before b
  have z := (K p).down.1
  rw [eq] at z
  dsimp only at z
  have c := cfg.room
  have y := cfg.upper
  have u := m.step.dist
  obtain ⟨l',r'⟩ := atContact s m (O := O) ⟨.inl (by omega),cfg.ord⟩
  have k := leave (i := (K p).up.1) s m.step (O := O) ⟨.inl (by omega),cfg.ord⟩ (by omega) e.free
  rw [← (K p).col] at k
  refine ⟨by simpa using (cfg.step (r'.trans k)).trans (cfg.enterIn e b),?_⟩
  intro j g
  exact cfg.step ((arrive (i := ⟨0,pos⟩) s ⟨.inl (by omega),cfg.ord⟩
    (by dsimp only;omega) g.free).trans l')

end Routing
end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
