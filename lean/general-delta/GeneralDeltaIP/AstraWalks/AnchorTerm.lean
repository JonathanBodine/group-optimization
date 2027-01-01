import GeneralDeltaIP.AstraWalks.StandardBoxes
import GeneralDeltaIP.AstraWalks.Corridor
import GeneralDeltaIP.AstraWalks.Subrectangle
import GeneralDeltaIP.AstraWalks.Drum

/-! # Forward bottoms and reverse tops in a padded fence -/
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

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}


def term (F : Mosaic D r w) (pos : 0 < r) (side : Bool) (j : Fin w) :=
  if side then F.bottom pos j else mate (F.top pos j)

theorem term_inj (F : Mosaic D r w) (pos : 0 < r) (side : Bool) :
    Function.Injective (term F pos side) := by
  intro j k e
  cases side
  · have y : (F.recv (⟨0,pos⟩,j)).1 = (F.recv (⟨0,pos⟩,k)).1 :=
      show (term F pos _ j).1 = (term F pos _ k).1 from congrArg Prod.fst e
    exact congrArg Prod.snd ((F.receive _).unique (F.receive _) y).1
  have y : (F.send (⟨r-1,by omega⟩,j)).1 = (F.send (⟨r-1,by omega⟩,k)).1 :=
    show (term F pos _ j).1 = (term F pos _ k).1 from congrArg Prod.fst e
  exact congrArg Prod.snd ((F.sent _).unique (F.sent _) y).1

theorem termIn (F : Mosaic D r w) (pos : 0 < r) (side : Bool) (j : Fin w) :
    (term F pos side j).1 ∈ F.column j := by
  cases side
  · exact (F.receive (⟨0,pos⟩,j)).inside rfl rfl
  exact (F.sent (⟨r-1,by omega⟩,j)).inside rfl rfl

def steady (F : Mosaic D r w) (pos : 0 < r) (Ω : Finset V → Finset (State V)) (n : ℕ) :=
  ∀ X : Finset V, X.card ≤ n →
    (univ.filter fun j ↦ F.top pos j ∉ Ω X ∨ F.bottom pos j ∉ Ω X).card ≤ X.card

def band (O : Box r w) (l : ℕ) := {a : Cell r w | a.2.val ∈ O.cols l}

theorem bands {Z : Fin n → Box r w} (c : Separated (r := r) (w := w) Z l τ τ) :
    Pairwise fun i j ↦ Disjoint (F.Support (band (Z i) l)) (F.Support (band (Z j) l)) :=
  fun _ _ e ↦ apart (Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp (c.2 e).2 a b)

theorem forbiddenBand (O : Box r w) (h : O.Proper l τ τ) (p : 0 < l) :
    O.forbidden F ⊆ F.Support (band O l) :=
  (O.padded (by have := h.1; omega) p).trans
    (subSupport fun _ m ↦ m.2)

theorem freeBuffer (h : O.Proper l τ τ) (p : 0 < l)
    (u : i.val < τ ∨ r ≤ i.val+τ) (a : F.row i ⊆ (X : Set V)ᶜ) :
    F.row i ⊆ grounds F O X := by
  have z : i.val ∉ O.rows l := by
    simp only [Box.rows,Set.mem_Icc]
    unfold Box.Proper at h
    omega
  have g := Box.unobstructed (F := F) (by have := h.1;omega) p z
  exact fun _ m k ↦ k.elim (a m) (g m)

theorem freeColumn (h : O.Proper l τ τ) (p : 0 < l)
    (j : Fin w) (e : j.val ∉ O.cols l) (a : F.column j ⊆ (X : Set V)ᶜ) :
    F.column j ⊆ grounds F O X := by
  have g := Box.outside (F := F) (by have := h.1;omega) p e
  exact fun _ m k ↦ k.elim (a m) (g m)

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
