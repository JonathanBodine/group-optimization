import GeneralDeltaIP.AstraWalks.Mosaic
import GeneralDeltaIP.AstraWalks.Shorten

/-! # Potentials at crossings in selected columns -/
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


variable [AddCommGroup G] {W : ℕ}

namespace Mosaic

private theorem increments (c : Fin n → Fin n → G) :
    ∃ u : Fin n → G, ∀ i j, i.val + 1 = j.val → u j = u i + c i j := by
  let C (i : ℕ) := if h : i+1 < n then c ⟨i,by omega⟩ ⟨i+1,h⟩ else 0
  refine ⟨fun i ↦ ∑ k ∈ range i.val, C k,?_⟩
  rintro ⟨i,hi⟩ ⟨j,hj⟩ rfl'
  dsimp only at rfl' ⊢
  subst j
  rw [sum_range_succ]
  simp [C,hj]

theorem horizontal (c : Cell r w → Cell r w → G) :
    ∃ u : Cell r w → G, ∀ a d, Cell.Across a d → u d = u a + c a d := by
  choose v h using fun i : Fin r ↦ increments
    (fun j k : Fin w ↦ if i.val % 2 = 0 then c (i,j) (i,k) else -c (i,k) (i,j))
  refine ⟨fun a ↦ v a.1 a.2,?_⟩
  rintro ⟨i,j⟩ ⟨k,t⟩ ⟨e,z⟩
  dsimp only at e z ⊢
  subst k
  split at z <;> rename_i q
  · simpa [q] using h i _ _ z
  have y := h i _ _ z
  rw [ite_eq_right q] at y
  exact (eq_add_neg_iff_add_eq.mp y).symm

theorem vertical (c : Cell r w → Cell r w → G) :
    ∃ v : Cell r w → G, ∀ a d, Cell.Down a d → v d = v a + c a d := by
  choose v h using fun j : Fin w ↦ increments (fun i k : Fin r ↦ c (i,j) (k,j))
  refine ⟨fun a ↦ v a.2 a.1,?_⟩
  rintro ⟨i,j⟩ ⟨k,t⟩ ⟨e,z⟩
  dsimp only at e z ⊢
  subst t
  exact h j i k e

theorem offsets [Fintype G] (c : Cell r W → Cell r W → G)
    (hn : w * Fintype.card G ^ r ≤ W) :
    ∃ (e : Fin w ↪o Fin W) (u : Cell r W → G), ∀ a d,
      Cell.Across a d ∨ Cell.Down a d ∧ (∃ j, a.2 = e j) → u d = u a + c a d := by
  obtain ⟨u,p⟩ := horizontal c
  obtain ⟨v,q⟩ := vertical c
  obtain ⟨e,b,z⟩ := monochrome (w := w) (fun j i ↦ u (i,j) - v (i,j))
    (by simpa [Fintype.card_fun] using hn)
  have y (a : Cell r W) (j) (m : a.2 = e j) : u a - b a.1 = v a := by
    have s : u a - v a = b a.1 := by simpa [← m] using congrFun (z j) a.1
    rw [← s,sub_sub_cancel]
  refine ⟨e,fun a ↦ u a - b a.1,?_⟩
  rintro a d (t|⟨t,j,m⟩) <;> dsimp only
  · rw [p _ _ t,t.1]
    abel
  rw [y a j m,y d j (t.2.symm.trans m),q _ _ t]

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
