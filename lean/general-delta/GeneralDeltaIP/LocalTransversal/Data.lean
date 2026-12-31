import GeneralDeltaChallenges.LocalTransversal
import GroupOptimization.CongruencySubmodular.TransversalWithTables

/-! # Local menus on at most three membership bits

Use the relational form of Paper I, Theorem 6.1. Each observed vertex
has its own singleton chain and unused chains are empty.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.LocalTransversal

open Finset GroupOptimization.Positive
open scoped Classical

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V]

/-- The local tables and their reference tuple, shared by both signs. -/
structure Data (G I V : Type) [AddCommGroup G] [Fintype I] [DecidableEq V] where
  L : Finset (Finset V)
  ring : RingFamily L
  empty : ∅ ∈ L
  scope : I → Finset V
  size : ∀ i, (scope i).card ≤ 3
  A : I → Finset V → Finset (G × ℤ)
  ne : ∀ i, ∀ X ∈ L, (A i X).Nonempty
  depends : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, X ∩ scope i = Y ∩ scope i → A i X = A i Y
  uncross : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, ∀ a ∈ A i X, ∀ b ∈ A i Y,
    ∃ c ∈ A i (X ∩ Y), ∃ d ∈ A i (X ∪ Y), c + d = a + b
  ref : I → G × ℤ
  mem : ∀ i, ref i ∈ A i ∅
  fixed : ∀ i, ∀ a ∈ A i ∅, a.2 = (ref i).2
  zero : ∀ X ∈ L, ∀ a : I → G × ℤ, (∀ i, a i ∈ A i X) →
    (∑ i, (a i).1) = ∑ i, (ref i).1 → (∑ i, (a i).2) = 0

def slot (S : Finset V) (j : Fin 3) : Finset V :=
  if h : j.val < Fintype.card S then {((Fintype.equivFin S).symm ⟨j.val, h⟩).val} else ∅

theorem ordered_slot (L : Finset (Finset V)) (S : Finset V) (j : Fin 3) :
    Local.Ordered L (slot S j) := by
  intro X Y _ _
  unfold slot
  split
  · rename_i h
    let v := ((Fintype.equivFin S).symm ⟨j.val, h⟩).val
    by_cases hx : v ∈ X
    · right
      intro x hx'
      obtain ⟨_, rfl⟩ := mem_inter.mp hx' |>.imp_right mem_singleton.mp
      exact mem_inter.mpr ⟨hx, mem_singleton_self _⟩
    left
    intro x hx'
    obtain ⟨hy, rfl⟩ := mem_inter.mp hx' |>.imp_right mem_singleton.mp
    exact (hx hy).elim
  simp

theorem slot_read {S X Y : Finset V} (size : S.card ≤ 3)
    (same : ∀ j, X ∩ slot S j = Y ∩ slot S j) : X ∩ S = Y ∩ S := by
  ext x
  by_cases hx : x ∈ S
  · let i := Fintype.equivFin S ⟨x, hx⟩
    let j := Fin.castLE (show Fintype.card S ≤ 3 by simpa using size) i
    have eq : slot S j = {x} := by
      rw [slot, dite_eq_left (show j.val < Fintype.card S from i.isLt)]
      change {((Fintype.equivFin S).symm i).val} = {x}
      simp [i]
    have h := congrArg (fun U ↦ x ∈ U) (same j)
    simpa [eq, hx] using h
  simp [hx]

end GroupOptimization.GeneralDeltaIP.Packing.LocalTransversal
