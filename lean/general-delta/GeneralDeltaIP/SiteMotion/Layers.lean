import GeneralDeltaChallenges.SiteMotion

/-! # Signed layer identities for disjoint motions -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset
open scoped Classical

variable {n : ℕ} (A : Placement n) {x z : Fin n → ℤ} {P N : Finset (Fin n)}

theorem layers_even (even : ∀ i, x i % 2 = 0) : upper A x = lower A x := by
  funext j
  cases h : A j with
  | none => simp [lower, upper, layer, place, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have e := even i
    cases b <;> simp [lower, upper, layer, place, h, Stable.Box.act] <;> omega

theorem push_even (even : ∀ i, x i % 2 = 0) (P : Finset (Fin n)) :
    ∀ i, push x z P i % 2 = 0 := by
  intro i
  have e := even i
  unfold push
  split <;> omega

private theorem coordinates (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (sep : Disjoint P N) (j : Fin 3) :
    layerC A x z P N j = lower A (turn x z P N) j ∧
    layerE A x z P N j = upper A (turn x z P N) j ∧
    layerC A x z ∅ N j = min (layerC A x z P N j) (lower A x j) ∧
    layerE A x z ∅ N j = max (layerE A x z P N j) (lower A x j) ∧
    lower A (push x z P) j =
      min (max (layerC A x z P N j) (lower A x j)) (layerE A x z P N j) := by
  cases h : A j with
  | none => simp [layerC, layerE, rises, lower, upper, layer, place, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have e := even i
    have close := abs_le.mp (near i)
    rcases (show (i ∈ P ∧ i ∉ N) ∨ (i ∉ P ∧ i ∈ N) ∨ (i ∉ P ∧ i ∉ N) from by
      have : i ∈ P → i ∉ N := fun hp ↦ disjoint_left.mp sep hp
      tauto) with ⟨hp, hn⟩ | ⟨hp, hn⟩ | ⟨hp, hn⟩ <;>
      cases b <;>
      simp [layerC, layerE, rises, lower, upper, layer, place, turn, push,
        Stable.Box.act, h, hp, hn] <;>
      (try split_ifs) <;> omega

theorem layers_turn (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (sep : Disjoint P N) :
    layerC A x z P N = lower A (turn x z P N) ∧
    layerE A x z P N = upper A (turn x z P N) :=
  ⟨funext fun j ↦ (coordinates A even near sep j).1,
   funext fun j ↦ (coordinates A even near sep j).2.1⟩

theorem layers_push (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (sep : Disjoint P N) :
    layerC A x z ∅ N = layerC A x z P N ⊓ lower A x ∧
    layerE A x z ∅ N = layerE A x z P N ⊔ lower A x ∧
    lower A (push x z P) = (layerC A x z P N ⊔ lower A x) ⊓ layerE A x z P N :=
  ⟨funext fun j ↦ (coordinates A even near sep j).2.2.1,
   funext fun j ↦ (coordinates A even near sep j).2.2.2.1,
   funext fun j ↦ (coordinates A even near sep j).2.2.2.2⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
