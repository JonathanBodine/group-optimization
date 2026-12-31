import GeneralDeltaChallenges.FencesApproach

/-! # Reading a level cut at every high vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fences

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Terrace

variable {E V I J : Type} {h n m k r l i j : ℕ} {a b : E → V} {H : Set E}
  {A B C D X Y Z U S T : Set V} {R : ℕ → Set V} {o : V} {G : Scene E V}
  {f : V → ℕ} {P : ℕ → ℕ → Set V}

theorem shore : Shore := by
  intro E V _ G f l o X Y lev
  let K := {w | l ≤ f w}
  have member : o ∈ K := le_of_eq (lev.off o (by simp)).symm
  have pos := Fintype.card_pos_iff.mpr (show Nonempty K from ⟨o,member⟩)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt pos)
  let g := (Fintype.equivFinOfCardEq hj).symm
  let p := Subtype.val ∘ g
  have highAt (i) : l ≤ f (p i) := (g i).property
  have any (w : V) : w ∈ {w | f w < l} ∪ Set.range p := by
    rcases lt_or_ge (f w) l with h|h
    · exact Or.inl h
    exact Or.inr ⟨g.symm ⟨w,h⟩,by simp [p]⟩
  refine ⟨j,p,⟨fun _ h ↦ h.1,Subtype.val_injective.comp g.injective,
    fun i ↦ not_lt.mpr (highAt i),fun w _ ↦ any w,?_,fun _ _ ↦ ⟨any _,any _⟩⟩,highAt⟩
  intro i h
  exact ⟨fun h' ↦ (not_lt_of_ge (show l ≤ f (G.a i) from h.2.1)) h',
    fun h' ↦ (not_lt_of_ge (show l ≤ f (G.b i) from h.2.2)) h'⟩

end GroupOptimization.GeneralDeltaIP.Fences
