import GeneralDeltaChallenges.TerraceMargin
import GeneralDeltaIP.TerraceInduced.Results

/-! # Constructing a frontier from a barrier below the deep levels -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph Scenery

theorem split : Split := by
  intro E V M n G S p A B P H U f o D K Y margin apex barrier shallow
  let R := induced G.a G.b ((G.graph \ S) \ discarded A B P) Dᶜ
  have off : o ∉ D ∪ K := fun h ↦ apex (shallow h).1
  have center : o ∈ D ∪ Set.range (contacts o K) := Or.inr ⟨none,rfl⟩
  have cover : D ∪ K ⊆ D ∪ Set.range (contacts o K) := by
    rintro x (hx | hx)
    · exact Or.inl hx
    exact Or.inr ⟨some ⟨x,hx⟩,rfl⟩
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rintro (_|x) (_|y) eq
    · rfl
    · exact (off (Or.inr ((show o = y.val from eq).symm ▸ y.property))).elim
    · exact (off (Or.inr ((show x.val = o from eq) ▸ x.property))).elim
    exact congrArg some (Subtype.ext eq)
  · rintro (_|x)
    · exact fun h ↦ off (Or.inl h)
    exact fun h ↦ Set.disjoint_left.mp barrier.apart h x.property
  · intro x hx
    rcases margin.border hx with rfl | hs
    · exact center
    exact cover (barrier.side hs)
  · intro i hi
    have left : i.val ∈ (G.graph \ S) \ discarded A B P :=
      ⟨hi,fun h ↦ i.property (Or.inl h)⟩
    have hit : G.a i.val ∈ D ∨ G.b i.val ∈ D := by
      by_cases h : G.a i.val ∈ D
      · exact Or.inl h
      right
      by_contra miss
      exact i.property (Or.inr ⟨left,h,miss⟩)
    rcases margin.outer i.val left with ordinary | a | b
    · have edge := (adjacent G.a G.b H (G.a i.val) (G.b i.val)).mpr
        ⟨i.val,ordinary,Or.inl ⟨rfl,rfl⟩⟩
      rcases hit with ha | hb
      · exact ⟨Or.inl ha,cover (barrier.stop _ ha _ edge)⟩
      exact ⟨cover (barrier.stop _ hb _ edge.flip),Or.inl hb⟩
    · have hb := hit.resolve_left (fun ha ↦ off (Or.inl (a ▸ ha)))
      exact ⟨a.symm ▸ center,Or.inl hb⟩
    have ha := hit.resolve_right (fun hb ↦ off (Or.inl (b ▸ hb)))
    exact ⟨Or.inl ha,b.symm ▸ center⟩
  · exact fun i ↦ ⟨i.property.1.1.1,i.property.2⟩
  · exact Set.disjoint_left.mpr fun _ he ↦ he.1.1.2
  exact fun i h ↦ (Nat.not_lt_of_ge (margin.roots i)) (shallow (Or.inl h)).2

end GroupOptimization.GeneralDeltaIP.Terrace
