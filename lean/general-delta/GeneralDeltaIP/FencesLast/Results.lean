import GeneralDeltaChallenges.FencesApproach
import GeneralDeltaIP.TerraceInduced.Results

/-! # Taking the high terminal components of disjoint approaches -/

namespace GroupOptimization.GeneralDeltaIP.Fences

open WallGraph Terrace

theorem last : Last := by
  intro E V _ a b H U X Y f n t P levels _ arr
  let D := {w | 2*(n+1) ≤ f w}
  let Q := fun i ↦ sector a b H (P i ∩ D) {t i}
  have comp (i) : Component a b H (P i ∩ D) {t i} (Q i) := by
    apply makeComponent
    · apply Set.singleton_subset_iff.mpr
      refine ⟨(arr.endAt i).1,?_⟩
      change 2*(n+1) ≤ f (t i)
      rw [levels.endAt _ (arr.endAt i).2]
      omega
    rintro w _ x (rfl : x = t i) y (rfl : y = t i)
    rfl
  have tip (i) : t i ∈ Q i := (comp i).contains (Set.mem_singleton _)
  have sub (i) : Q i ⊆ P i := fun _ h ↦ ((comp i).within h).1
  have dis : Pairwise fun i j ↦ Disjoint (Q i) (Q j) :=
    fun i j h ↦ (arr.dis h).mono (sub i) (sub j)
  have inj : Function.Injective Q := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (tip i) (eq ▸ tip i)
  refine ⟨Set.range Q,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact dis (fun eq ↦ ne (congrArg Q eq))
  · rintro _ ⟨i,rfl⟩
    refine ⟨?_,?_,t i,Set.mem_range_self _,tip i⟩
    · apply (restricted a b _ _).mpr
      apply lift a b _ D _ (fun _ h ↦ ((comp i).within h).2)
      apply lift a b H (Y \ Set.range t)ᶜ _ _ (comp i).tied
      intro x hx miss
      have eq : x = t i := arr.last i ⟨sub i hx,miss.1⟩
      exact miss.2 ⟨i,eq.symm⟩
    by_contra miss
    have all : P i ⊆ Q i := by
      apply (arr.tied i).closed _ (arr.endAt i).1 (tip i)
      intro x _ hx y hy edge
      have bound : 2*(n+1) ≤ f x := ((comp i).within hx).2
      have neq : f x ≠ 2*(n+1) := by
        intro eq
        have mem : x ∈ U := by
          by_contra off
          have := levels.off x off
          omega
        exact miss ⟨x,⟨mem,eq⟩,hx⟩
      have step : f x ≤ f y + 1 := by
        obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
        · exact (levels.route.step e he).1
        exact (levels.route.step e he).2
      exact (comp i).extend x hx y ⟨hy,show 2*(n+1) ≤ f y by omega⟩ edge
    obtain ⟨x,hx,low⟩ := arr.low i
    have bound : 2*(n+1) ≤ f x := ((comp i).within (all hx)).2
    rw [levels.start x low] at bound
    omega
  rw [Set.ncard_range_of_injective inj,Nat.card_fin]

end GroupOptimization.GeneralDeltaIP.Fences
