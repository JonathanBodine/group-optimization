import GeneralDeltaChallenges.RingsApproach
import GeneralDeltaIP.LinkageHalves.Results
import GeneralDeltaIP.TerraceInduced.Results

/-! # Truncating a barrier at a ring crossed by every path -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open Linkage
open Terrace (sub)

theorem lower : Lower := by
  intro E V a b H f X D K i grade low cut A B j le
  constructor
  · intro x hx
    rcases cut.side hx with h | h
    · exact Or.inl ⟨h,low x hx⟩
    exact Or.inr ⟨h,(low x hx).le⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨_,h⟩ eq
    change f x < 2*i at h
    change f x = 2*j at eq
    omega
  · exact cut.apart.mono Set.inter_subset_left Set.inter_subset_left
  intro x hx y adj
  have bound : f y ≤ 2*i := by
    obtain ⟨e,he,ends⟩ := (Terrace.adjacent a b H x y).mp adj
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (grade e he i).1 hx.2
    exact (grade e he i).2 hx.2
  rcases cut.stop x hx.1 y adj with h | h
  · exact Or.inl ⟨h,lt_of_le_of_ne bound (Set.disjoint_left.mp cut.far h)⟩
  exact Or.inr ⟨h,bound⟩

theorem approach : Approach := by
  intro E V _ a b H f X D K P i j grade low lt cut pack size
  let A := D ∩ {x | f x < 2*i}
  let B := K ∩ {x | f x ≤ 2*i}
  have barrier : Barrier (sub a H) (sub b H) X (ring f j) A B :=
    lower a b H f X D K i grade low cut j lt.le
  have count : P.ncard ≤ B.ncard := capacity B P pack.1 fun S hs ↦
    hit _ _ _ _ _ _ barrier S (pack.2 S hs)
  have eq : B = K := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (size.le.trans count)
  rw [eq] at barrier
  obtain ⟨g,h,left,right,_⟩ := halves _ _ _ _ _ _ P barrier pack size
  refine ⟨A,barrier,fun _ hx ↦ hx.2,?_,⟨g,left⟩,⟨h,right⟩⟩
  intro x hx
  exact (show x ∈ B by rwa [eq]).2

end GroupOptimization.GeneralDeltaIP.Rings
