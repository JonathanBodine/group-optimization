import GeneralDeltaChallenges.TerraceBands
import GeneralDeltaIP.TerraceInduced.Results

/-! # Extending a separator of the middle band to the entire graph -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph

theorem liftCut : LiftCut := by
  intro E V a b H U f Y i j w route pos ij high B
  rintro ⟨D,K,cut,size,_⟩
  -- Keep the separator unchanged, even if the ambient vertex set is infinite.
  let L := {x ∈ U | f x < i} \ K
  let R := D ∩ band U f i j
  have low {x} (hx : x ∈ U) (lt : f x < i) : x ∈ (L ∪ R) ∪ K := by
    by_cases h : x ∈ K
    · exact .inr h
    exact .inl (.inl ⟨⟨hx,lt⟩,h⟩)
  have middle {x} (hx : x ∈ band U f i j) (h : x ∈ D ∪ K) : x ∈ (L ∪ R) ∪ K := by
    rcases h with h | h
    · exact .inl (.inr ⟨h,hx⟩)
    exact .inr h
  refine ⟨L ∪ R,K,⟨?_,?_,?_,?_⟩,size⟩
  · exact fun x hx ↦ low hx.1 (hx.2.trans_lt pos)
  · apply Set.disjoint_left.mpr
    rintro x (hl | hr) y
    · exact (high x y).not_ge (hl.1.2.le.trans ij)
    exact (high x y).not_ge hr.2.2.2
  · apply Set.disjoint_left.mpr
    rintro x (hl | hr) hk
    · exact hl.2 hk
    exact Set.disjoint_left.mp cut.apart hr.1 hk
  intro x hx y adj
  obtain ⟨e,he,edge⟩ := (adjacent a b H x y).mp adj
  have info : y ∈ U ∧ f y ≤ f x + 1 := by
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(route.live e he).2,(route.step e he).2⟩
    exact ⟨(route.live e he).1,(route.step e he).1⟩
  by_cases lt : f y < i
  · exact low info.1 lt
  rcases hx with hl | ⟨hd,hx⟩
  · have eq : f y = i := by have := hl.1.2; omega
    exact middle ⟨info.1,eq.ge,eq.le.trans ij⟩ (cut.side ⟨info.1,eq⟩)
  have ne : f x ≠ j := fun eq ↦ Set.disjoint_left.mp cut.far hd ⟨hx.1,eq⟩
  have hy : y ∈ band U f i j := ⟨info.1,le_of_not_gt lt,by have := hx.2.2; omega⟩
  refine middle hy (cut.stop x hd y ((adjacent a b B x y).mpr ⟨e,⟨he,?_⟩,edge⟩))
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  exact ⟨hy,hx⟩

end GroupOptimization.GeneralDeltaIP.Terrace
