import GeneralDeltaIP.GridReserved.Step
import GeneralDeltaIP.GridReservedCount.Results
import GeneralDeltaIP.GridSeries.Results

/-! # Reserving many long circuits forces a bundle in one polarity -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

theorem reserveMany : ReserveMany := by
  intro d h m l
  induction l with
  | zero =>
    refine ⟨0,?_⟩
    intro E _ U T _ _ _ _
    exact ⟨∅,∅,Set.ncard_empty _,Reserved.empty U m d,by simp⟩
  | succ l ih =>
    obtain ⟨a,reserve⟩ := ih
    obtain ⟨b,fresh⟩ := freshCircuit d h a m
    refine ⟨a + b + h * 2^(a+b),?_⟩
    intro E _ U T trim opposite linked many
    obtain ⟨P,D,size,res,cost⟩ := reserve U T trim opposite linked (by omega)
    obtain ⟨C,c,away,long,small⟩ := fresh U T (D ∪ ⋃₀ P) trim linked (by omega) cost
    have new : C ∉ P := by
      intro mem
      obtain ⟨i,hi⟩ := c.nonempty
      exact Set.disjoint_left.mp away (.inr ⟨C,mem,hi⟩) hi
    have sep : Disjoint D (C ∪ ⋃₀ P) := Set.disjoint_union_right.mpr
      ⟨away.mono_left Set.subset_union_left,res.off⟩
    obtain ⟨B,off,price,joint⟩ := sealCut U D (C ∪ ⋃₀ P) d h opposite sep
    refine ⟨insert C P,D ∪ B,by rw [Set.ncard_insert_of_notMem new,size],
      res.extend c away long off joint,?_⟩
    have initial : (D ∪ (C ∪ ⋃₀ P)).ncard ≤ a + b := by
      rw [Set.union_comm C,← Set.union_assoc]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add cost small)
    have used := (Set.ncard_le_ncard
      (show C ∪ ⋃₀ P ⊆ D ∪ (C ∪ ⋃₀ P) from Set.subset_union_right)).trans initial
    have limit := price.trans (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide) used))
    rw [Set.sUnion_insert,Set.union_right_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add initial limit)

theorem forceBundle : ForceBundle := by
  intro n l h hn hl hh
  obtain ⟨d,_,extract⟩ := longBundle n l hn hl
  obtain ⟨b,reserve⟩ := reserveMany d h (h * 2^(2*d+1)) (d+1)
  refine ⟨b,?_⟩
  intro E _ U T excluded linked many
  by_cases thin : Thin U d h
  · by_cases other : Thin (dual U) d h
    · obtain ⟨P,D,num,r,_⟩ := reserve U T (trimming U d h thin)
        (trimming (dual U) d h other) linked many
      have := countReserved U P D d h thin r
      omega
    exact ⟨dual U,Or.inr rfl,extract _ h hh excluded.dual other⟩
  exact ⟨U,Or.inl rfl,extract _ h hh excluded thin⟩

end GroupOptimization.GeneralDeltaIP.Grid
