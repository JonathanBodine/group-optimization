import GeneralDeltaChallenges.TableCommon
import GeneralDeltaIP.TableChart.Results
import GeneralDeltaIP.TableEnlarge.Results
import GeneralDeltaIP.TableSelect.Results

/-! # One cluster test with a bounded set of exceptions -/

namespace GroupOptimization.GeneralDeltaIP.TableCluster

open Binary TableEdit TableCut
open scoped Classical

theorem pivotSpan : PivotSpan := by
  intro E I _ _ p f P identity inside
  have zero : LinearMap.range f ⊓ LinearMap.ker (restrictCoords (ZMod 2) P) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,off⟩
    have eq : x = 0 := by
      funext i
      rw [← identity x i]
      exact congrFun (LinearMap.mem_ker.mp off) ⟨p i,inside (Set.mem_range_self i)⟩
    rw [Submodule.mem_bot,eq,map_zero]
  have rank := finrank_map_add_finrank_inf_ker (LinearMap.range f) (restrictCoords (ZMod 2) P)
  rw [zero,finrank_bot,add_zero] at rank
  exact rank

/-- The two alternatives for an untouched cluster are exactly the
individual groups and the common right side of the chart construction. -/
private theorem split_group {E W : Type} {s : W → Set E} {L D : Set W} {i : W} {e : E}
    (fresh : i ∉ D) (hit : e ∈ s i) :
    (i ∈ L ∧ e ∈ group s L D i) ∨ (i ∉ L ∧ e ∈ right s L D) := by
  by_cases h : i ∈ L
  · exact .inl ⟨h,by simpa [group,h,fresh] using hit⟩
  exact .inr ⟨h,Set.mem_iUnion₂.mpr ⟨i,fun bad ↦ bad.elim h fresh,hit⟩⟩

theorem oneTest : OneTest := by
  intro E I W _ _ _ p f P s L k identity inside layout bounded
  have full := pivotSpan p f P identity inside
  obtain ⟨S,T,m,record,le⟩ := select _ P s L k full bounded
  let D := touched s S T
  have family := enlarge _ P S T s L m full layout record
  obtain ⟨t,g,groups,rest,keep,cost,obey⟩ :=
    chartCost f p P S T (right s L D) m (group s L D) identity inside family
  refine ⟨D,t,g,?_,?_,keep,cost.trans (Nat.mul_le_mul_left _ le),?_⟩
  · have bound := count P S T s layout
    rw [record.2.1,record.2.2.1] at bound
    exact bound.trans (by omega)
  · intro i fresh e hit
    rcases split_group (L := L) fresh hit with ⟨h,mem⟩|⟨h,mem⟩
    · simpa [desired,h] using groups i e mem
    simpa [desired,h] using rest e mem
  intro i e checked
  apply obey i e
  rcases checked with physical|mark
  · exact .inl physical
  obtain ⟨j,fresh,hit⟩ := Set.mem_iUnion₂.mp mark
  rcases split_group (L := L) (D := D) fresh hit with ⟨_,mem⟩|⟨_,mem⟩
  · exact .inr (.inr (Set.mem_iUnion.mpr ⟨j,mem⟩))
  exact .inr (.inl (.inr mem))

end GroupOptimization.GeneralDeltaIP.TableCluster
