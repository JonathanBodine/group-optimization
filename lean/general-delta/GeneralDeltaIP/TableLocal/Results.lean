import GeneralDeltaChallenges.TableTest
import GeneralDeltaIP.TableTest.Results
import GeneralDeltaIP.TableSkipped.Results
import GeneralDeltaIP.TableCommon.Results
import GeneralDeltaIP.TablePivots.Results
import GeneralDeltaIP.TableParity.Results

/-! # A single local chart for every pair of colors -/

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open TableCluster TableEdit PotentialTable
open scoped Classical

/-- A surviving deep site receives a named tag. Any site with the same
tag in the test for their two colors must have the same representative. -/
private theorem close_of_tags {W C : Type} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} (color : Coloring near col) (j : C × C) (u v : W)
    (hu : u ∈ used ok col j) (hv : v ∈ used ok col j) (hd : u ∈ deep)
    (same : desired (flexible ok deep near col j) (rep ok near col j u) =
      desired (flexible ok deep near col j) (rep ok near col j v)) : near u v := by
  have name : rep ok near col j u ∈ flexible ok deep near col j := ⟨u,⟨hu,hd⟩,rfl⟩
  apply (sameCluster ok near col color j u v hu hv).mp
  unfold desired at same
  rw [ite_eq_left name] at same
  split at same
  · exact Option.some.inj same
  contradiction

theorem localEdit : LocalEdit := by
  intro F V W C _ _ _ _ T own ok deep near col k o faithful color outside test
  obtain ⟨I,inst,p,f,_,id,eq⟩ := pivots T faithful
  have sub : Set.range (Sum.inl ∘ p) ⊆ physical F V := by
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,rfl⟩
  obtain ⟨D,t,g,fixed,cost,physicalTag,few,markTag⟩ :=
    allTests (Sum.inl ∘ p) f (physical F V) (cluster F own ok near col)
      (flexible ok deep near col) k id sub (clusterLayout own ok near col)
      (by rw [eq]; exact testBound T own ok deep near col k color test)
  obtain ⟨h,pivot,even,one,agree⟩ := parityFix o p g fixed
  refine ⟨I,C × C → Option W,inst,inferInstance,p,h,t ∘ Sum.inl,skipped ok near col D,
    pivot,even,fewSkipped ok near col D k color few,?_,?_,?_⟩
  · rw [← eq]
    exact (spaceCost f h).trans ((loss_triangle f g h).trans (Nat.add_le_add cost one))
  · intro i e hit
    apply physicalTag i (.inl e) ⟨e,rfl⟩
    exact (agree _ _ Sum.inl_ne_inr).symm.trans_ne hit
  intro i l u v same hu su hv sv readU readV
  let j := (col (own u),col (own v))
  have activeU : own u ∈ used ok col j := ⟨hu.1,.inl rfl⟩
  have activeV : own v ∈ used ok col j := ⟨hv,.inr rfl⟩
  have named (w : V) (r : I) (active : own w ∈ used ok col j)
      (live : own w ∉ skipped ok near col D) (hit : entry h r (.inr w) ≠ 0) :
      t (.inl (p r)) j = desired (flexible ok deep near col j) (rep ok near col j (own w)) := by
    have fresh : rep ok near col j (own w) ∉ D j :=
      fun bad ↦ live (Set.mem_iUnion.mpr ⟨j,active,bad⟩)
    have ne : (Sum.inr w : F ⊕ V) ≠ .inr o :=
      fun e ↦ outside (Sum.inr.inj e ▸ active.1)
    apply markTag j _ fresh (.inr w) ⟨w,⟨active,rfl⟩,rfl⟩ r
    exact (agree _ _ ne).symm.trans_ne hit
  exact close_of_tags color j _ _ activeU activeV hu.2
    ((named u i activeU su readU).symm.trans
      ((congrFun same j).trans (named v l activeV sv readV)))

end GroupOptimization.GeneralDeltaIP.TableRegion
