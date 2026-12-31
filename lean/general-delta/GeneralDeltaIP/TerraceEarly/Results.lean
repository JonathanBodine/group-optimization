import GeneralDeltaChallenges.TerraceEarly
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.LinkageHalves.Results

/-! # Localizing an optimal barrier before an untouched level -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Linkage

theorem early : Early := by
  intro E V a b H U f Y D K l route cut pos free Z
  have keep {x} (hx : x ∈ D ∪ K) (hz : x ∈ Z) : x ∈ (D ∩ Z) ∪ (K ∩ Z) := by
    rcases hx with h | h
    · exact .inl ⟨h,hz⟩
    exact .inr ⟨h,hz⟩
  refine ⟨?_,cut.far.mono_left Set.inter_subset_left,
    cut.apart.mono Set.inter_subset_left Set.inter_subset_left,?_⟩
  · exact fun x hx ↦ keep (cut.side hx) ⟨hx.1,hx.2.trans_lt pos⟩
  intro x hx y edge
  have hy := cut.stop x hx.1 y edge
  obtain ⟨e,he,h⟩ := (adjacent a b H x y).mp edge
  have info : y ∈ U ∧ f y ≤ f x + 1 := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(route.live e he).2,(route.step e he).2⟩
    exact ⟨(route.live e he).1,(route.step e he).1⟩
  have ne : f y ≠ l := fun eq ↦ Set.disjoint_left.mp free ⟨info.1,eq⟩ hy
  exact keep hy ⟨info.1,lt_of_le_of_ne (info.2.trans hx.2.2) ne⟩

theorem exactOf (wallOff : WallOff) : Terrace.Exact := by
  rintro E V _ a b H U f Y n w route rows high traffic small ⟨D₀,K₀,cut₀,size⟩
  obtain ⟨D,K,P,cut,paths,eq⟩ := exactBarrier (sub a H) (sub b H) (slice U f 0) Y
  have bound {C R} (h : Barrier (sub a H) (sub b H) (slice U f 0) Y C R) :
      P.ncard ≤ R.ncard :=
    capacity R P paths.1 (fun S hs ↦ hit _ _ _ _ _ _ h S (paths.2 S hs))
  have few := (bound cut₀).trans size
  obtain ⟨l,lo,hi,free⟩ := wallOff a b H U f Y D K n route rows high traffic cut (by omega)
  let Z := {x | x ∈ U ∧ f x < l}
  have trim := early a b H U f Y D K l route cut (by omega) free
  have same : (K ∩ Z).ncard = P.ncard :=
    le_antisymm ((Set.ncard_le_ncard Set.inter_subset_left).trans eq.le) (bound trim)
  obtain ⟨_,g,_,right,_⟩ := halves _ _ _ _ _ _ P trim paths same
  refine ⟨D ∩ Z,K ∩ Z,trim,?_,same.le.trans few,g,right⟩
  intro x hx
  have hz : x ∈ Z := hx.elim And.right And.right
  exact ⟨hz.1,hz.2.trans hi⟩

end GroupOptimization.GeneralDeltaIP.Terrace
