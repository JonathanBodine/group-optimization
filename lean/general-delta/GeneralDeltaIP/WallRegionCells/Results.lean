import GeneralDeltaChallenges.WallRegionCells
import GeneralDeltaIP.QuotientFrame.Results
import GeneralDeltaIP.QuotientDeviceGraph.Results
import GeneralDeltaIP.DeviceBack.Results
import GeneralDeltaIP.DeviceCut.Results

/-! # Live marks and indivisible cells in a panel -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Block QuotientDevice
open scoped Classical

theorem cells : Cells := by
  intro E M C _ _ _ U t s f clean shows
  have fr := frameOn U t s f clean shows
  have sub := le_product U t
  refine ⟨?_,fun i ↦ (fr.shape i).mono (Submodule.map_mono sub)⟩
  intro j
  obtain ⟨y,hy,nz⟩ := fr.live j
  have blocks := hy
  rw [product,Submodule.mem_iInf] at blocks
  obtain ⟨x,hx,eq⟩ := blocks (s j)
  have same : (t ⁻¹' {s j}).indicator x = (t ⁻¹' {s j}).indicator y := by
    funext i
    by_cases hit : i ∈ t ⁻¹' {s j}
    · rw [Set.indicator_of_mem hit,Set.indicator_of_mem hit]
      exact congrFun eq ⟨i,hit⟩
    rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem hit]
  have read := congrArg f same
  rw [fr.blockMap _ _ (sub hx),fr.blockMap _ _ hy] at read
  have value := congrFun read j
  have here : j ∈ s ⁻¹' {s j} := rfl
  rw [Set.indicator_of_mem here,Set.indicator_of_mem here] at value
  exact ⟨f x,⟨x,hx,rfl⟩,value ▸ nz⟩

variable {M : Type} {V : Space M} {D S : Set M} {e : Fin 3 → M}

private theorem complement_mask (mask : Mask V D S) : Mask V D Sᶜ := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := mask x hx
  refine ⟨x-y,V.sub_mem hx hy,?_⟩
  intro i hi
  rw [Pi.sub_apply,eq i hi]
  by_cases mem : i ∈ S <;> simp [mem]

private theorem vote_of_hit (live : Live V) (even : ∀ z ∈ V, Device.parity e z = 0)
    (sub : Set.range e ⊆ D) (mask : Mask V D S) (i : Fin 3) (hi : e i ∈ S) :
    Mark.votes e S := by
  obtain ⟨x,hx,nz⟩ := live (e i)
  obtain ⟨y,hy,eq⟩ := mask x hx
  have same (j : Fin 3) := eq (e j) (sub ⟨j,rfl⟩)
  have sum := even y hy
  rw [Device.parity,same,same,same] at sum
  refine Device.Cuts.vote (x := S.indicator x) (e := e) sum ?_ i ?_
  · intro k hk
    exact by_contra fun h ↦ hk (Set.indicator_of_notMem h _)
  rwa [Set.indicator_of_mem hi]

theorem triangle : Triangle := by
  intro M V D A live shape sub
  refine ⟨sub,?_⟩
  intro S mask
  rcases shape with small|⟨e,_,rfl,even⟩
  · by_cases hit : ∃ i ∈ A, i ∈ S
    · obtain ⟨i,hi,mem⟩ := hit
      exact .inl fun j hj ↦ (small hi hj) ▸ mem
    exact .inr fun i hi mem ↦ hit ⟨i,hi,mem⟩
  by_cases vote : Mark.votes e S
  · left
    rintro _ ⟨i,rfl⟩
    by_contra out
    exact (Mark.Thinning.votes_compl e S).mp
      (vote_of_hit live even sub (complement_mask mask) i out) vote
  right
  rintro _ ⟨i,rfl⟩ hit
  exact vote (vote_of_hit live even sub mask i hit)

theorem follows : Follows := by
  intro M C V s cells X S mask
  refine ⟨s '' S,?_⟩
  intro i hi
  refine ⟨fun h ↦ ⟨i,h,rfl⟩,?_⟩
  rintro ⟨j,hj,eq⟩
  have sub : fiber s (s i) ⊆ s ⁻¹' X := by
    intro k hk
    change s k ∈ X
    rw [show s k = s i from hk]
    exact hi
  rcases (triangle V _ _ cells.1 (cells.2 (s i)) sub).2 S mask with inside | outside
  · exact inside (show i ∈ fiber s (s i) from rfl)
  exact (outside (show j ∈ fiber s (s i) from eq) hj).elim

end GroupOptimization.GeneralDeltaIP.WallRegion
