import GeneralDeltaChallenges.AstraRegularBlocks
import GeneralDeltaIP.BlockDetach.Results
import GeneralDeltaIP.BlockOne.Results
import GeneralDeltaIP.WingTwo.Results
import GeneralDeltaIP.WingBoundary.Results
import GeneralDeltaIP.MarkNetwork.Results
import GeneralDeltaIP.MarkGraphStep.Results
import GeneralDeltaIP.PairRefine.Results
import GeneralDeltaIP.CellOrder.Results

/-! # Simultaneous bad-block detachment and retained triangles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks

open Binary Block Wing Finset Function
open scoped Classical

theorem partitionLaws : PartitionLaws := ⟨orderOne,orderTwo,suppliers⟩

open Replacement

theorem freeDetach : FreeDetach := by
  intro ι C _ _ B p T bad
  obtain ⟨Y,H,L,sub,free,dis,rfl,sides⟩ := select B p T (fun c hc ↦ (bad c hc).1)
  have bound := freeBound B p Y free (fun c hc ↦ bad c (sub hc))
  let M := fun c ↦ sectionSpace B (fiber p c)
  let N := fun c ↦ project B (fiber p c)
  have h := pack_on p H M
  have g := pack_on p L N
  have d : Disjoint (region p H) (region p L) :=
    Set.disjoint_left.mpr fun _ hi hj ↦ Finset.disjoint_left.mp dis hi hj
  have union : region p (H ∪ L) = region p H ∪ region p L := by
    ext i
    simp [region]
  refine ⟨H,L,assemble B (region p H) (region p L) (pack p H M) (pack p L N),dis,rfl,?_,?_⟩
  · intro x
    rw [union,mem_assemble B h g d,pack_iff,pack_iff]
  · refine le_trans ?_ (Nat.mul_le_mul_left _ bound)
    refine distance_assemble B h g d (pack_sections_le p H B) ?_ ?_ ?_
    · exact fun x hx ↦ pack_indicator p L N (fun _ _ ↦ mem_project.mpr ⟨x,hx,rfl⟩)
    · rw [pack_rank]
      exact sides.1
    rw [pack_rank]
    exact sides.2

open Mark

theorem linked {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {e : C → Fin 3 → ι}
    (sep : Separated e univ) (sums : ∀ c, SumLaw B (e c)) (h : linkedWhole B e) :
    Links B e univ 0 := by
  intro S
  obtain ⟨T,clean,same,le⟩ := Mark.round B e univ S sep (fun c _ ↦ sums c)
  have bound := h T clean
  have opp : (side e univ Tᶜ).card = (side e univ Sᶜ).card := by
    have l := Thinning.partition e univ T
    have r := Thinning.partition e univ S
    rw [same] at l
    omega
  rw [same,opp] at bound
  exact bound.trans le

theorem six : Six := by
  intro n hn
  obtain ⟨l,run⟩ := graphStep n hn
  refine ⟨max 6 l,?_⟩
  intro ι C V _ _ _ G cog e many sep tri stars cuts
  have sums : ∀ c, SumLaw (model G cog) (e c) :=
    fun c x hx ↦ ((tri c).2 _ _ _).mp ⟨x,hx,rfl,rfl,rfl⟩
  have frame : Frame (model G cog) e :=
    ⟨by omega,sep,fun c ↦ (tri c).1,sums,linked sep sums cuts⟩
  have exists_form (c) : ∃ a, Form G cog (e c) a := by
    cases cog
    · exact cycle G (e c) (tri c)
    obtain ⟨u,a,star⟩ := stars rfl c
    exact ⟨a,u,star⟩
  choose a ha using exists_form
  exact run G cog e a (by omega) ⟨frame,ha,GraphReduction.lower boundaryRank G cog frame⟩

theorem smallestLaws : SmallestLaws := by
  intro ι C _ _ B e h
  have fr := h.toFrame
  refine ⟨rigid B e h,simpleFrame B e h,(tripleTest B e fr).1,?_⟩
  intro c d ne a b u v
  obtain ⟨x,hx,x0,x1,xd⟩ := Distinct.assignments fr ne a b
  obtain ⟨y,hy,y0,y1,yc⟩ := Distinct.assignments fr ne.symm u v
  exact ⟨x+y,B.add_mem hx hy,by simp [x0,yc],by simp [x1,yc],
    by simp [xd,y0],by simp [xd,y1]⟩

theorem amalgam : Amalgam := by
  intro E _ J S join
  obtain ⟨C,V,i,j,t,A,f,refineT,eq,cells⟩ := Pair.refineJoin J S join
  refine ⟨C,V,i,j,t,A,f,refineT,eq,cells,?_⟩
  rw [eq]
  exact Pair.cellOrder.1 A t f cells

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks
