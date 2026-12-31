import GeneralDeltaChallenges.WallRegionDisk
import GeneralDeltaIP.WallRegionStable.Results
import GeneralDeltaIP.WallRegionPrimal.Results
import GeneralDeltaIP.WallRegionMonochrome.Results
import GeneralDeltaIP.WallRegionDrawn.Results
import GeneralDeltaIP.WallRegionAttach.Results

/-! # Passing a direct split in either polarity to a protected wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem shielded : Shielded := by
  intro a m t P L D A pol safe
  exact stable P.R L D A pol safe.1 (primal a m t P A _ safe.2)

theorem shield {D : Set P.Labels} {X : Set (Site P.r)} (incl : P.touches X ⊆ D) :
    P.shields D (P.withinSet X) := by
  constructor
  · intro e he
    obtain ⟨v,hv⟩ := (located a m t P e).1
    exact incl ⟨v,hv,he hv⟩
  rw [sites,sites]
  apply Set.disjoint_left.mpr
  intro u hu hv
  obtain ⟨e,he,mem⟩ := Set.mem_iUnion₂.mp hu
  obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp hv
  exact hj (incl ⟨u,h,he mem⟩)

theorem Mask.mono {U : Space E} {D B S : Set E} (mask : Mask U D S)
    (sub : B ⊆ D) : Mask U B S := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mask x hx
  exact ⟨y,hy,fun i hi ↦ h i (sub hi)⟩

theorem Mask.compl {U : Space E} {D S : Set E} (mask : Mask U D S) :
    Mask U D Sᶜ := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mask x hx
  refine ⟨x-y,U.sub_mem hx hy,fun i hi ↦ ?_⟩
  rw [Pi.sub_apply,h i hi]
  by_cases mem : i ∈ S <;> simp [mem]

theorem attach : Attach := attach_of_equalized equalized

private theorem align_out {W : Window P} {S : Set P.Labels}
    (mask : Mask P.R (P.withinSet W.tiles) S) (out : W.streets ⊆ Sᶜ)
    {e : P.Labels} (rel : W.related e) : e ∈ Sᶜ := by
  rcases rel with he | ⟨i,eq,links⟩
  · exact out he
  exact fun he ↦ attach a m t P W S mask out i ⟨e,he,eq⟩ links

theorem alignment : Alignment := by
  intro a m t P W L D A pol broad sub rel
  obtain ⟨inj,eq,_,inc,_⟩ := drawn a m t P W
  obtain ⟨transfer,le⟩ := shielded a m t P L D _ pol (shield broad)
  refine ⟨⟨sub,?_⟩,?_⟩
  · intro S split
    have mask := transfer S split
    rcases monochrome P.R W.h _ W.edges S W.high inj eq (mask.mono inc) with h|h
    · left
      intro e he
      have off := align_out (W := W) mask.compl (by rwa [compl_compl]) (rel _ he)
      simpa using off
    exact .inr fun e he ↦ align_out (W := W) mask h (rel _ he)
  intro w pos high
  apply lt_of_lt_of_le _ le
  apply Brick.interiorWidth _ W.h w pos high
  let f : Steps (P.D ∘ W.l) → ↥(P.withinSet W.tiles) :=
    fun i ↦ ⟨W.edges i,inc (Set.mem_range_self _)⟩
  refine .inl ⟨P.D ∘ W.l,f,fun i j h ↦ inj (congrArg Subtype.val h),?_⟩
  exact (copies_comp P.R Subtype.val f).trans eq

end GroupOptimization.GeneralDeltaIP.WallRegion
