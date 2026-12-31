import GeneralDeltaChallenges.WallRegionWords
import GeneralDeltaIP.WallRegionRestrict.Results
import GeneralDeltaIP.PatchworkTable.Results

/-! # Recovering the potentials and physical coordinates of panel words -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Subdivision Tracks Wall PotentialTable Patchwork
open scoped Classical

theorem grounded : Grounded := by
  intro a m t P
  have full : (dual P.T).map P.output = P.R := by
    rw [Panel.output,Submodule.map_comp]
    rfl
  refine ⟨le_antisymm ((Submodule.map_mono (show P.solutions ≤ dual P.T from inf_le_left)).trans
    full.le) ?_,full⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,zero,sol,eq⟩ := ground P.T (source (lo P.r) P.D) (target (hi P.r) P.D)
    (.inl P.o) P.even x hx
  let y := Sum.elim (phys P.F (Steps P.D) x) u
  have emit_eq : emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D) y = x := by
    funext i
    cases i with
    | inl => rfl
    | inr e => exact congrFun eq e
  refine ⟨y,⟨sol,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext i
    obtain ⟨i,hi⟩ := i
    obtain rfl := Set.mem_singleton_iff.mp hi
    exact zero
  exact congrArg (restrictCoords (ZMod 2) P.labels) emit_eq

theorem stepValues : StepValues := by
  intro a m t P x
  obtain ⟨_,_,left,right,_⟩ := restrict P.r (12*t) P.x P.y P.D P.p P.l P.shift
  funext e
  change x (.inr (target (hi P.r) P.D (step P.D P.l e))) -
    x (.inr (source (lo P.r) P.D (step P.D P.l e))) = _
  exact congrArg₂ (fun i j ↦ x (.inr i) - x (.inr j)) (right e) (left e)

private theorem embed_mask {E : Type} (D : Set E) (S : Set D) (x : Bits E) :
    PartialDevice.embed D (S.indicator (restrictCoords (ZMod 2) D x)) =
      (Subtype.val '' S).indicator x := by
  funext i
  by_cases hi : i ∈ D
  · have mem : i ∈ Subtype.val '' S ↔ (⟨i,hi⟩ : D) ∈ S := by
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact hj
      exact fun h ↦ ⟨_,h,rfl⟩
    simp [PartialDevice.embed,Set.indicator,restrictCoords,hi,mem]
  have out : i ∉ Subtype.val '' S := by
    rintro ⟨j,_,rfl⟩
    exact hi j.property
  simp [PartialDevice.embed,Set.indicator,hi,out]

theorem physicalValues : PhysicalValues := by
  intro a m t P S x
  funext i
  exact congrFun (embed_mask P.labels S
    (emit P.F (source (lo P.r) P.D) (target (hi P.r) P.D) x)) (.inl i)

end GroupOptimization.GeneralDeltaIP.WallRegion
