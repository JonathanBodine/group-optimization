import GeneralDeltaIP.PairDetach.Crossing

/-! # Splitting off the coordinate region of the carrying words -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function

namespace Splitting

variable {I : Type} {U : Space I} {F H : Set I} {x : Bits I}

theorem inside (h : x ∈ carrying U F) : support x ⊆ region U F :=
  fun _ hi ↦ Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨h,hi⟩⟩

theorem keep (sub : support x ⊆ H) : H.indicator x = x := by
  funext i
  by_cases hi : i ∈ H
  · exact Set.indicator_of_mem hi _
  rw [Set.indicator_of_notMem hi]
  exact Eq.symm (by_contra fun ne ↦ hi (sub ne))

noncomputable def restrict (H : Set I) : Bits I →ₗ[ZMod 2] Bits I where
  toFun := H.indicator
  map_add' x y := by
    funext i
    by_cases hi : i ∈ H <;> simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i ∈ H <;> simp [hi]

theorem project [Fintype I] (U : Space I) (F : Set I) :
    U ≤ (Submodule.span (ZMod 2) (carrying U F)).comap (restrict (region U F)) := by
  let W := Submodule.span (ZMod 2) (carrying U F)
  have sub : W ≤ Pair.onSet U (region U F) := by
    exact Submodule.span_le.mpr fun _ h ↦ Pair.mem_onSet.mpr ⟨h.1.1,inside h⟩
  refine (span_elementary U).trans (Submodule.span_le.mpr ?_)
  intro y hy
  change (region U F).indicator y ∈ W
  by_cases hit : (region U F ∩ support y).Nonempty
  · obtain ⟨i,hi,hj⟩ := hit
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hi
    obtain ⟨h,hi⟩ := Set.mem_iUnion.mp hx
    have mem := crossing h hy ⟨i,hi,hj⟩
    rw [keep (Pair.mem_onSet.mp (sub mem)).2]
    exact mem
  have zero : (region U F).indicator y = 0 := by
    funext i
    by_cases hi : i ∈ region U F
    · rw [Set.indicator_of_mem hi]
      exact by_contra fun ne ↦ hit ⟨i,hi,ne⟩
    exact Set.indicator_of_notMem hi _
  rw [zero]
  exact W.zero_mem

theorem covered [Fintype I] (hx : x ∈ U) : support x ∩ F ⊆ region U F := by
  rintro i ⟨hi,hF⟩
  by_contra miss
  have sub : U ≤ LinearMap.ker (LinearMap.proj i : Bits I →ₗ[ZMod 2] ZMod 2) := by
    refine (span_elementary U).trans (Submodule.span_le.mpr ?_)
    intro y hy
    apply LinearMap.mem_ker.mpr
    change y i = 0
    exact by_contra fun ne ↦ miss (inside (x := y) ⟨hy,i,ne,hF⟩ ne)
  exact hi (LinearMap.mem_ker.mp (sub hx))

end Splitting

theorem carrierSplit : CarrierSplit := by
  intro I _ U F _ x hx
  exact ⟨Splitting.project U F hx,Splitting.covered hx⟩

theorem detach : Detach := by
  intro I _ T J F π U image pair
  let H := region U F
  have off : H ⊆ Jᶜ := by
    intro i hi hj
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hi
    obtain ⟨h,hit⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y,_,rfl⟩ := (image x).mp h.1.1
    exact hit (Set.indicator_of_notMem (show i ∉ Jᶜ from fun h ↦ h hj) y)
  have lift : Submodule.span (ZMod 2) (carrying U F) ≤ T :=
    Submodule.span_le.mpr fun x hx ↦ (pair x hx).2
  have split := carrierSplit U F (fun x hx ↦ (pair x hx).1)
  refine ⟨H,Set.disjoint_left.mpr (fun _ hi ↦ off hi),?_,?_⟩
  · intro y hy
    obtain ⟨mem,cover⟩ := split (π y) ((image _).mpr ⟨y,hy,rfl⟩)
    have eq : H.indicator (π y) = H.indicator y := by
      funext i
      by_cases hi : i ∈ H
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
        exact Set.indicator_of_mem (off hi) _
      rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi]
    exact ⟨eq ▸ lift mem,cover⟩
  intro x hx sub
  have elem : Pair.Elementary U x := by
    refine ⟨(image _).mpr ⟨x,hx.1,Splitting.keep (sub.trans off)⟩,hx.2.1,?_⟩
    intro y hy nz le
    have mem : H.indicator y ∈ T := lift (split y hy).1
    rw [Splitting.keep (le.trans sub)] at mem
    exact hx.2.2 y mem nz le
  rcases (support x ∩ F).eq_empty_or_nonempty with empty|hit
  · simp [empty]
  exact (pair x ⟨elem,hit⟩).1.le

end GroupOptimization.GeneralDeltaIP.Relations
