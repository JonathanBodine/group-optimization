import GeneralDeltaChallenges.ExteriorCommute
import GeneralDeltaIP.TransportMinor.Results

/-! # Observation commutes with specialization and preserves repair bounds -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Binary Relations Block PairRepair Transport Replication Interpolation
open scoped Classical

theorem commute : Commute := by
  intro E J M N T D q p
  let f := read (ZMod 2) p
  ext z
  change z ∈ observe (restrictTo p T) D q ↔ boundaryMap J f z ∈ observe T D q
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    refine ⟨boundaryMap E f x,mem_cut.mpr ⟨mem,?_⟩,?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact pin _ ⟨i,hi,rfl⟩
    funext i
    cases i <;> rfl
  rintro ⟨x,hx,eq⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hx
  let y := Sum.elim (phys E M x) (marks J N z)
  have lift : boundaryMap E f y = x := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (congrFun eq (.inr i)).symm
  refine ⟨y,mem_cut.mpr ⟨Submodule.mem_comap.mpr (lift.symm ▸ mem),?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact pin _ ⟨i,hi,rfl⟩
  funext i
  cases i with
  | inl i => exact congrFun eq (.inl i)
  | inr i => rfl

variable {E M : Type} [Fintype E] [Fintype M]

/-- Pinning coordinates of the primal frees the same coordinates of the dual,
so observations at those coordinates impose no further constraint. -/
private theorem attainable_dual_cut (T : Relations.Rel E M) (D S : Set E) :
    attainable (dual (center T (Sum.inl '' D))) S = attainable (dual T) (S \ D) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    obtain ⟨y,hy,eq⟩ := Mark.PanelDuality.dual_center.mp mem
    refine ⟨y,mem_cut.mpr ⟨hy,?_⟩,funext fun i ↦ eq (.inr i) (by simp)⟩
    rintro _ ⟨i,⟨hi,off⟩,rfl⟩
    exact (eq (.inl i) (by simpa using off)).trans (pin _ ⟨i,hi,rfl⟩)
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,pin⟩ := mem_cut.mp hy
  let x := (Sum.inl '' D : Set (E ⊕ M))ᶜ.indicator y
  have eq (i : E ⊕ M) (hi : i ∉ Sum.inl '' D) : y i = x i :=
    (Set.indicator_of_mem hi y).symm
  refine ⟨x,mem_cut.mpr ⟨Mark.PanelDuality.dual_center.mpr ⟨y,mem,eq⟩,?_⟩,
    funext fun i ↦ (eq (.inr i) (by simp)).symm⟩
  rintro _ ⟨i,hi,rfl⟩
  by_cases hit : i ∈ D
  · exact Set.indicator_of_notMem (by simpa using hit) _
  exact (eq (.inl i) (by simpa using hit)).symm.trans (pin _ ⟨i,⟨hi,hit⟩,rfl⟩)

private theorem repair_dual_cut (T : Relations.Rel E M) (D : Set E) (k : ℕ)
    (h : repair (dual T) k) : repair (dual (center T (Sum.inl '' D))) k := by
  obtain ⟨R,even,gen,cost⟩ := h
  refine ⟨dual (center (dual R) (Sum.inl '' D)),?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,eq⟩ := Mark.PanelDuality.dual_center.mp hx
    rw [dual_dual] at hy
    exact (Finset.sum_congr rfl (fun i _ ↦ (eq (.inr i) (by simp)).symm)).trans (even y hy)
  · intro S
    rw [attainable_dual_cut,dual_dual]
    exact gen _
  rw [distance_dual]
  apply (distance_inf_le T (dual R) _).trans
  rwa [← distance_dual T (dual R),dual_dual]

theorem observeVertex : ObserveVertex := by
  intro E M J _ _ _ T D q k inj h
  rw [observe,(minorDual q _ inj).1]
  exact (minorRepair q _ k (repair_dual_cut T Dᶜ k h)).2

theorem observeBoth : ObserveBoth := by
  intro E J _ _ n T D q k inj h
  rcases h with h | h
  · exact .inl (observeVertex _ _ _ _ inj h)
  right
  apply ((minorBounds q _ (cyclic n) k inj).2 _).1
  obtain ⟨R,even,gen,cost⟩ := h
  have pin : gaps (center T (Sum.inl '' Dᶜ)) (cyclic n) =
      center (gaps T (cyclic n)) (Sum.inl '' Dᶜ) := by
    ext z
    rw [mem_cut]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨mem,zero⟩ := mem_cut.mp hx
      refine ⟨⟨x,mem,rfl⟩,?_⟩
      rintro _ ⟨i,hi,rfl⟩
      exact zero _ ⟨i,hi,rfl⟩
    rintro ⟨⟨x,hx,rfl⟩,zero⟩
    refine ⟨x,mem_cut.mpr ⟨hx,?_⟩,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    exact zero _ ⟨i,hi,rfl⟩
  rw [pin]
  refine ⟨center R (Sum.inl '' Dᶜ),fun x hx ↦ even x (mem_cut.mp hx).1,?_,
    (distance_inf_le _ R _).trans cost⟩
  intro S
  have g := gen (Dᶜ ∪ S)
  rw [attainable,Set.image_union,cut_union] at g
  exact g

end GroupOptimization.GeneralDeltaIP.Exterior
