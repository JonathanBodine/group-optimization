import GeneralDeltaChallenges.WingPartition
import GeneralDeltaIP.BlockLift.Results

/-! # Lifting a violating cut of a simplified center

A gain in private rank on each side forces both sides to be larger
than their order. Three-connectivity forces order two. Equality of the
two cut orders then forces equality in both projection rank bounds.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Module Block
open scoped Classical

theorem violating {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : ¬ InternalFour B) (h4 : 4 ≤ Nat.card ι) :
    ∃ A : Set ι, cutOrder B A ≤ 2 ∧ 2 ^ cutOrder B A ≤ Nat.card A ∧
      2 ^ cutOrder B A ≤ Nat.card ↥(Aᶜ : Set ι) := by
  rw [Nat.card_eq_fintype_card] at h4
  by_contra bad
  apply h
  refine ⟨h4,fun A ↦ ⟨?_,?_⟩⟩
  · by_contra! low
    rw [lt_min_iff,lt_min_iff] at low
    have small := low.1
    refine bad ⟨A,small.le,?_,?_⟩ <;>
      interval_cases t : cutOrder B A <;> simp only [pow_zero,pow_one] <;> omega
  intro large large'
  by_contra! low
  have exp := Nat.pow_le_pow_right (n := 2) (by decide)
    (show cutOrder B A ≤ 2 by omega)
  exact bad ⟨A,by omega,exp.trans large,exp.trans large'⟩

namespace Cut

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {R X : Set ι} {A : Set R}

theorem bigger (pos : 0 < finrank (ZMod 2) (sectionSpace U X)) :
    cutOrder U X < Nat.card X := by
  have rank := (project U X).finrank_le
  rw [finrank_pi] at rank
  rw [Nat.card_eq_fintype_card]
  have := cutOrder_add_finrank_sectionSpace U X
  omega

/-- When the ranks are equal, zero on the lifted shore also forces zero
on each label of the original simplified shore. -/
theorem reverse (hd : Determines U A X)
    (eq : finrank (ZMod 2) (project U X) =
      finrank (ZMod 2) (project (project U R) A)) :
    ∀ j ∈ A, Reads U X (LinearMap.proj j.val) := by
  let f := (restrictCoords (ZMod 2) A).comp (restrictCoords (ZMod 2) R)
  let g := restrictCoords (ZMod 2) X
  have sub : U ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker g := by
    rintro x ⟨hx,zero⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ hd x hx ?_ i i.property)⟩
    exact fun j hj ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨j,hj⟩
  have same : U ⊓ LinearMap.ker f = U ⊓ LinearMap.ker g := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    have := finrank_map_add_finrank_inf_ker U f
    have := finrank_map_add_finrank_inf_ker U g
    rw [project,project,project,← Submodule.map_comp] at eq
    change finrank (ZMod 2) (U.map g) = finrank (ZMod 2) (U.map f) at eq
    omega
  intro j hj x hx zero
  have mem : x ∈ U ⊓ LinearMap.ker f := by
    rw [same]
    exact ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ zero _ i.property)⟩
  exact congrFun (LinearMap.mem_ker.mp mem.2) ⟨j,hj⟩

end Cut

theorem strict_lift {ι C : Type} [Fintype ι] [Fintype C]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {I R : Set ι} {A : Set R} {X : Set ι}
    (h3 : ThreeConnected U) (hp : Pivots U p I) (hr : Simplifies (center U I) R)
    (hs : Whole p X) (hX : PrivateGain U I X) (hY : PrivateGain U I Xᶜ)
    (hd : Determines (center U I) A X) (he : Determines (center U I) Aᶜ Xᶜ)
    (ht : cutOrder (project (center U I) R) A ≤ 2) :
    Active U X ∧ Active U Xᶜ ∧ cutOrder (project (center U I) R) A = 2 ∧
      ∀ j ∈ A, Reads (center U I) X (LinearMap.proj j.val) := by
  have pos : 0 < finrank (ZMod 2) (sectionSpace U X) := (Nat.zero_le _).trans_lt hX
  have pos' : 0 < finrank (ZMod 2) (sectionSpace U Xᶜ) := (Nat.zero_le _).trans_lt hY
  have left := Cut.bigger pos
  have right := Cut.bigger pos'
  rw [cutOrder_compl] at right
  have low : 2 ≤ cutOrder U X := by
    have := h3.2 X
    omega
  have a := cutOrder_add_finrank (center U I) X
  rw [(clear_eq U p I X hp hs).2] at a
  have b := cutOrder_add_finrank (project (center U I) R) A
  rw [hr.rank] at b
  have := hd.rank
  have := he.rank
  have eq : cutOrder U X = 2 := by omega
  refine ⟨⟨by omega,eq,pos⟩,⟨by omega,(cutOrder_compl U X).trans eq,pos'⟩,
    by omega,Cut.reverse hd ?_⟩
  omega

end GroupOptimization.GeneralDeltaIP.Wing
