import GeneralDeltaChallenges.CliqueComponents
import GeneralDeltaIP.PairDetach.Results

/-! # Recording a linear reading as an extra coordinate

Append the reading at the coordinate `none`. An elementary word
using this new coordinate remains elementary on the old labels,
since a smaller support could only add the coordinate already in use.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Joint

open Function Relations Replication
open scoped Classical

variable {E : Type} {A : Space E} {f : Bits E →ₗ[ZMod 2] ZMod 2}

def attach (f : Bits E →ₗ[ZMod 2] ZMod 2) : Bits E →ₗ[ZMod 2] Bits (Option E) where
  toFun x i := i.elim (f x) x
  map_add' x y := by funext i; cases i <;> simp
  map_smul' c x := by funext i; cases i <;> simp

theorem detach {x : Bits (Option E)} (hx : x ∈ carrying (A.map (attach f)) {none}) :
    Pair.Elementary A (x ∘ some) ∧ f (x ∘ some) ≠ 0 := by
  obtain ⟨elem,i,hi,(rfl : i = none)⟩ := hx
  obtain ⟨y,hy,rfl⟩ := elem.1
  change f y ≠ 0 at hi
  change Pair.Elementary A y ∧ f y ≠ 0
  refine ⟨⟨hy,fun eq ↦ hi (by rw [eq,map_zero]),?_⟩,hi⟩
  intro z hz nz sub
  have lift : support (attach f z) ⊆ support (attach f y) := by
    rintro (_|a) h
    · exact hi
    exact sub h
  have pos : attach f z ≠ 0 := fun eq ↦ nz (funext fun a ↦ congrFun eq (some a))
  have le := elem.2.2 _ ⟨z,hz,rfl⟩ pos lift
  exact fun a ha ↦ @le (some a) ha

variable [Fintype E]

theorem covers {S : Set E} (h : Component A S) {x : Bits E}
    (hx : x ∈ Pair.onSet A S) (fx : f x ≠ 0) :
    ∀ y ∈ Pair.onSet A S, attach f y ∈
      Submodule.span (ZMod 2) (carrying ((Pair.onSet A S).map (attach f)) {none}) := by
  let B := (Pair.onSet A S).map (attach f)
  let R := region B {none}
  let H := some ⁻¹' R
  have live : none ∈ R := Splitting.covered (show attach f x ∈ B from ⟨x,hx,rfl⟩) ⟨fx,rfl⟩
  have sub : H ⊆ S := by
    intro i hi
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (show some i ∈ R from hi)
    obtain ⟨mem,hit⟩ := Set.mem_iUnion.mp hz
    exact (Pair.mem_onSet.mp (detach mem).1.1).2 hit
  have ne : H.Nonempty := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp live
    obtain ⟨mem,_⟩ := Set.mem_iUnion.mp hz
    obtain ⟨i,hit⟩ := Function.ne_iff.mp (detach mem).1.2.1
    exact ⟨i,Splitting.inside mem (show some i ∈ support z from hit)⟩
  have closed : ClosedOn A H := by
    intro y hy
    have ys : S.indicator y ∈ Pair.onSet A S :=
      Pair.mem_onSet.mpr ⟨h.2.1 _ hy,Set.support_indicator_subset ..⟩
    have inB : attach f (S.indicator y) ∈ B := ⟨_,ys,rfl⟩
    have le : Submodule.span (ZMod 2) (carrying B {none}) ≤ B :=
      Submodule.span_le.mpr fun _ h ↦ h.1.1
    obtain ⟨v,hv,eq⟩ := le (Splitting.project B {none} inB)
    have same : v = H.indicator y := by
      funext i
      have e : v i = R.indicator (attach f (S.indicator y)) (some i) := congrFun eq (some i)
      by_cases hi : i ∈ H
      · rw [e,Set.indicator_of_mem (show some i ∈ R from hi),Set.indicator_of_mem hi]
        exact Set.indicator_of_mem (sub hi) y
      rw [e,Set.indicator_of_notMem (show some i ∉ R from hi),Set.indicator_of_notMem hi]
    exact same ▸ (Pair.mem_onSet.mp hv).1
  have eq := h.2.2 H sub ne closed
  intro y hy
  have sy : support (attach f y) ⊆ R := by
    rintro (_|i) hi
    · exact live
    exact (show i ∈ H by rw [eq]; exact (Pair.mem_onSet.mp hy).2 hi)
  have mem : R.indicator (attach f y) ∈ Submodule.span (ZMod 2) (carrying B {none}) :=
    Splitting.project B {none} (show attach f y ∈ B from ⟨_,hy,rfl⟩)
  rwa [Splitting.keep sy] at mem

end GroupOptimization.GeneralDeltaIP.Clique.Joint
