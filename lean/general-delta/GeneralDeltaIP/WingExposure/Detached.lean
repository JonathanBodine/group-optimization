import GeneralDeltaIP.WingExposure.Chain
import GeneralDeltaIP.WingLive.Results
import GeneralDeltaIP.WingSize.Results

/-! # Separating the nonlive remainder

Keep the nonlive residual labels and the slots of private rows avoiding
all live labels. Every private row is supported entirely on one side,
and the cleared words vanish on the kept side.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.Exposure

open Binary
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

def remainder (P : Chart U D) : Set ι :=
  {z | z ∈ D ∧ ¬ P.Live z ∧ (z ∈ P.slots → ∀ e ∈ D, P.Live e → P.row z e = 0)}

private noncomputable def mask (X : Set ι) : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x := X.indicator x
  map_add' x y := by
    funext i
    by_cases hi : i ∈ X <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ X <;> simp [hi]

variable [Fintype ι] (hc : ThreeConnected U) (hd : cutOrder U D = 2)
    (hn : Unexposed U D) (P : Chart U D)

include hc hd hn

private theorem row_mask (i) (hi : i ∈ P.slots) : mask (remainder P) (P.row i) ∈ U := by
  by_cases miss : ∀ e ∈ D, P.Live e → P.row i e = 0
  · have sub : Function.support (P.row i) ⊆ remainder P := by
      intro z nz
      have hz := P.supp i hi nz
      refine ⟨hz,fun live ↦ nz (miss z hz live),?_⟩
      intro slot
      have eq : i = z := by_contra fun ne ↦ nz (by simp [P.entry i hi z slot,ne])
      exact eq ▸ miss
    have eq : mask (remainder P) (P.row i) = P.row i := by
      funext z
      by_cases hz : z ∈ remainder P
      · exact Set.indicator_of_mem hz _
      exact (Set.indicator_of_notMem hz _).trans (by_contra fun ne ↦ hz (sub (Ne.symm ne)))
    exact eq.symm ▸ P.mem i hi
  push Not at miss
  obtain ⟨e,he,live,ne⟩ := miss
  have one : P.row i e = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ne
  have eq : mask (remainder P) (P.row i) = 0 := by
    funext z
    by_cases hz : z ∈ remainder P
    · refine (Set.indicator_of_mem hz _).trans ?_
      by_cases slot : z ∈ P.slots
      · have diff : i ≠ z := fun same ↦ ne (same.symm ▸ hz.2.2 slot e he live)
        exact (P.entry i hi z slot).trans (ite_eq_right diff)
      exact no_new singleton hc hd hn P hi he live one hz.1 slot hz.2.1
    exact Set.indicator_of_notMem hz _
  rw [eq]
  exact U.zero_mem

theorem detached (x : ι → ZMod 2) (hx : x ∈ U) : (remainder P).indicator x ∈ U := by
  obtain ⟨y,hy,eq⟩ := P.decompose x hx
  have zero : mask (remainder P) y = 0 := by
    funext z
    by_cases hz : z ∈ remainder P
    · exact (Set.indicator_of_mem hz _).trans (by_contra fun ne ↦ hz.2.1 ⟨y,hy,ne⟩)
    exact Set.indicator_of_notMem hz _
  change mask (remainder P) x ∈ U
  rw [eq,map_add,zero,zero_add,map_sum]
  refine U.sum_mem fun i hi ↦ ?_
  rw [map_smul]
  exact U.smul_mem _ (row_mask hc hd hn P i (Set.mem_toFinset.mp hi))

end GroupOptimization.GeneralDeltaIP.Wing.Exposure
