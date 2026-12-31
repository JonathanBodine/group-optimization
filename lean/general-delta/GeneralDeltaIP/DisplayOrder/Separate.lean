import GeneralDeltaChallenges.DisplayOrder
import GeneralDeltaIP.DisplayOrder.Marker

/-! # Restricting a binary dependence to a branch

The cut marker only needs to be constant. At every node outside the
branch we use a word supported on that marker with the same constant.
For a short marker the padding forces the constant to be zero.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Assembly GroupConstrainedIP
open scoped Classical

variable {n b k e : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {x y : Fin n → ZMod 2} {t s : Fin k → Fin 3 → ZMod 2}

def Traces (S : SignedTree n b k) (x : Fin n → ZMod 2) (t : Fin k → Fin 3 → ZMod 2) :=
  ∀ u, ∃ w, Kernel (S.display u) w ∧
    (∀ a i, S.pos u a = some i → w i = x a) ∧
    ∀ j, S.incident u j → marker w (S.slot u j) = t j

private theorem marker_sub (a : Slot e) (v w : Fin e → ZMod 2) :
    marker (v-w) a = marker v a - marker w a := by
  funext i
  cases a <;> fin_cases i <;> simp [marker]

theorem Traces.sub (hx : Traces S x t) (hy : Traces S y s) : Traces S (x-y) (t-s) := by
  intro u
  obtain ⟨v,hv,pv,mv⟩ := hx u
  obtain ⟨w,hw,pw,mw⟩ := hy u
  refine ⟨v-w,subKernel _ hv hw,fun a i h ↦ ?_,fun j h ↦ ?_⟩
  · rw [Pi.sub_apply,pv a i h,pw a i h,Pi.sub_apply]
  rw [marker_sub,mv j h,mw j h,Pi.sub_apply]

private theorem outside (valid : S.Valid) (h : Traces S x t) (j : Fin k)
    (flat : ∀ i, t j i = t j 2) (u : Fin b) :
    ∃ w, Kernel (S.display u) w ∧ (∀ i ∉ (S.slot u j).uses, w i = 0) ∧
      (S.incident u j → marker w (S.slot u j) = t j) := by
  by_cases short : (S.slot u j).short
  · refine ⟨0,zeroKernel _,fun _ _ ↦ rfl,fun inc ↦ ?_⟩
    obtain ⟨v,_,_,mv⟩ := h u
    have eq := mv j inc
    have zero : t j 2 = 0 := by
      rw [← eq]
      cases slot : S.slot u j with
      | empty => rfl
      | single _ => rfl
      | triple _ => simp [slot,Slot.short] at short
    funext i
    rw [flat,zero]
    cases S.slot u j <;> fin_cases i <;> rfl
  refine ⟨_,tripleKernel valid u j short (t j 2),fun _ hi ↦ Set.indicator_of_notMem hi _,?_⟩
  intro _
  cases slot : S.slot u j with
  | empty | single => simp [slot,Slot.short] at short
  | triple f =>
    funext i
    exact (Set.indicator_of_mem (Set.mem_range_self (f := f) i)
      (fun _ ↦ t j 2)).trans (flat i).symm

private theorem marker_zero (a : Slot e) (w : Fin e → ZMod 2)
    (zero : ∀ i ∈ a.uses, w i = 0) : marker w a = 0 := by
  cases a with
  | empty => rfl
  | single i =>
    funext j
    fin_cases j <;> simp [marker,zero i (Set.mem_singleton i)]
  | triple f => exact funext fun i ↦ zero _ (Set.mem_range_self i)

theorem Traces.restrict (h : Traces S x t) (valid : S.Valid) (own : Packing.Owns S home)
    (j : Fin k) (flat : ∀ i, t j i = t j 2) :
    BinaryProjection S ((↑(branch S home j) : Set (Fin n)).indicator x) := by
  let D := S.tree.branch j
  let q := fun l ↦ if S.tree.child l ∈ D then t l else 0
  have label (a : Fin n) (u i) (pos : S.pos u a = some i) :
      a ∈ (↑(branch S home j) : Set (Fin n)) ↔ u ∈ D := by
    have eq := (own a u).mp (by simp [pos])
    simp [branch,eq,D]
  have aligned (u) (l : Fin k) (ne : l ≠ j) (inc : S.incident u l) :
      S.tree.child l ∈ D ↔ u ∈ D := by
    rcases inc with rfl | rfl
    · exact (S.tree.cut j l ne.symm).symm
    exact Iff.rfl
  refine ⟨q,fun u ↦ ?_⟩
  by_cases hu : u ∈ D
  · obtain ⟨w,hw,pos,mk⟩ := h u
    refine ⟨w,hw,fun a i ha ↦ ?_,fun l hl ↦ ?_⟩
    · rw [Set.indicator_of_mem ((label a u i ha).mpr hu),pos a i ha]
    have yes : S.tree.child l ∈ D := by
      by_cases eq : l = j
      · exact eq.symm ▸ S.tree.inside j
      exact (aligned u l eq hl).mpr hu
    exact (mk l hl).trans (ite_eq_left yes).symm
  obtain ⟨w,hw,off,mk⟩ := outside valid h j flat u
  refine ⟨w,hw,fun a i ha ↦ ?_,fun l hl ↦ ?_⟩
  · rw [Set.indicator_of_notMem (mt (label a u i ha).mp hu)]
    have named := (valid.inverse u i a).mpr ha
    exact off i ((valid.partition u i).mp (by simp [named]) j)
  by_cases eq : l = j
  · subst l
    exact (mk hl).trans (ite_eq_left (show S.tree.child j ∈ D from S.tree.inside j)).symm
  have no := mt (aligned u l eq hl).mp hu
  exact (marker_zero _ _ (fun i hi ↦ off i (valid.apart u l j eq i hi))).trans (ite_eq_right no).symm

end GroupOptimization.GeneralDeltaIP.DisplayTree
