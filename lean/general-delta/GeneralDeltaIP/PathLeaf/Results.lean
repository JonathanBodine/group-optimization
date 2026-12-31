import GeneralDeltaChallenges.PathMarks

/-! # A leaf among compatible marked positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathMarks

open Finset
open scoped Classical

variable {M α : Type} [Fintype M]

private def flat (o : M) (f : M → α) :=
  ∀ u ∈ off o f, ∀ v ∈ off o f, f u = f v

private def score (o : M) (f : M → α) : ℕ :=
  2 * (off o f).card + if flat o f then 1 else 0

private theorem mem_off {o u : M} {f : M → α} : u ∈ off o f ↔ f u ≠ f o := by
  simp [off]

private theorem constant_on {o : M} {f g : M → α}
    (cost : score o f ≤ score o g) (h : covers f g) :
    ∀ u ∈ off o f, ∀ v ∈ off o f, g u = g v := by
  obtain ⟨a,b,cover⟩ := h
  intro u hu v hv
  by_cases root : f o = a
  · have forced (w) (hw : w ∈ off o f) : g w = b :=
      (cover w).resolve_left fun eq ↦ mem_off.mp hw (eq.trans root.symm)
    exact (forced u hu).trans (forced v hv).symm
  have gb := (cover o).resolve_left root
  have fixed (w) (hw : w ∈ off o g) : f w = a :=
    (cover w).resolve_right fun eq ↦ mem_off.mp hw (eq.trans gb.symm)
  have sub : off o g ⊆ off o f := fun w hw ↦
    mem_off.mpr fun eq ↦ root (eq.symm.trans (fixed w hw))
  unfold score at cost
  have eq := eq_of_subset_of_card_le sub (by split_ifs at cost <;> omega)
  have ff : flat o f := by
    unfold flat
    rw [← eq]
    exact fun w hw z hz ↦ (fixed w hw).trans (fixed z hz).symm
  have fg : flat o g := by
    by_contra no
    rw [ite_eq_left ff, ite_eq_right no, eq] at cost
    omega
  rw [← eq] at hu hv
  exact fg u hu v hv

theorem exists_leaf : Leaf := by
  intro ι M α _ J x ne compat o
  obtain ⟨i, hi, best⟩ := exists_min_image J (fun k ↦ score o (x k)) ne
  exact ⟨i, hi, fun j hj ne ↦ constant_on (best j hj) (compat i hi j hj ne.symm)⟩

end GroupOptimization.GeneralDeltaIP.PathMarks
