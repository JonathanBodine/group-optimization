import GeneralDeltaChallenges.ShoreIndex
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset PortMinor GroupSFM GroupSFM.Machine GroupConstrainedIP IP
open scoped Classical

variable {n : ℕ}

private def live (p : Fin n → ℕ) : Finset (Fin (n*n)) :=
  univ.filter fun j ↦ (finProdFinEquiv.symm j).2.val < p (finProdFinEquiv.symm j).1

private theorem row_ext {p : Fin n → ℕ} {x y : Rows p}
    (a : x.1 = y.1) (b : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  change i = k at a
  subst k
  exact congrArg (Sigma.mk i) (Fin.ext b)

private def unpack (p : Fin n → ℕ) (j : ↥(live p)) : Rows p :=
  ⟨(finProdFinEquiv.symm j.val).1,
    ⟨(finProdFinEquiv.symm j.val).2.val,(mem_filter.mp j.property).2⟩⟩

private def numbering (p : Fin n → ℕ) (bound : ∀ i, p i ≤ n) : Fin (live p).card ≃ Rows p :=
  ((live p).orderIsoOfFin rfl).toEquiv.trans (Equiv.ofBijective (unpack p) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply finProdFinEquiv.symm.injective
      exact Prod.ext (congrArg Sigma.fst h) (Fin.ext (congrArg (fun j ↦ j.2.val) h))
    · rintro ⟨i,j⟩
      let k : Fin n := ⟨j.val,j.isLt.trans_le (bound i)⟩
      refine ⟨⟨finProdFinEquiv (i,k),?_⟩,?_⟩
      · refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [Equiv.symm_apply_apply]
        exact j.isLt
      · apply row_ext <;> simp [unpack,k]))

theorem keys : Keys := by
  intro Ω E n S p D data bound
  have size : SP E (fun i ↦ .idx (n i)) := data.len
  have mask : SP E (fun i ↦ .mask (live (p i))) := by
    refine (size.mul size).mask fun _ l j ↦ ?_
    have w := size.pull l
    have row := (data.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1)
      (w.unpackRow w j)
    refine ((w.unpackVertex w j).lt row.fst.fst.len).iff fun i ↦ ?_
    simp [live]
  have ids := mask.orderedIndices (r := fun i ↦ (live (p i)).card) fun _ ↦ rfl
  refine ⟨_,fun i ↦ numbering (p i) (bound i),fun i ↦ ?_,?_⟩
  · simpa using card_le_univ (live (p i))
  refine ids.len.vec fun _ l j ↦ ?_
  have w := size.pull l
  have k := (ids.pull l).get (i := fun i ↦ i.2) j
  exact (w.unpackRow w k).both (w.unpackVertex w k)

end GroupOptimization.GeneralDeltaIP.Shore
