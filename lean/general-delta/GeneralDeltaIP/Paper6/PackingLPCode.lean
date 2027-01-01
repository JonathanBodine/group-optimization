import GeneralDeltaIP.Paper6.PackingVisits
import GeneralDeltaIP.Paper6.PackingCert

/-! # Encoding the final ternary packing LP -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open WalkLP

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Stable.Graph (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {Z : ∀ i, WalkLP.Solution (Fin (n i))}
    {m : Ω → ℕ} {T : ∀ i, Fin (m i) → Item (Fin (n i))}

theorem matrixCode (size : SP E (fun i ↦ .idx (n i))) (items : SP E (fun i ↦ encoded (T i))) :
    SP E (fun i ↦ .integerMatrix (mat (T i))) := by
  let L := fun i ↦ vertices (n i)
  let M := fun i ↦ vertices (m i)
  let f := fun i r ↦ Value.integerVector (coeff (T i) r)
  refine NumberLP.sumTable M (fun i ↦ (L i).sum (L i)) f ?_ ?_
  · refine items.len.vec fun F l j ↦ (items.len.pull l).vector fun H r k ↦ ?_
    refine (((j.pull r).eqFin k).ite (Run.oneQ H).negQ (Run.zeroQ H)).congr fun i ↦ ?_
    change _ = Value.rat (coeff (T i.1.1) (.inl i.1.2) i.2)
    rw [coeff]
    split <;> norm_num
  refine NumberLP.sumTable L L (fun i r ↦ f i (.inr r)) ?_ ?_
  · refine size.vec fun F l v ↦ (items.len.pull l).vector fun H r j ↦ ?_
    have h := visitsCode (E := H) (n := fun i ↦ n i.1.1) (I := fun i ↦ T i.1.1 i.2)
      (v := fun i ↦ i.1.2) (size.pull (r.trans l))
      ((items.pull (r.trans l)).get (i := fun i ↦ i.2) j) (v.pull r)
    refine (h.ite (Run.oneQ H) (Run.zeroQ H)).congr fun i ↦ ?_
    change _ = Value.rat (coeff (T i.1.1) (.inr (.inl i.1.2)) i.2)
    rw [coeff]
    split <;> norm_num
  refine size.vec fun F l v ↦ (items.len.pull l).vector fun H r j ↦ ?_
  have h := visitsCode (E := H) (n := fun i ↦ n i.1.1) (I := fun i ↦ T i.1.1 i.2)
    (v := fun i ↦ i.1.2) (size.pull (r.trans l))
    ((items.pull (r.trans l)).get (i := fun i ↦ i.2) j) (v.pull r)
  refine (h.ite (Run.oneQ H).negQ (Run.zeroQ H)).congr fun i ↦ ?_
  change _ = Value.rat (coeff (T i.1.1) (.inr (.inr i.1.2)) i.2)
  rw [coeff]
  split <;> norm_num

theorem rhsCode (size : SP E (fun i ↦ .idx (m i)))
    (cost : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (rhs (m i) (w i))) := by
  let L := fun i ↦ vertices (n i)
  let M := fun i ↦ vertices (m i)
  let f := fun i r ↦ Value.rat (limit (m := m i) (w i) r)
  refine NumberLP.sumTable M (fun i ↦ (L i).sum (L i)) f ?_ ?_
  · exact size.vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [f,limit]
  refine NumberLP.sumTable L L (fun i r ↦ f i (.inr r)) cost ?_
  refine cost.len.vec fun F l v ↦ ((cost.pull l).entry v).negQ.congr fun i ↦ ?_
  change _ = Value.rat ((-w i.1) i.2)
  simp

theorem gainCode (items : SP E (fun i ↦ encoded (T i))) :
    SP E (fun i ↦ .integerVector (gain (T i))) := by
  refine items.len.vector fun F l j ↦ ?_
  have h := ((items.pull l).get (i := fun i ↦ i.2) j).fst.holds
  refine (h.ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
  simp [gain,apply_ite Value.rat]

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
