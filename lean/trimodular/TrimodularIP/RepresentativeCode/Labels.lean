import TrimodularIP.RepresentativeCode.Components

/-! # Programs for the components and signed exchange rows -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

variable {Ω : Type*} {E : Env Ω} {m n p : Ω → ℕ}
    {A : ∀ u, Mat ℚ (m u) (n u)} {I : ∀ u, Finset (Fin (n u))}
    {c : ∀ u, Fin (n u) → Fin (p u)} {a b : ∀ u, Fin (p u)}
    {L : ∀ u, Fin (n u) → Fin (n u)} {σ : ∀ u, Fin (n u) → ℤ}

theorem pairCode (hI : SP E (fun u ↦ .mask (I u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hb : SP E (fun u ↦ .idx (b u).val)) :
    SP E (fun u ↦ .mask (paired (I u) (c u) (a u) (b u))) := by
  refine hI.len.mask fun D l hi ↦ ?_
  have hi' := (hI.pull l).mem hi
  have h := (hc.pull l).indexAt hi
  exact ((hi'.conj (h.eqFin (ha.pull l))).disj (hi'.conj (h.eqFin (hb.pull l)))).iff
    fun u ↦ by rw [mem_paired]; simp only [part,mem_filter]

theorem weightCode (hI : SP E (fun u ↦ .mask (I u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hb : SP E (fun u ↦ .idx (b u).val)) :
    SP E (fun u ↦ .rats (weight (I u) (c u) (a u) (b u))) := by
  have hp := pairCode hI hc ha hb
  refine hI.len.vector fun D l hi ↦ ?_
  have t := ((hc.pull l).indexAt hi).eqFin (ha.pull l)
  exact (((hp.pull l).mem hi).iteQ (t.iteQ (Run.oneQ D) (Run.oneQ D).negQ)
    (Run.zeroQ D)).congr fun u ↦ by simp [weight,side]

theorem labelsCode (hA : SP E (fun u ↦ .mat (A u))) (hI : SP E (fun u ↦ .mask (I u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hb : SP E (fun u ↦ .idx (b u).val)) :
    SP E (fun u ↦ .indices fun i ↦
      (names (componentMatrix (A u) (I u) (c u) (a u) (b u)) i).val) := by
  have h := Resign.projectProgram hA hI.len
  have hw := weightCode hI hc ha hb
  apply namesCode _ hI.len
  refine hI.len.vec fun D l hi ↦ (hI.len.pull l).vector fun F r hj ↦ ?_
  exact ((((h.pull l).matrixColumn hi).pull r).entry hj).mulQ ((hw.pull (r.trans l)).entry hj)

theorem exchangeCode (hI : SP E (fun u ↦ .mask (I u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hb : SP E (fun u ↦ .idx (b u).val))
    (hl : SP E (fun u ↦ .indices fun j ↦ (L u j).val)) :
    SP E (fun u ↦ .integerMatrix (Matrix.of (exchangeRow (I u) (c u) (a u) (b u) (L u)))) := by
  have hw := weightCode hI hc ha hb
  refine hI.len.vec fun D l hi ↦ (hI.len.pull l).vector fun F r hj ↦ ?_
  have t := ((hl.pull (r.trans l)).indexAt hj).eqFin (hi.pull r)
  exact (t.iteQ ((hw.pull (r.trans l)).entry hj) (Run.zeroQ F)).congr fun u ↦ by
    by_cases e : L u.1.1 u.2 = u.1.2 <;> simp [exchangeRow,weight,e]

theorem switchedCode (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hb : SP E (fun u ↦ .idx (b u).val))
    (hl : SP E (fun u ↦ .indices fun j ↦ (L u j).val))
    (hs : SP E (fun u ↦ .integerVector (σ u))) :
    SP E (fun u ↦ .indices fun i ↦ (switched (c u) (a u) (b u) (L u) (σ u) i).val) := by
  refine hc.len.vec fun D l hi ↦ ?_
  have t := (hc.pull l).indexAt hi
  have z := ((hs.pull l).entry ((hl.pull l).indexAt hi)).eqQ (Run.oneQ D).negQ
  have y := (t.eqFin (ha.pull l)).iteIdx (hb.pull l)
    ((t.eqFin (hb.pull l)).iteIdx (ha.pull l) t)
  exact (z.iteIdx y t).congr fun u ↦ by
    have e : ((σ u.1 (L u.1 u.2) : ℚ) = -1) ↔ σ u.1 (L u.1 u.2) = -1 := by norm_cast
    simp only [switched,swapIf,e]
    split_ifs <;> simp_all [Equiv.swap_apply_def]

end GroupOptimization.TrimodularIP.RepresentativeCode
