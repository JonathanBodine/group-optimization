import TrimodularIP.BitCode.Coefficients

/-!
# A timed implementation of the padded modular dependence
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable {Ω : Type} {E : Env Ω} {I : Ω → Job}

open Short.Basis

theorem orderCode (h : SP E (fun i ↦ (I i).src)) :
    SP E (fun i ↦ .indices fun j ↦ ((I i).order j).val) :=
  (show SP E (fun i ↦ .mat (overQ (I i).X.Q)) from h.snd.fst.fst.fst).greedyOrder
    h.snd.snd.fst (fun i ↦ (I i).rank)

theorem modulusCode (h : SP E (fun i ↦ (I i).src)) :
    SP E (fun i ↦ .rat (I i).p) := by
  refine h.snd.snd.snd.castQ.congr fun i ↦ ?_
  rcases (I i).prime with hp|hp <;> simp [hp]

theorem tableCode (hs : ∀ i, E.oracle i = silent) (h : SP E (fun i ↦ (I i).src)) :
    ISP E (fun i ↦ .mat (overQ (I i).table)) := by
  have hX : SP E (fun i ↦ .mat (overQ (I i).X.Q)) := h.snd.fst.fst.fst
  exact residuesCode (B := fun i ↦ (I i).block) hs (hX.pickRows (orderCode h))
    (fun i ↦ (I i).nonzero) (modulusCode h) (fun i ↦ by have := (I i).prime; omega)

theorem localCode (h : SP E (fun i ↦ (I i).src))
    (ht : SP E (fun i ↦ .mat (overQ (I i).table))) :
    SP E (fun i ↦ .integerVector (I i).localRow) := by
  have hp := pivotCode ht (fun i ↦ (I i).entry)
  exact rowCode ht (modulusCode h) hp.1 hp.2

theorem incidenceCode {m n : Ω → ℕ} {v : ∀ i, Fin (n i) → ℤ}
    {j : ∀ i, Fin (m i)} {g : ∀ i, Fin (n i) → Fin (m i)}
    (hv : SP E (fun i ↦ .integerVector (v i)))
    (hj : SP E (fun i ↦ .idx (j i).val))
    (ho : SP E (fun i ↦ .indices fun k ↦ (g i k).val)) :
    SP E (fun i ↦ .rat (∑ k, if g i k = j i then (v i k : ℚ) else 0)) := by
  refine hv.len.sumQ fun D l hk ↦ ?_
  have idx := (ho.pull l).get (i := fun i ↦ i.2) hk
  have h := (idx.eq (hj.pull l)).iff (B := fun i ↦ g i.1 i.2 = j i.1)
    (fun _ ↦ Fin.ext_iff.symm)
  exact h.iteQ ((hv.pull l).entry hk) (.zeroQ D)

theorem scatterCode (h : SP E (fun i ↦ (I i).src))
    (hv : SP E (fun i ↦ .integerVector (I i).localRow)) :
    SP E (fun i ↦ .integerVector (I i).coeff) := by
  have ho := orderCode h
  refine h.snd.snd.fst.len.vector fun _ l hi ↦ ?_
  exact (incidenceCode (Ω := Steps (fun i ↦ (I i).m))
    (m := fun i ↦ (I i.1).m) (n := fun i ↦ (I i.1).n)
    (v := fun i ↦ (I i.1).localRow) (j := fun i ↦ i.2) (g := fun i ↦ (I i.1).order)
    (hv.pull l) hi (ho.pull l)).congr fun i ↦ by simp [coeff]

theorem coefficientCode (hs : ∀ i, E.oracle i = silent) (h : SP E (fun i ↦ (I i).src)) :
    ISP E (fun i ↦ .integerVector (I i).coeff) :=
  (tableCode hs h).share hs fun _ l ht ↦
    (scatterCode (h.pull l) (localCode (h.pull l) ht)).integer (l.silent hs)

end GroupOptimization.TrimodularIP.Nearby.Job
