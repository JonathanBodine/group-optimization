import TrimodularIP.Toolkit.Circuit

/-! # Machine program for a conforming circuit in a TU kernel -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

variable {p : ∀ i, Fin (n i)}

theorem loProgram (hz : SP E (fun i ↦ .integerVector (z i)))
    (hp : SP E (fun i ↦ .idx (p i).val)) :
    SP E (fun i ↦ .integerVector (lo (z i) (p i))) := by
  refine hz.len.vector fun D t hj ↦ ?_
  have h := ((hz.pull t).entry hj).ltQ (Run.zeroQ D)
  have e := hj.eqFin (j := fun i : Steps n ↦ p i.1) (hp.pull t)
  exact (h.iteQ (Run.oneQ D).negQ (e.iteQ (Run.oneQ D) (Run.zeroQ D))).congr
    fun i ↦ by simp [lo]

theorem upProgram (hz : SP E (fun i ↦ .integerVector (z i)))
    (hp : SP E (fun i ↦ .idx (p i).val)) :
    SP E (fun i ↦ .integerVector (up (z i) (p i))) := by
  refine hz.len.vector fun D t hj ↦ ?_
  have h := (Run.zeroQ D).ltQ ((hz.pull t).entry hj)
  have e := hj.eqFin (j := fun i : Steps n ↦ p i.1) (hp.pull t)
  exact (h.iteQ (Run.oneQ D) (e.iteQ (Run.oneQ D).negQ (Run.zeroQ D))).congr
    fun i ↦ by simp [up]

theorem priceProgram (hz : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (price (z i))) := by
  refine hz.len.vector fun D t hj ↦ ?_
  have h := ((hz.pull t).entry hj).ltQ (Run.zeroQ D)
  exact (h.iteQ (Run.oneQ D) (Run.oneQ D).negQ).congr fun i ↦ by simp [price]

theorem atPositionProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hz : SP E (fun i ↦ .integerVector (z i))) (hp : SP E (fun i ↦ .idx (p i).val))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, A i *ᵥ z i = 0)
    (hn : ∀ i, z i (p i) ≠ 0) :
    SP E (fun i ↦ .integerVector (atPosition (ht i) (he i) (hn i))) :=
  boxProgram hA (zeroProgram hA.len) (zeroProgram hA.len) (loProgram hz hp)
    (upProgram hz hp) (priceProgram hz) ht (fun i ↦ nonempty (ht i) (he i) (hn i))

theorem nonzeroProgram (hz : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .bit (decide (z i ≠ 0))) := by
  have h : SP E (fun i ↦ .bit (decide (∃ j, z i j ≠ 0))) := by
    refine hz.len.any fun D t hj ↦ ?_
    exact (((hz.pull t).entry hj).eqQ (Run.zeroQ D)).neg.iff fun _ ↦ by simp
  exact h.iff fun _ ↦ Function.ne_iff.symm

theorem positionProgram (hz : SP E (fun i ↦ .integerVector (z i))) (hn : ∀ i, z i ≠ 0) :
    SP E (fun i ↦ .idx (pick (Circuits.exists_coord (hn i))).val) := by
  refine hz.len.selectIndex (fun i ↦ Circuits.exists_coord (hn i)) fun D t hj ↦ ?_
  exact (((hz.pull t).entry hj).eqQ (Run.zeroQ D)).neg.iff fun _ ↦ by simp

end GroupOptimization.TrimodularIP.Toolkit
