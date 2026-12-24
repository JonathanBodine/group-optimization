import TrimodularIP.RepresentativeCode.Propagation

/-! # Computing one parallel propagation round for Lemma 4.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode.Propagation

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

theorem startCode {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (n u) (n u))) := by
  refine hn.vec fun _ l hi ↦ (hn.pull l).vector fun V s hj ↦ ?_
  exact (((hi.pull s).eqFin hj).iteQ (Run.oneQ V) (Run.zeroQ V)).congr fun _ ↦ by
    simp [Matrix.one_apply]

/-- Both matrix products use the old table. Only previously zero entries
take the sign of the negated aggregate. -/
theorem stepCode {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {M : ∀ u, Mat ℤ (m u) (n u)} {B : ∀ u, Mat ℤ (n u) (n u)}
    (hM : SP E (fun u ↦ .integerMatrix (M u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hB : SP E (fun u ↦ .integerMatrix (B u))) :
    SP E (fun u ↦ .integerMatrix (step (M u) (B u))) := by
  have hm : SP E (fun u ↦ .mat (overQ (M u))) := hM
  have hb : SP E (fun u ↦ .mat (overQ (B u))) := hB
  have prod : SP E (fun u ↦ .integerMatrix ((M u)ᵀ * (M u * B u))) := by
    refine ((hm.transposed hn).matrixMul (hm.matrixMul hb hn) hn).congr fun u ↦
      congrArg Value.mat ?_
    ext i j
    simp [overQ,Matrix.mul_apply]
  refine hn.vec fun _ l hi ↦ (hn.pull l).vector fun V s hj ↦ ?_
  have old := (((hB.pull l).line hi).pull s).entry hj
  have msg := ((((prod.pull l).line hi).pull s).entry hj).negQ
  have sign := (msg.ltQ (Run.zeroQ V)).iteQ (Run.oneQ V).negQ (Run.oneQ V)
  have next := (msg.eqQ (Run.zeroQ V)).iteQ (Run.zeroQ V) sign
  exact ((old.eqQ (Run.zeroQ V)).iteQ next old).congr fun _ ↦ by
    simp [step,clip]

end GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
