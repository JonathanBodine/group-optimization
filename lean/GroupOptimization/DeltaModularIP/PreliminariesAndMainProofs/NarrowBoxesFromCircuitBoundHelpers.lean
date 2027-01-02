import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

section

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

structure narrowBoxes_aux_data (g : ℕ) where
  n : ℕ
  r : ℕ
  L : RationalSpace (Fin n)
  A : Presentation n r
  B : Box n
  desc : A.Describes L
  c : ℕ
  order : B.labels.m ≤ g

theorem narrowBoxes_aux_words {g : ℕ} :
    Time (fun i : narrowBoxes_aux_data g ↦ i.n + i.r)
      (fun i ↦ (i.B.problemInput i.A).words) := by
  let Ω := narrowBoxes_aux_data g
  let N := fun i : Ω ↦ i.n + i.r
  have hn : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ Nat.le_add_right ..
  have hr : Time N (fun i ↦ i.r) := Small.base.mono fun i ↦ Nat.le_add_left ..
  have hg : Time N (fun i ↦ i.B.labels.m) := (Small.const g).mono fun i ↦ i.order
  have mat : Time N (fun i ↦ i.A.input.words) := by
    have row := (hr.add hr).add (.const 1)
    have col := (hn.add hn).add (.const 1)
    have first := ((hn.mul row).add hn).add (.const 1)
    have second := ((hr.mul col).add hr).add (.const 1)
    refine ((Small.const 1).add (((hr.add (.const 1)).add (first.max second)).add
      (.const 1)) |>.add (.const 1)).mono ?_
    intro i
    cases i.A <;> simp only [Presentation.input, Value.words, Value.integerMatrix,
      Value.integerVector, Value.rats, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _
  have labels : Time N (fun i ↦ i.B.labels.input.words) := by
    refine WordCost.pair (WordCost.vec hg (WordCost.vec (hg.pull Sigma.fst) ?_))
      (WordCost.pair (WordCost.vec hn ?_) ?_)
    · exact WordCost.index ((hg.pull Sigma.fst).pull Sigma.fst)
    · exact WordCost.index (hg.pull Sigma.fst)
    · exact WordCost.index hg
  have box : Time N (fun i ↦ i.B.input.words) := by
    refine WordCost.pair (WordCost.fractions hn) (WordCost.pair (WordCost.vec hn ?_)
      (WordCost.pair (WordCost.vec hn ?_) (WordCost.pair (WordCost.vec hn (.const 1)) labels)))
    · exact (Small.const 3).mono fun i ↦ by cases i.1.B.lower i.2 <;> simp [Box.endpoint, Value.words]
    · exact (Small.const 3).mono fun i ↦ by cases i.1.B.upper i.2 <;> simp [Box.endpoint, Value.words]
  exact WordCost.pair mat (WordCost.pair (WordCost.vec hn (.const 3)) box)

end
end GroupOptimization.DeltaModularIP
end
