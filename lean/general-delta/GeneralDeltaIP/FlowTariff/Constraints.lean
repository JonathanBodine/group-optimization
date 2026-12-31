import GeneralDeltaIP.FlowTariff.Coefficients

/-! # Reading the graph to construct the rectangular constraint matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem balanceRow (trial : Bool) {j : ∀ i, Fin (m i)}
    (a : SP E (fun i ↦ graphCode (f i))) (p : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial (.inr (.inl (j i))) t)) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine colsCode (fun i t ↦ .rat (entry (f i) trial (.inr (.inl (j i))) t))
    hn hm ((Run.oneQ E).congr fun _ ↦ by simp [entry]) (a.snd.get p) ?_ ?_
  · exact hm.vec fun _ l _ ↦ (hn.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [entry]
  exact hm.vec fun _ l _ ↦ (hm.pull l).vec fun _ t k ↦
    Relax.CoreCode.unitCode ((p.pull l).pull t) k

theorem rateRow (trial : Bool) {b : Ω → Bool} (a : SP E (fun i ↦ graphCode (f i)))
    (p : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial (.inl (b i)) t)) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  exact colsCode (fun i t ↦ .rat (entry (f i) trial (.inl (b i)) t))
    hn hm (capCode trial p)
    (hn.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [entry])
    (hm.vec fun _ l _ ↦ (hn.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [entry])
    (hm.vec fun _ l _ ↦ (hm.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [entry])

theorem matrixCode (trial : Bool) (a : SP E (fun i ↦ graphCode (f i))) :
    SP E (fun i ↦ (rN (m i)).table fun r ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial r t)) := by
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine rowsCode (fun i r ↦ (cN (n i) (m i)).table fun t ↦ .rat (entry (f i) trial r t))
    hm ?_ (hm.vec fun _ l j ↦ balanceRow trial (a.pull l) j) ?_
  · exact (Run.const E Numbering.binary.n).vec fun D h b ↦
      rateRow trial (a.pull h) (WalkLP.atKey (E := D) (fun _ ↦ Numbering.binary) b)
  exact hm.vec fun _ l j ↦ (hm.pull l).vec fun D h k ↦
    (Run.const D Numbering.binary.n).vec fun F r b ↦
      bandRow trial (((a.pull l).pull h).pull r) ((j.pull h).pull r) (k.pull r)
        (WalkLP.atKey (E := F) (fun _ ↦ Numbering.binary) b)

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
