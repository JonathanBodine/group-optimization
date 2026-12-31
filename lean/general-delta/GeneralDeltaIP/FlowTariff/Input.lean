import GeneralDeltaIP.FlowTariff.Constraints

/-! # Solving either compact LP with the shared integer LP program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem rhsCode (trial : Bool) (f : ∀ i, Fin (m i) → Dart (Fin (n i)))
    (a : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ (rN (m i)).weights (model (f i) (c i) trial).b) := by
  refine rowsCode (fun i r ↦ .rat ((model (f i) (c i) trial).b r))
    a.len ?_ a ?_
  · exact (Run.const E Numbering.binary.n).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [model]
  exact a.len.vec fun _ l _ ↦ (a.len.pull l).vec fun D _ _ ↦
    (Run.const D Numbering.binary.n).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [model]

theorem objectiveCode (trial : Bool) (c : ∀ i, Fin (m i) → ℤ)
    (a : SP E (fun i ↦ graphCode (f i))) :
    SP E (fun i ↦ (cN (n i) (m i)).weights (model (f i) (c i) trial).c) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine colsCode (fun i t ↦ .rat ((model (f i) (c i) trial).c t))
    hn hm ?_ (hn.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [model])
    (hm.vec fun _ l _ ↦ (hn.pull l).vec fun D _ _ ↦
      (Run.zeroQ D).congr fun _ ↦ by simp [model]) ?_
  · cases trial
    · exact (Run.zeroQ E).congr fun _ ↦ by simp [model]
    exact (Run.oneQ E).congr fun _ ↦ by simp [model]
  refine hm.vec fun _ l x ↦ (hm.pull l).vec fun D h y ↦ ?_
  cases trial
  · exact Relax.CoreCode.unitCode (x.pull h) y
  exact (Run.zeroQ D).congr fun _ ↦ by simp [model]

theorem solve (trial : Bool) (seed : Binary src (fun _ ↦ Seed.seed true))
    (graph : Binary src (fun i ↦ graphCode (f i)))
    (w : Binary src (fun i ↦ .integerVector (c i)))
    (ok : ∀ i, (model (f i) (c i) trial).Ok) :
    ∃ Z : ∀ i, FiniteLP.Witness (Row (Fin (m i))) (Col (Fin (n i)) (Fin (m i))),
      (∀ i, (model (f i) (c i) trial).Cert (Z i)) ∧
      Binary src (fun i ↦ Value.pair (.pair (.rat (Z i).p) ((cN (n i) (m i)).weights (Z i).x))
        (.pair (.rat (Z i).q) ((rN (m i)).weights (Z i).y))) := by
  have mat := Binary.map seed graph fun _ a ↦ matrixCode trial a
  have rhs := Binary.map seed w fun _ a ↦ rhsCode trial f a
  have obj := Binary.map seed graph fun _ a ↦ objectiveCode trial c a
  exact NumberLP.solve (fun i ↦ rN (m i)) (fun i ↦ cN (n i) (m i))
    (fun i ↦ model (f i) (c i) trial) 2 (seed.pair (mat.pair (rhs.pair obj)))
    (fun i ↦ small (f i) (c i) trial) ok

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
