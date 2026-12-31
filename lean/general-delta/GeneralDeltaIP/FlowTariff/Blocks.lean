import GeneralDeltaIP.FlowTariff.Valid
import GeneralDeltaIP.FlowTariff.Expose
import GeneralDeltaIP.WalkCode.Input
import GeneralDeltaIP.FlowMoves.Results

/-! # Numbering the two auxiliary linear programs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

def rN (m : ℕ) : Stable.Numbering (Row (Fin m)) :=
  Numbering.binary.sum ((Numbering.fin m).sum ((Numbering.fin m).prod
    ((Numbering.fin m).prod Numbering.binary)))

def cN (n m : ℕ) : Stable.Numbering (Col (Fin n) (Fin m)) :=
  (Numbering.fin 1).sum ((Numbering.fin n).sum (((Numbering.fin m).prod (Numbering.fin n)).sum
    ((Numbering.fin m).prod (Numbering.fin m))))

theorem colsCode (a : ∀ i, Col (Fin (n i)) (Fin (m i)) → Value)
    (hn : SP E (fun i ↦ .idx (n i))) (hm : SP E (fun i ↦ .idx (m i)))
    (r : SP E (fun i ↦ a i (.inl 0)))
    (p : SP E (fun i ↦ .vec (n i) fun v ↦ a i (.inr (.inl v))))
    (l : SP E (fun i ↦ .vec (m i) fun j ↦ .vec (n i) fun v ↦ a i (.inr (.inr (.inl (j,v))))))
    (b : SP E (fun i ↦ .vec (m i) fun j ↦ .vec (m i) fun k ↦ a i (.inr (.inr (.inr (j,k)))))) :
    SP E (fun i ↦ (cN (n i) (m i)).table (a i)) := by
  let L := fun i ↦ (Numbering.fin (m i)).prod (Numbering.fin (n i))
  let B := fun i ↦ (Numbering.fin (m i)).prod (Numbering.fin (m i))
  refine NumberLP.sumTable (fun _ ↦ Numbering.fin 1)
    (fun i ↦ (Numbering.fin (n i)).sum ((L i).sum (B i))) a ?_ ?_
  · exact (Run.one E).vec fun _ h _ ↦ (r.pull h).congr fun i ↦ by
      rw [show (Numbering.fin 1).e i.2 = 0 from Subsingleton.elim _ _]
  refine NumberLP.sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ (L i).sum (B i))
    (fun i j ↦ a i (.inr j)) p ?_
  refine NumberLP.sumTable L B (fun i j ↦ a i (.inr (.inr j))) ?_ ?_
  · exact NumberLP.prodTable (fun i ↦ Numbering.fin (m i)) (fun i ↦ Numbering.fin (n i))
      (fun i j ↦ a i (.inr (.inr (.inl j)))) hn l
  exact NumberLP.prodTable (fun i ↦ Numbering.fin (m i)) (fun i ↦ Numbering.fin (m i))
    (fun i j ↦ a i (.inr (.inr (.inr j)))) hm b

theorem rowsCode (a : ∀ i, Row (Fin (m i)) → Value)
    (hm : SP E (fun i ↦ .idx (m i)))
    (r : SP E (fun i ↦ Numbering.binary.table fun b ↦ a i (.inl b)))
    (p : SP E (fun i ↦ .vec (m i) fun j ↦ a i (.inr (.inl j))))
    (t : SP E (fun i ↦ .vec (m i) fun j ↦ .vec (m i) fun k ↦
      Numbering.binary.table fun b ↦ a i (.inr (.inr (j,k,b))))) :
    SP E (fun i ↦ (rN (m i)).table (a i)) := by
  let M := fun i ↦ Numbering.fin (m i)
  let T := fun i ↦ (M i).prod Numbering.binary
  refine NumberLP.sumTable (fun _ ↦ Numbering.binary)
    (fun i ↦ (M i).sum ((M i).prod (T i))) a r ?_
  refine NumberLP.sumTable M (fun i ↦ (M i).prod (T i))
    (fun i j ↦ a i (.inr j)) p ?_
  refine NumberLP.prodTable M T (fun i j ↦ a i (.inr (.inr j)))
    (hm.mul (Run.const E 2)) ?_
  have table : SP E (fun i ↦ .vec (m i) fun j ↦ (T i).table fun k ↦
      a i (.inr (.inr (j,k)))) := by
    refine hm.vec fun D h j ↦ ?_
    exact NumberLP.prodTable (E := D) (fun i ↦ M i.1) (fun _ ↦ Numbering.binary)
      (fun i k ↦ a i.1 (.inr (.inr (i.2,k)))) (Run.const D 2) ((t.pull h).get j)
  exact table

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
