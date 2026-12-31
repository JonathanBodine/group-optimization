import GeneralDeltaIP.PanelSites.Assigned
import GeneralDeltaIP.ShorePrivate.Results
import GeneralDeltaIP.ReadingLabels.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {Ω : Type} {E : Env Ω} {src : Ω → Value}
    {m a : Ω → ℕ} {U : ∀ i, Farm (a i) (m i)}
    {π : ∀ i j, Fin ((U i).N j) → Fin (m i)}
    {x : ∀ i, (U i).Word} {L : ∀ i, Labelling.{0} (m i)}

theorem Farm.recoverCode (keys : SP E (fun i ↦ (U i).indices (π i)))
    (data : SP E (fun i ↦ (U i).encode (x i))) :
    SP E (fun i ↦ .integerVector ((U i).recover (π i) (x i))) := by
  refine keys.len.vector fun _ l j ↦ ?_
  simp only [Farm.recover, Int.cast_sum]
  refine (keys.len.pull l).sumQ fun _ h i ↦ ?_
  have row := (keys.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have word := (data.pull (h.trans l)).get (i := fun i ↦ i.2) i
  refine row.len.sumQ fun G e k ↦ ?_
  have index := (row.pull e).get (i := fun i ↦ i.2) k
  have same := index.eqFin (j.pull (e.trans h))
  refine (same.ite ((word.pull e).entry k) (Run.zeroQ G)).congr fun i ↦ ?_
  simp [apply_ite Value.rat]

theorem Farm.recoverBits (seed : BitData src (fun _ ↦ Seed.seed true))
    (keys : BitData src (fun i ↦ (U i).indices (π i)))
    (data : BitData src (fun i ↦ (U i).encode (x i))) :
    BitData src (fun i ↦ .integerVector ((U i).recover (π i) (x i))) :=
  bitData_iff.mpr (Binary.map (bitData_iff.mp seed)
    ((bitData_iff.mp keys).pair (bitData_iff.mp data)) fun _ h ↦
      Farm.recoverCode (U := U) (π := π) (x := x) h.fst h.snd)

theorem Farm.labelsCode (keys : SP E (fun i ↦ (U i).indices (π i)))
    (lab : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ .vec (m i) fun j ↦ .labels (L i).e ((U i).parts (π i) (L i).γ j)) := by
  refine keys.len.vec fun _ l j ↦ ?_
  have row := (keys.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vec fun _ h k ↦ ?_
  have index := (row.pull h).get (i := fun i ↦ i.2) k
  exact (lab.snd.fst.pull (h.trans l)).get (i := fun i ↦ π i.1.1 i.1.2 i.2) index

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
