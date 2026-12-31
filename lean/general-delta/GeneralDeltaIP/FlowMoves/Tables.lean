import GeneralDeltaIP.FlowMoves.Pack
import GeneralDeltaIP.FlowMoves.Circulation
import GeneralDeltaIP.NumberLP.Tables

/-! # Reading and writing the two copies in row-major order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {E : Env Ω} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))}
    {c x z : ∀ i, Fin (m i) → ℤ}
open Stable NumberLP

variable {d : ∀ i, Fin (n i) → ℤ}

theorem edgeTable (a : ∀ i, Edge (n i) (m i) → Value)
    (len : SP E (fun i ↦ .idx (m i)))
    (one : SP E (fun i ↦ .vec (m i) fun j ↦ a i (.inl j)))
    (two : SP E (fun i ↦ .vec (m i) fun j ↦ a i (.inr (.inl j))))
    (extra : SP E (fun i ↦ .vec (n i) fun j ↦ .vec (m i) fun k ↦ a i (.inr (.inr (j,k))))) :
    SP E (fun i ↦ (edges (n i) (m i)).table (a i)) := by
  let M := fun i ↦ Numbering.fin (m i)
  let N := fun i ↦ Numbering.fin (n i)
  refine sumTable M (fun i ↦ (M i).sum ((N i).prod (M i))) a one ?_
  refine sumTable M (fun i ↦ (N i).prod (M i)) (fun i j ↦ a i (.inr j)) two ?_
  exact prodTable N M (fun i u ↦ a i (.inr (.inr u))) len extra

theorem vertexTable (a : ∀ i, Vertex (n i) → Value)
    (one : SP E (fun i ↦ .vec (n i) fun j ↦ a i (.inl j)))
    (two : SP E (fun i ↦ .vec (n i) fun j ↦ a i (.inr j))) :
    SP E (fun i ↦ (vertices (n i)).table (a i)) :=
  sumTable (fun i ↦ Numbering.fin (n i)) (fun i ↦ Numbering.fin (n i)) a one two

theorem feeCode (h : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .rat (fee (c i))) := by
  have a : SP E (fun i ↦ .rats (fun j ↦ |(c i j : ℚ)|)) :=
    h.len.vector fun _ l j ↦ ((h.pull l).entry j).absQ
  have b := a.sumQArray
  exact ((b.addQ b).addQ (Run.oneQ E)).congr fun _ ↦ by simp [fee,Gain.norm,two_mul]

theorem weightsCode (hd : SP E (fun i ↦ .integerVector (d i)))
    (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .integerVector (pack (weights (d i) (c i)))) := by
  refine edgeTable (fun i j ↦ .rat (weights (d i) (c i) j)) hc.len hc ?_ ?_
  · refine hc.len.vec fun D _ _ ↦ ?_
    exact (Run.zeroQ D).congr fun _ ↦ by simp [weights]
  refine hd.len.vec fun _ l j ↦ (hc.len.pull l).vec fun _ r k ↦ ?_
  have test := k.castQ.ltQ (((hd.pull l).entry j).absQ.pull r)
  have a := (feeCode hc).pull (r.trans l)
  refine (test.ite a.negQ a).congr fun i ↦ ?_
  by_cases h : (i.2.val : ℤ) < |d i.1.1 i.1.2|
  · have ht : (i.2.val : ℚ) < |(d i.1.1 i.1.2 : ℚ)| := by exact_mod_cast h
    simp [ht,weights,toll,h]
  have ht : ¬ (i.2.val : ℚ) < |(d i.1.1 i.1.2 : ℚ)| := by exact_mod_cast h
  simp [ht,weights,toll,h]

theorem firstCode {y : ∀ i, Fin (edges (n i) (m i)).n → ℤ}
    (len : SP E (fun i ↦ .idx (m i))) (h : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (first (unpack (n := n i) (m := m i) (y i)))) := by
  refine len.vector fun _ l j ↦ ?_
  exact (h.pull l).entry (j := fun i : Steps m ↦
    (edges (n i.1) (m i.1)).e.symm (.inl i.2)) j

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Moves
