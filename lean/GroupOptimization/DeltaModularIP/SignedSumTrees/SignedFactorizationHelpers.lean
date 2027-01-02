import GroupOptimization.DeltaModularIP.SignedSumTrees.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section FactorProof

open Set
open SignedSums (factorLabels RepresentsAll FullRowRankTU LabelledSum BinaryGluing KernelGluing)
open scoped symmDiff
open private binaryMatrix embedded_cycles binary_eq_of_ne_zero_iff commonLabels shared_labels
  fresh_mem_support old_mem_support labelledSupport shoreVector support_symmDiff support_traces
  from GroupOptimization.TU.SignedFactorization

open private rank_le_card from GroupOptimization.TU.TriangleUnsplitting

variable {k n s : ℕ} {X : Finset (Fin n)} {M : Matroid (Fin n)}
  {A : Matrix (Fin k) (Fin n) ℤ}

open private asRows factorRows grids_two grids_three blocks twoGrids threeGrids
  fast_twoGrids fast_threeGrids fast_blocks qval from GroupOptimization.TU.SignedFactorization

open Seed.Euclidean (rational_sized)

variable {Ω : Type} {N : Ω → ℕ} {x y z : Ω → Value} {a b : Ω → ℕ}

section BitProgram

open GroupSFM.Machine.Tape Turing.MultiTapeTM
open private graphRealization_aux_ofFn graphRealization_aux_flatten from
  GroupOptimization.GroupConstrainedIP.Lemmas.SignedDecomposition

open private packet_mask map_range source_entry dataBits rowWord tableWord maskBit prefixWord
  from GroupOptimization.TU.SignedFactorization

variable {E : Env Ω}

theorem signedFactorization_aux_machine {α β : Type} {f : α → β}
    {e : α ↪ List Bool} {g : β ↪ List Bool} {u : Ω → α}
    (hf : ComputableTidilyInPolyTime f e g) (h : Seed.SP E (fun i ↦ bits (e (u i)))) :
    Seed.SP E (fun i ↦ bits (g (f (u i)))) := by
  obtain ⟨t,s,ht,_,hM⟩ := hf
  obtain ⟨c,d,hb⟩ := ht.exists_le
  obtain ⟨B,hB⟩ := TreePaths.bitMachine_of_computable hM.computableInTimeAndSpace
  refine Seed.Run.graphRealization_aux_bitMachineReturns B h
    ((Seed.Run.const E c).mul ((h.len.add (Seed.Run.one E)).graphRealization_aux_powIndex d)) ?_
  intro i
  obtain ⟨steps,bound,ret⟩ := hB (u i)
  exact ⟨steps,bound.trans (hb _),ret⟩

theorem signedFactorization_aux_parse {α : Type} {enc : α ↪ List Bool}
    {l : Ω → List α} (h : Seed.SP E (fun u ↦ bits (encList enc (l u)))) :
    Seed.SP E (fun u ↦ .list (fun a ↦ bits (enc a)) (l u)) := by
  refine h.graphRealization_aux_bitFields.congr fun u ↦ ?_
  have fields' (L : List α) : fields (encList enc L) = L.map enc := by
    induction L with
    | nil => rfl
    | cons a l ih => rw [encList_cons,fields_frame,ih,List.map_cons]
  rw [fields',packets,Value.list_map]

theorem signedFactorization_aux_unary {m : Ω → ℕ} (h : Seed.SP E (fun u ↦ .idx (m u))) :
    Seed.SP E (fun u ↦ bits (encUnary (m u))) := by
  refine (h.vec (x := fun _ _ ↦ .bit true) fun D _ _ ↦ Seed.Run.yes D).congr fun u ↦ ?_
  apply Value.vec_eq (by simp)
  intro i j _
  have hj : j.val < (List.replicate (m u) true).length := j.isLt
  change Value.bit true = Value.bit ((List.replicate (m u) true)[j.val]'hj)
  rw [List.getElem_replicate]

theorem signedFactorization_aux_listEnc {v : Ω → List Bool}
    (h : Seed.SP E (fun u ↦ bits (v u))) :
    Seed.SP E (fun u ↦ bits (encList encBool (v u))) :=
  signedFactorization_aux_machine (u := v) ComputableTidilyInPolyTime.bitsToList h

end BitProgram
end FactorProof
end GroupOptimization.DeltaModularIP
end
