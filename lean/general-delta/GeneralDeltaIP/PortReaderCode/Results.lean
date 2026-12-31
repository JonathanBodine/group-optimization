import GeneralDeltaIP.PortReaderCode.Solve
import GeneralDeltaIP.PortReaderCode.Targets
import GeneralDeltaIP.PortAlterCode.Results

namespace GroupOptimization.GeneralDeltaIP.PortChart

open GroupSFM GroupSFM.Machine PortMap ReadersProof
open scoped Classical

private theorem targetCode {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {a : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (r i + 2)}
    (v : SP E (fun i ↦ .integerVector (a i))) (rows : SP E (fun i ↦ .idx (r i + 2)))
    (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .integerVector (target (a i) (j i))) := by
  have zero : SP E (fun i ↦ .bit (decide (a i = 0))) := by
    refine (v.len.all (R := fun i p ↦ a i p = 0) ?_).iff (fun i ↦ funext_iff.symm)
    intro F l k
    exact (((v.pull l).entry k).eqQ (Run.zeroQ F)).iff (fun i ↦ by simp)
  refine rows.vector fun F l k ↦ ?_
  have one := (k.eqFin (key.pull l)).ite (Run.oneQ F) (Run.zeroQ F)
  refine ((zero.pull l).ite (Run.zeroQ F) one).congr fun i ↦ ?_
  by_cases h : a i.1 = 0 <;> simp [target,h,Pi.single_apply,apply_ite Value.rat]

theorem readers : Readers := by
  intro Ω E n r A data proper
  have mat := matCode (A := A) data
  have size := data.snd.fst.len
  have left := targetCode (r := r) (a := fun i ↦ (A i).a) (j := fun _ ↦ 0)
    data.snd.fst mat.len (Run.zero E)
  have right := targetCode (r := r) (a := fun i ↦ (A i).b) (j := fun _ ↦ Fin.succ 0)
    data.snd.snd mat.len (Run.one E)
  choose x y h using fun i ↦ reader (proper i).1 (proper i).2
  have witness (i) : good (A i) (x i) (y i) := h i
  have signed (i) := ReadersProof.tu (proper i)
  obtain ⟨u,codeU,hu⟩ := solve (H := fun i ↦ (A i).mat)
    (b := fun i ↦ target (A i).a 0) size mat left signed
    (fun i ↦ ⟨x i, (goals (witness i)).1⟩)
  obtain ⟨v,codeV,hv⟩ := solve (H := fun i ↦ (A i).mat)
    (b := fun i ↦ target (A i).b (Fin.succ 0)) size mat right signed
    (fun i ↦ ⟨y i, (goals (witness i)).2⟩)
  exact ⟨u,v,codeU,codeV,fun i ↦ ReadersProof.rebuild (witness i) (hu i) (hv i)⟩

end GroupOptimization.GeneralDeltaIP.PortChart
