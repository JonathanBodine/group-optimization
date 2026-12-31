import GeneralDeltaChallenges.BorderArcs
import GeneralDeltaIP.BorderCycle.Results

/-! # A topological order of the alternating arcs in a repeated block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def arc (B : Band R C S T) : R ⊕ C → R ⊕ C → Prop
  | .inl i,.inr j => rise B i j = 1
  | .inr j,.inl i => fall B i j = 1
  | _,_ => False

private theorem rows_continue (B : Band R C S T) {D : Set (R ⊕ C)}
    (live : successors (arc B) D) : successors (step B) (Sum.inl ⁻¹' D) := by
  constructor
  · obtain ⟨i|j,start⟩ := live.1
    · exact ⟨i,start⟩
    obtain ⟨i|k,inside,edge⟩ := live.2 _ start
    · exact ⟨i,inside⟩
    exact False.elim edge
  intro i hi
  obtain ⟨l|j,inside,edge⟩ := live.2 (.inl i) hi
  · exact False.elim edge
  obtain ⟨k|l,stay,next⟩ := live.2 _ inside
  · exact ⟨k,stay,j,edge,next⟩
  exact False.elim next

theorem acyclic_of_circuit (narrow' : NarrowValid) (find : FindCircuit)
    (zero : CircuitZero) : Acyclic := by
  intro R C S T _ _ B t many good
  have leave (D : Set (R ⊕ C)) : ¬successors (arc B) D := by
    intro live
    obtain ⟨K,fin,non,p,q,f,k,one,inj,path,pos,le,period⟩ :=
      find B _ (rows_continue B live)
    have ok : valid (tile (narrow B p q) (k+k)) := narrow' B p q (k+k) t good one inj (by omega)
    exact ok (id : Fin (k+k) × K → _) (id : Fin (k+k) × K → _) injective_id injective_id
      (zero (narrow B p q) f k pos period path)
  obtain ⟨f,one,order⟩ := height (arc B) leave
  exact ⟨f,one,fun i j ↦ order (.inl i) (.inr j),fun i j ↦ order (.inr j) (.inl i)⟩

end GroupOptimization.GeneralDeltaIP.Border
