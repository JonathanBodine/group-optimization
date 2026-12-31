import GeneralDeltaIP.SwitchIndependent.Results
import GeneralDeltaIP.SwitchExpose.Results
import GeneralDeltaIP.TablePivots.Results
import GeneralDeltaIP.TableWitnesses.Results

/-! # Two sets of independent vertex columns after pinning -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
variable {F : Type} {a z : E → V} {T : Relations.Rel F V} {H : Set (F ⊕ V)}
    {piv : I → F} {f : TableEdit.Chart I (F ⊕ V)}

open PotentialTable TableEdit TableCut

theorem readBasis : ReadBasis := by
  intro F V E _ _ _ a z T X Y H m faith even showPins
  have faithful : Faithful (Block.center T H) :=
    fun _ hx _ hy eq ↦ faith hx.1 hy.1 eq
  obtain ⟨I,inst,piv,f,inj,id,eq⟩ := pivots _ faithful
  have chart : charted T H piv f := ⟨showPins.1,inj,id,eq⟩
  obtain ⟨card,ind⟩ := rowsIndependent _ _ _ _ chart
  obtain ⟨num,left,right⟩ := TableCut.kernel _ _ _ _ _ _ showPins
  exact ⟨I,inst,rows f,card.trans num,freeRows T H piv f chart even,
    expose _ _ _ _ _ _ chart,ind X left,ind Y right⟩

end GroupOptimization.GeneralDeltaIP.Switch
