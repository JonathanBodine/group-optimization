import GeneralDeltaChallenges.PortCutLocal
import GeneralDeltaIP.PerimeterWindow.Results

/-! # Which sites remain active after clearing the exceptional paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

private theorem old (keeps : Keeps T T' q t (.inl o)) {j : H × Bool}
    (act : used D T' t j o P) : Active D T q j.1 P := by
  obtain ⟨v,ne,own,hit⟩ := act
  exact ⟨v,own,keeps.2.2 j v ne hit⟩

private theorem away {j : H × Bool} (ne : P ≠ o) (act : Active D T' t j P) :
    used D T' t j o P := by
  obtain ⟨v,own,hit⟩ := act
  refine ⟨v,?_,own,hit⟩
  rintro rfl
  exact ne own.symm

theorem preserve : Preserve := by
  intro F H r k D T T' q t B X o part corner win clear keeps split
  constructor
  · refine ⟨keeps.1,?_⟩
    rintro j ⟨A,inA,outA,actA⟩ P Q outP outQ actP actQ
    simp only [Set.mem_insert_iff,not_or] at outA outP outQ
    exact part.2 j.1 ⟨A,inA,outA.2,old keeps (away outA.1 actA)⟩
      P Q outP.2 outQ.2 (old keeps (away outP.1 actP)) (old keeps (away outQ.1 actQ))
  rintro j ⟨A,inA,actA⟩ P Q actP actQ
  have hit := away (o := o) (show A ≠ o from fun he ↦ corner.2.2 (he ▸ win inA)) actA
  have left : j.2 = true := by
    obtain ⟨v,ne,rfl,mv⟩ := hit
    exact (split j v ne mv).1 inA
  have off (Z) (act : used D T' t j o Z) : Z ∉ B := by
    obtain ⟨v,ne,rfl,mv⟩ := act
    intro h
    have right := (split j v ne mv).2 h
    simp [left] at right
  exact part.2 j.1 ⟨A,inWindow r (win inA),Set.disjoint_left.mp clear inA,old keeps hit⟩
    P Q (off P actP) (off Q actQ) (old keeps actP) (old keeps actQ)

end GroupOptimization.GeneralDeltaIP.PortCut
