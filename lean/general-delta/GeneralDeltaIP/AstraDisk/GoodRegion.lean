import GeneralDeltaIP.AstraDisk.PivotTags

/-! # Window locality suffices for regularity tests inside the selected square -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Cap Saturation Replication
open Subdivision Tracks Wall Perimeter PortCut PotentialTable TableRegion TableEdit
open scoped Classical

namespace Patch

variable {F H I V : Type} {r x y n t k h b a : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Tracks.Mark D)} {q : F → H} {z : F → H × Bool}
    {B C X : Set (Site r)} {o : Site r}

lemma old (keeps : Keeps T T' q z (.inl o)) {j : H × Bool}
    (act : used D T' z j o P) : Active D T q j.1 P := by
  obtain ⟨v,ne,own,hit⟩ := act
  exact ⟨v,own,keeps.2.2 j v ne hit⟩

lemma away {j : H × Bool} (ne : P ≠ o) (act : Active D T' z j P) :
    used D T' z j o P := by
  obtain ⟨v,own,hit⟩ := act
  refine ⟨v,?_,own,hit⟩
  rintro rfl
  exact ne own.symm

lemma patch (part : Local D T q B a) (corner : remote o) (win : X ⊆ window r)
    (clear : Disjoint X B) (keeps : Keeps T T' q z (.inl o))
    (split : Separates T' z (owner D) X (owner D ⁻¹' B) (.inl o)) :
    PortCut.Patch D T' z X o a := by
  rintro j ⟨A,inA,actA⟩ P Q actP actQ
  have hit := away (o := o) (show A ≠ o from fun he ↦ corner.2.2 (he ▸ win inA)) actA
  have left : j.2 = true := by
    obtain ⟨v,ne,rfl,mv⟩ := hit
    exact (split j v ne mv).1 inA
  have off (Z) (act : used D T' z j o Z) : Z ∉ B := by
    obtain ⟨v,ne,rfl,mv⟩ := act
    intro h
    have right := (split j v ne mv).2 h
    simp [left] at right
  exact part.2 j.1 ⟨A,win inA,Set.disjoint_left.mp clear inA,old keeps hit⟩
    P Q (off P actP) (off Q actQ) (old keeps actP) (old keeps actQ)

lemma good (k : Faithful T') (ev : EvenMarks T') (supp : Supports T' z)
    (remote' : remote o) (pos : 1 ≤ n) (size : room r x y n)
    (win : square r x y n ⊆ window r) (act : PortCut.Patch D T' z (square r x y n) o a) :
    Good D T' z (square r x y n)ᶜ o a x y n := by
  refine ⟨k,ev,⟨supp,?_⟩,remote',pos,size,win,disjoint_compl_right,act⟩
  rintro j ⟨A,_,off,h⟩ P Q hp hq u v
  have ne (W) (hw : W ∉ (square r x y n)ᶜ) : W ≠ o :=
    fun eq ↦ remote'.2.2 (eq ▸ win (Set.notMem_compl_iff.mp hw))
  exact act j ⟨A,Set.notMem_compl_iff.mp off,h⟩ P Q (away (ne P hp) u) (away (ne Q hq) v)

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
