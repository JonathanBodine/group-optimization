import GeneralDeltaChallenges.JumpShortcut
import GeneralDeltaIP.JumpDistance.Shortest
import GeneralDeltaIP.JumpUniform.Results

/-! # A short induced path gives a forbidden parallel family -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem longPath_of_restore (takeThirds : Thirds) (simpPath : SimpleSubpath)
    (retry : Restore) : LongPath := by
  intro R C S T K n k m d t A L p x z b B iz ix same visits prog steps cleanP small large size
  obtain ⟨l,u,v,first,last,line⟩ :=
    shortest (arc B) _ _ (reach (arc B) id id steps)
  by_cases len : d ≤ l
  · exact pathPrefix A B z x iz ix same u v line len size
  change u 0 = 0 at first
  change u (Fin.last l) = Fin.last (m+1) at last
  cases l with
  | zero =>
    have bad : (0 : Fin (m+2)) = Fin.last (m+1) := first.symm.trans last
    have eq : 0 = m+1 := congrArg Fin.val bad
    omega
  | succ l =>
    obtain ⟨W⟩ := takeThirds k (count d) large
    have ch : chain (arc B) u v := fun i ↦
      ⟨(line.2.2 _ _).mpr (Or.inl rfl),(line.2.2 _ _).mpr (Or.inr rfl)⟩
    have fam := retry L p x z b B ix same visits prog u v ch first last W
    have loop := simpPath p u cleanP line.1 first last
    have tooFew := small (m := l) (by omega) _ _ _ loop fam
    unfold count at tooFew
    omega

theorem boundedFamily_of_path (long : LongPath) : BoundedFamily := by
  intro h d t m
  let s := 3 * count d + t
  have size : 3 ≤ s := by unfold s count; omega
  obtain ⟨r,extract⟩ := uniformVisits h m s size
  refine ⟨r,?_⟩
  intro R C S T K _ _ n k A L p x b good hs ht htight loop fam inside small none
  by_contra! many
  obtain ⟨q,z,B,iz,iq,same,vz,prog,ch⟩ :=
    extract L p x b good hs ht htight loop fam inside many.le
  exact none (long L p q z b B iz iq same vz prog ch loop small (Nat.le_add_right _ _)
    (Nat.le_add_left _ _))

end GroupOptimization.GeneralDeltaIP.Jump
