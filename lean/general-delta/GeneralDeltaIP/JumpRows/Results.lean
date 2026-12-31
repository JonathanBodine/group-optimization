import GeneralDeltaChallenges.JumpVisits

/-! # A repeated track at distinct roles occurs only at the two ends -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem overlap : Overlap := by
  intro K m p hs i j eq
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact Or.inl rfl
  · rename_i j
    exact Or.inr (Or.inr ⟨rfl,congrArg Fin.castSucc
      (hs.2 (show p j.castSucc = p ((0 : Fin (m+1)).castSucc) from eq.symm.trans hs.1.symm))⟩)
  · rename_i i
    exact Or.inr (Or.inl ⟨congrArg Fin.castSucc
      (hs.2 (show p i.castSucc = p ((0 : Fin (m+1)).castSucc) from eq.trans hs.1.symm)),rfl⟩)
  · exact Or.inl (congrArg Fin.castSucc (hs.2 eq))

theorem distinctRows : DistinctRows := by
  intro R C S T K n k m A L p x z b hp vz
  refine ⟨?_,fun i _ _ e ↦ vz.ordered i (congrArg L.pos e)⟩
  intro u i j eq
  have diff : z u 0 ≠ z u (Fin.last (m+1)) := by
    have lt := vz.apart u u
    intro e
    unfold loc at lt
    rw [e] at lt
    split at lt <;> exact lt_irrefl _ lt
  have same := (vz.atRole u i).symm.trans ((congrArg L.place eq).trans (vz.atRole u j))
  rcases overlap p hp i j same with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · exact (diff eq).elim
  · exact (diff eq.symm).elim

end GroupOptimization.GeneralDeltaIP.Jump
