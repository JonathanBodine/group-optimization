import GeneralDeltaIP.TrackNetRoute.Basic
import GeneralDeltaIP.TrackNetDecode.Results
import GeneralDeltaIP.JumpDistance.Shortest

/-! # Every detour yields a simple itinerary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem chooseRoute : ChooseRoute := by
  intro R C S T K _ n A L U a i D out detour
  obtain ⟨x,y,F,sub,h,ex,ey⟩ := detour
  have walk := steps L U F x y (h.tied _ h.first _ h.last)
  obtain ⟨l,p,q,hp,hq,line⟩ := Jump.shortest _ _ _ walk
  cases l with
  | zero =>
    have eq : (Sum.inl false : Bool ⊕ K) = .inl true := hp.symm.trans hq
    exact (Bool.false_ne_true (Sum.inl.inj eq)).elim
  | succ m =>
    have use := decode L U a i F x y out h p q hp hq line
    have bound := Fintype.card_le_of_injective _ use.loop.2
    rw [Fintype.card_fin] at bound
    have hx := (line.2.2 0 0).mpr (.inl rfl)
    have hy := (line.2.2 (Fin.last (m+1)) (Fin.last m)).mpr (.inr rfl)
    rw [hp] at hx
    rw [hq] at hy
    exact ⟨m,bound,_,q,⟨F,sub,h.tied,use⟩,
      (show q 0 = x from hx).symm ▸ ex,(show q (Fin.last m) = y from hy).symm ▸ ey⟩

end GroupOptimization.GeneralDeltaIP.TrackNet
