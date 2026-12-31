import GeneralDeltaChallenges.RecoverGraph
import GeneralDeltaIP.PathGraphic.Results
import GeneralDeltaIP.Cost.Basic

/-! # Zero error in the recovery problem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V : Submodule (ZMod 2) (Fin n → ZMod 2)}

theorem near_zero : near U 0 ↔ IsGraphic U := by
  constructor
  · rintro ⟨V,h,le⟩
    have eq := Nat.eq_zero_of_le_zero ((Binary.distance_le_codimSum U V).trans le)
    rwa [(Binary.distance_eq_zero_iff U V).mp eq]
  exact fun h ↦ ⟨_,h,(Binary.codimSum_self U).le⟩

theorem of_graphicAnswer {y : Value} (h : graphicAnswer A y) : output (space A) 0 0 y := by
  rcases h with ⟨bad,eq⟩ | ⟨a,c,eq,rfl⟩
  · exact Or.inl ⟨mt near_zero.mp bad,eq⟩
  exact Or.inr ⟨_,a,c,by rw [eq,Binary.codimSum_self],rfl⟩

theorem exactRecovery : Exact := by
  obtain ⟨q,d,e,run⟩ := graphic
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨t,v,h,s,time,bits,ok⟩ := run A
  exact ⟨t,v,h,s,time,bits,of_graphicAnswer ok⟩

end GroupOptimization.GeneralDeltaIP.RecoverGraph
