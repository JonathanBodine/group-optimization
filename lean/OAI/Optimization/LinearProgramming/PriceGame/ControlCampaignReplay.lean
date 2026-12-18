import OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignNative

/-! # Dispatching from an ordinary reply tape using only the concrete program counter -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Driver

theorem source_observe_short {N : ℕ} {α : Type*} {p : Computation N α} {tr a}
    (e : Trial.Emits p tr a) (k : ℕ) (hk : k < tr.length) :
    (observe p ((tr.take k).map Prod.snd)).map id packQuery = .inr tr[k].1 := by
  induction e generalizing k with
  | pure => simp at hk
  | ask b _ ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (by simpa using hk)

/-- Any finite answer tape lies on a complete branch, including a tape with a
suffix after termination or with too few answers to finish. -/
theorem fits_source {N : ℕ} {α : Type*} (p : Computation N α) (bits : List Bool) :
    ∃ tr a, Trial.Emits p tr a ∧ ((∃ tail, bits = tr.map Prod.snd ++ tail) ∨
      ∃ k, k < tr.length ∧ bits = (tr.take k).map Prod.snd) := by
  induction p generalizing bits with
  | pure a => exact ⟨[],a,.pure a,Or.inl ⟨bits,rfl⟩⟩
  | ask q next ih =>
    cases bits with
    | nil =>
      obtain ⟨tr,a,emit,_⟩ := ih false []
      exact ⟨(packQuery q,false)::tr,a,.ask false emit,Or.inr ⟨0, by simp, rfl⟩⟩
    | cons b bs =>
      obtain ⟨tr,a,emit,⟨tail,h⟩ | ⟨k,hk,h⟩⟩ := ih b bs
      · exact ⟨(packQuery q,b)::tr,a,.ask b emit,Or.inl ⟨tail,by simp [h]⟩⟩
      · exact ⟨(packQuery q,b)::tr,a,.ask b emit,Or.inr ⟨k+1, by simpa using hk, by simp [h]⟩⟩

end Driver
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
