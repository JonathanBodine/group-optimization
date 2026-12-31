import GeneralDeltaIP.ExchangeCount.Results
import GeneralDeltaIP.ExchangePosition.Results
import GeneralDeltaIP.ExchangeTrial.Results
import GeneralDeltaIP.DetourWall.Results
import GeneralDeltaIP.PerimeterMetric.Results

/-! # Uniform control on a path of arbitrary length -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open Tracks Wall Perimeter PortCut

variable {r : ℕ} {D : Link r → ℕ} {l : Link r} {P Q : Site r}

open Switch PotentialTable

variable {T : Relations.Rel F (Mark D)} {Y X : Set (Site r)} {A : Set (Mark D)}

theorem windowTest : PathExchange.InWindow := by
  intro d p b
  obtain ⟨h,k,bound⟩ := pathCount d p b
  refine ⟨Fintype.card (Shade (radius h)) * (k+1),?_⟩
  intro F _ r D L T tall hyp faith ev dist X l middle loff hoff
  have proper := colors r (radius h)
  refine colorTrials T (owner D) X (internalMarks D l) (far (radius h)) (shade (radius h))
    (k+1) faith (fun P _ near ↦ proper.unique (proper.self P) near) ?_
  intro A sub apart tr
  by_cases small : A.ncard ≤ 1
  · omega
  obtain ⟨S,eq,hl,hr,moves⟩ := reposition r h D l A (by
    intro v hv
    have mem : owner D v ∈ X := sub hv
    exact ⟨middle mem,fun e ↦ loff (e ▸ mem),fun e ↦ hoff (e ▸ mem)⟩) apart (by omega)
  rw [← eq] at tr ⊢
  exact le_trans Set.ncard_image_le (Nat.le_succ_of_le
    (bound (lo r) (hi r) D l L T S hyp.1 hyp.2.1 hyp.2.2
      (wallBypass r l tall) (wallBalance r D l T tall ev) dist hl hr moves tr))

end GroupOptimization.GeneralDeltaIP.PathExchange
