import GeneralDeltaIP.RationalWallLocal.Results
import GeneralDeltaIP.ExchangeWindow.Results

/-! # A common display with all three localization conclusions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

theorem short : Short := by
  intro d p b _ _
  obtain ⟨k,control⟩ := PathExchange.windowTest d p b
  refine ⟨k,?_⟩
  intro r tall D F _ L T hyp faith ev dist x y n _ _ win l left right
  have sub : square r (x+n) (y+n) (2*n) ⊆ square r x y (4*n) := by
    intro P hp
    simp only [square,Set.mem_ofPred_eq] at hp ⊢
    omega
  exact control r D L T tall hyp faith ev dist _ l (sub.trans win)
    (fun h ↦ left (sub h)) (fun h ↦ right (sub h))

theorem localization : Localization := fromShort short

end GroupOptimization.GeneralDeltaIP.RationalWall
