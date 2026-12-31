import GeneralDeltaIP.PortTree.Visible
import GeneralDeltaIP.BagPacking.Local

/-! # Constructing local transfer data from a signed tree -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain GroupConstrainedIP

theorem portConstruction : PortConstruction := by
  intro N h b k n e K S T E ρ J home F _ tu full lim tree extn own u
  let H : Hub S := ⟨u, home, F, J, tree.valid, own, extn.auxiliary⟩
  refine ⟨H.discard ρ, H.ports ρ, H.discard_count ρ tree tu full lim, ?_⟩
  exact {
    shape := H.shape _ rfl
    distinct := H.distinct
    apart := H.apart
    cover := H.cover
    zero := H.allow_zero ρ
    add := H.allow_add ρ
    realizes := fun _ _ h ↦ h.1
    visible := H.visible tree extn
    nontrivial := Hub.nontrivial (H := H) extn
    limit := Hub.limit (H := H) tree extn lim
  }

theorem portReduction : PortReduction := by
  intro make graph order matrix N h b k n e K S T E ρ J home F tu full lim tree extn own u
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · apply void_display
    rintro y ⟨_, _, x, hx, _⟩
    exact hx.1.2.2.2 (Subsingleton.elim _ _)
  obtain ⟨Z,D,size,valid⟩ := make S T E ρ J home F hn tu full lim tree extn own u
  refine ⟨Z, size, ?_⟩
  generalize S.display u = d at valid
  cases d with
  | graphic v G => exact Or.inl (graph D G _ valid)
  | cographic v G => exact Or.inr (Or.inr (order D G _ valid))
  | matrix r A => exact Or.inr (Or.inl (matrix D A _ valid))

end GroupOptimization.GeneralDeltaIP.Packing
