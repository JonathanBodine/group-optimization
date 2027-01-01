import GeneralDeltaIP.Paper3.KpChargePlane
import GeneralDeltaIP.Paper3.KpChargeBridge
import GeneralDeltaIP.Paper3.KpChargeSpoke

/-!
# Theorem 3.14, step 3. Physical charging in one private component

A nontrivial star can carry an active word at its center. With a single
ordinary contact, two choices yield distinct charges at that contact.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M}

theorem at_star (vis : Visible X t f g R Y) (i : E) (w : Bits E)
    (sub : support w ⊆ t ⁻¹' {i}) (nt : (sees X t f R i).Nontrivial) :
    ∃ c : Choice X t f g R Y i, w ∉ privateSpace X t i → c.resp w (.inr i) = 1 := by
  have lo := Set.one_lt_ncard_iff_nontrivial.mpr nt
  have hi := vis.small i
  by_cases size : (sees X t f R i).ncard = 2
  · exact two vis size sub
  exact three vis (by omega) sub

theorem nonempty (vis : Visible X t f g R Y) (i : E) : Nonempty (Choice X t f g R Y i) := by
  by_cases nt : (sees X t f R i).Nontrivial
  · obtain ⟨c,_⟩ := at_star vis i 0 (by simp) nt
    exact ⟨c⟩
  rcases (sees X t f R i).eq_empty_or_nonempty with eq|⟨a,ha⟩
  · exact ⟨dark vis eq⟩
  exact singleton vis ha (Set.not_nontrivial_iff.mp nt)

theorem charge (vis : Visible X t f g R Y) (i : E) (w : Bits E)
    (sub : support w ⊆ t ⁻¹' {i}) (act : w ∉ privateSpace X t i)
    (u : M) (hu : u ∈ sees X t f R i) :
    if (sees X t f R i).Nontrivial then
      ∃ c : Choice X t f g R Y i, c.resp w (.inr i) = 1
    else ∃ c d : Choice X t f g R Y i, c.resp w (.inl u) ≠ d.resp w (.inl u) := by
  split
  · next nt =>
      obtain ⟨c,hit⟩ := at_star vis i w sub nt
      exact ⟨c,hit act⟩
  next small => exact shift_at vis hu (Set.not_nontrivial_iff.mp small) sub act

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
