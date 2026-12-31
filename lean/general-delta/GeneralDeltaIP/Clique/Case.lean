import GeneralDeltaChallenges.Clique
import GeneralDeltaIP.Pair.Cells
import GeneralDeltaIP.Pair.Balance
import GeneralDeltaIP.Minimum.Family

/-! # A balanced join from a large clique

For the comparison with the dual space it suffices to use a single
cut. Both shores are large because they contain many marked positions.
-/

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation Triangular

theorem Pair.Model.split {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {b l n q : ℕ} (h : Pair.Model U b l n) (hl : 3 * l ≤ n) (hq : 3 * q < n) :
    ∃ J S, distance (dual U) J ≤ b ∧ Pair.Join J S ∧
      q < Nat.card S ∧ q < Nat.card ↥(Sᶜ : Set ι) := by
  obtain ⟨C,V,iC,iV,tag,A,W,f,Q,_,hd,he,hc,hm,hn⟩ := h
  obtain ⟨T,hx,hy⟩ := Pair.balance tag Q l hm (hl.trans hn)
  refine ⟨dual W,tag ⁻¹' T,by rwa [distance_dual],by rw [he]; exact hc.join T,?_,?_⟩
  · have := Nat.card_mono (Set.toFinite (tag ⁻¹' T))
      (Set.inter_subset_right (s := Q) (t := tag ⁻¹' T))
    omega
  · have := Nat.card_mono (Set.toFinite (tag ⁻¹' T)ᶜ)
      (Set.inter_subset_right (s := Q) (t := (tag ⁻¹' T)ᶜ))
    omega

namespace Clique

theorem largeCase : LargeCase := by
  intro covers joins D g hD hg hp
  obtain ⟨b,l,N,hcover⟩ := covers D hD
  obtain ⟨a,ha⟩ := joins (Nat.log 2 D) b g hg hp
  let q := g (2 + 2 * b)
  let n := N + 3 * l + 3 * q + 5
  refine ⟨n+1,a,by unfold n; omega,?_⟩
  intro ι i L hL hc hm
  have hmodel := hcover n (by unfold n; omega) L hL hm
  obtain ⟨J,S,hd,hj,hx,hy⟩ := hmodel.split (q := q)
    (by unfold n; omega) (by unfold n; omega)
  have ht := tau_modTwo_le_log (rho_le_iff.mp hL)
  have := ha (dual (modTwo L)) J S (by rwa [tau_dual]) hc.dual hd hj hx hy
  rwa [regularDistance_dual] at this

end Clique

end GroupOptimization.GeneralDeltaIP
