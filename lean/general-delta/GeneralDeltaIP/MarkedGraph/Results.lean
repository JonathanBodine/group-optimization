import GeneralDeltaChallenges.MarkedGraph
import GroupOptimization.GroupConstrainedIP.ConfiningPackingGains
import GroupOptimization.Corollaries.ErdosPosa

/-!
# Hitting all nonzero second gains

Paper II's exact subgroup conclusion makes the surviving gains closed
under multiplication by the order of the first group. That order kills
the first component and is a unit modulo the marking prime.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GainGraphs PackingTransversals

variable {p : ℕ} {G V E : Type} [AddCommGroup G]
    {D : GainMultidigraph V E (G × ZMod p)}

/-- Exactness of the surviving subgroup makes each multiple a packing
gain of the original graph. -/
private theorem surviving_zero [Fintype G] (cop : p.Coprime (Fintype.card G))
    (null : ∀ P : CyclePacking D, P.totalGain.1 = 0 → P.totalGain.2 = 0)
    {X : Finset V} {L : AddSubgroup (G × ZMod p)}
    (eq : packingGains (D.deleteVerts X) = L) {z : G × ZMod p}
    (hz : z ∈ packingGains (D.deleteVerts X)) : z.2 = 0 := by
  have sub : packingGains (D.deleteVerts X) ⊆ packingGains D :=
    spectrum_subset_of_embedding (D := D.deleteVerts X) (D' := D)
      Subtype.val Subtype.val_injective Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [eq] at hz sub
  obtain ⟨P, hP⟩ := sub (L.nsmul_mem hz (Fintype.card G))
  have h := null P (by rw [hP, Prod.smul_fst, card_nsmul_eq_zero])
  rw [hP, Prod.smul_snd, nsmul_eq_mul] at h
  exact ((ZMod.isUnit_iff_coprime _ _).mpr cop.symm).mul_right_eq_zero.mp h

private theorem packing_hit (X : Finset V)
    (hit : ∀ C : SimpleCycle D, C.gain.2 ≠ 0 → ∃ v ∈ X, v ∈ C.verts)
    (P : CyclePacking D) (ne : P.totalGain.2 ≠ 0) :
    ∃ C ∈ P.cycles, ∃ v ∈ X, v ∈ C.verts := by
  by_contra none
  apply ne
  change AddMonoidHom.snd G (ZMod p) (P.cycles.map SimpleCycle.gain).sum = 0
  rw [map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hx
  exact by_contra fun h ↦ none ⟨C, hc, hit C h⟩

theorem markedGraph : MarkedGraph := by
  intro g p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨κ, _, _, confine⟩ := GroupConstrainedIP.confiningPackingGains.{0,0,0}
  refine ⟨κ (g * p), ?_⟩
  intro G _ _ hg cop V E _ _ D null
  have omitted : packingGains D ≠ Set.univ := by
    intro eq
    have mem : ((0, 1) : G × ZMod p) ∈ packingGains D := by rw [eq]; exact Set.mem_univ _
    obtain ⟨P, hP⟩ := mem
    exact one_ne_zero (show (1 : ZMod p) = 0 by simpa [hP] using null P (by rw [hP]))
  have low : 2 ≤ Fintype.card (G × ZMod p) := by
    rw [Fintype.card_prod, ZMod.card]
    exact hp.two_le.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have high : Fintype.card (G × ZMod p) ≤ g * p := by
    rw [Fintype.card_prod, ZMod.card]
    exact Nat.mul_le_mul_right p hg
  obtain ⟨X, L, size, _, eq⟩ :=
    confine _ (low.trans high) _ low high V E D omitted
  have hit (C : SimpleCycle D) (ne : C.gain.2 ≠ 0) : ∃ v ∈ X, v ∈ C.verts := by
    apply Finset.not_disjoint_iff.mp
    intro disj
    exact ne (surviving_zero cop null eq (avoiding_cycle_gain X C disj.symm))
  exact ⟨X, size, hit, packing_hit X hit, fun P ↦ surviving_zero cop null eq ⟨P, rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
