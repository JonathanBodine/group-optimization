import GeneralDeltaChallenges.TrackNetRecord
import GeneralDeltaIP.TrackNetOrder.Results
import GeneralDeltaIP.LinearWidth.Order

/-! # Recording the comparisons visible at the vertices of a cover -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Binary Function Finset
open scoped Classical

theorem record : Record := by
  intro R C S T K _ _ n b A L H small
  let code (x : R) : Node K C n → Bool × Bool × ZMod 2 :=
    Sum.elim (fun p ↦ (decide (p.2 ≤ L.pos x), decide (L.pos x ≤ p.2), 0))
      (fun c ↦ (false, false, A.entry x c))
  let z (x : R) : K × (↥H → Bool × Bool × ZMod 2) :=
    (L.place x, fun h ↦ code x h)
  refine ⟨_, inferInstance, z, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, ZMod.card, ← Nat.card_eq_fintype_card (α := ↥H), Nat.card_coe_set_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 8) small)
  intro x y eq
  have same (u : Node K C n) (hu : u ∈ H) : code x u = code y u :=
    congrFun (congrArg Prod.snd eq) ⟨u,hu⟩
  refine ⟨congrArg Prod.fst eq, ?_, ?_⟩
  · intro i hi
    simpa [code, point] using same _ hi
  · intro c hc
    simpa [code] using same _ hc

theorem coverCut_of_patterns (read : ReadPatterns) (cuts : PatternCut) : CoverCut := by
  intro R C S T K _ _ _ n b A L X H cover small
  obtain ⟨I, _, z, bound, alike⟩ := record L H small
  have other : covers (net L Set.univ) Xᶜ H := by
    intro u hu v hv edge
    exact (cover v (not_not.mp hv) u hu ((basic L).2.2.1 _ _ _ edge)).symm
  exact (cuts A _ z (read L X H z cover alike) (read L Xᶜ H z other alike)).trans
    (Nat.mul_le_mul_left 2 bound)

theorem layoutWidth_of_cut (cut : CoverCut) : LayoutWidth := by
  intro R C S T K _ _ _ n b A L g layout
  let f (x : R ⊕ C) : Fin (univ.sup g + 1) :=
    ⟨g (node L x), Nat.lt_succ_of_le (le_sup (f := g) (mem_univ _))⟩
  have inj : Injective f := by
    intro x y eq
    exact (basic L).1 (layout.1 (congrArg Fin.val eq))
  obtain ⟨e, ordered⟩ := exists_prefix_order f inj
  refine (linearWidth_le_iff _).mpr ⟨e, fun k ↦ ?_⟩
  obtain ⟨t, ht⟩ := ordered k
  obtain ⟨H, small, cover⟩ := layout.2 t
  rw [show {x | (e x).val < k} = node L ⁻¹' {u | g u < t} from Set.ext ht]
  exact cut L _ H cover small

end GroupOptimization.GeneralDeltaIP.TrackNet
