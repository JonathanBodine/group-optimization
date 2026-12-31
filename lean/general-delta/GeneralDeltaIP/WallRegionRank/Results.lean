import GeneralDeltaChallenges.WallRegionRank
import GeneralDeltaIP.Binary.CutOrder

/-! # Testing a shore with a bounded number of pinned potential coordinates -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Relations Binary Module PartialDevice
open scoped Classical

theorem signals : Signals := by
  intro E J _ U g units
  choose x mem one zero using units
  apply top_unique
  intro y _
  refine ⟨∑ j, y j • x j,U.sum_mem fun j _ ↦ U.smul_mem _ (mem j),?_⟩
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [Fintype.sum_eq_single i,one,mul_one]
  exact fun j ne ↦ by rw [zero j i (Ne.symm ne),mul_zero]

private theorem restricted_rank {F I J : Type} [Fintype F] [Fintype I]
    (Y : Space F) (p : Bits F →ₗ[ZMod 2] Bits I) (q : Bits F →ₗ[ZMod 2] Bits J)
    (vanish : ∀ x ∈ Y, p x = 0 → q x = 0) :
    finrank (ZMod 2) (Y.map q) ≤ Nat.card I := by
  have sub : Y ⊓ LinearMap.ker p ≤ Y ⊓ LinearMap.ker q :=
    fun x hx ↦ ⟨hx.1,LinearMap.mem_ker.mpr (vanish x hx.1 (LinearMap.mem_ker.mp hx.2))⟩
  have bound := Submodule.finrank_mono sub
  have left := finrank_map_add_finrank_inf_ker Y p
  have right := finrank_map_add_finrank_inf_ker Y q
  have size := (Y.map p).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at size
  omega

theorem readRank : ReadRank := by
  intro F E I J _ _ _ _ U f S p g mask full vanish
  let h := g.comp (embed S)
  have read (x : Bits E) : h (restrictCoords (ZMod 2) S x) = g x := by
    have eq : embed S (restrictCoords (ZMod 2) S x) = S.indicator x := by
      funext i
      by_cases hi : i ∈ S <;> simp [embed,Set.indicator,hi]
    exact (congrArg g eq).trans (mask x)
  have onto : (project (U.map f) S).map h = ⊤ := by
    rw [project,← Submodule.map_comp,show h.comp (restrictCoords (ZMod 2) S) = g from
      LinearMap.ext read]
    exact full
  let Y := U ⊓ LinearMap.ker ((restrictCoords (ZMod 2) Sᶜ).comp f)
  have rank : finrank (ZMod 2) (Y.map (g.comp f)) ≤ Nat.card I := by
    apply restricted_rank Y p
    rintro x ⟨hx,zero⟩
    exact vanish x hx fun i hi ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨i,hi⟩
  have sub : (sectionSpace (U.map f) S).map h ≤ Y.map (g.comp f) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩ := mem_sectionSpace.mp hv
    exact ⟨x,⟨hx,LinearMap.mem_ker.mpr zero⟩,(read _).symm⟩
  have bound := (Submodule.finrank_mono sub).trans rank
  have loss := distance_map_le (sectionSpace (U.map f) S) (project (U.map f) S) h
  rw [onto,distance_of_le le_top,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,
    ← cutOrder_eq_distance] at loss
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
