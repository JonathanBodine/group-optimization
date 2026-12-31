import GeneralDeltaChallenges.RegularAugment
import GeneralDeltaChallenges.RegularMin
import GeneralDeltaIP.DeviceGrade.Results
import GeneralDeltaIP.WingChart.Basic
import GeneralDeltaIP.WingPattern.Results
import GeneralDeltaIP.WingExposure.Results

/-! # Regularity of boundary-marked projections

Clear private slots on the opposite shore. All marked readings then
have coordinate representatives, except for identically zero readings.
-/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary Block Wing Module
open scoped Classical

variable {n p : ℕ} {W : Space n} {S : Finset (Fin n)}

theorem least_three (h : least W S) (ho : order W S = 2) : ThreeConnected W := by
  have size := h.1.2.1
  rw [ho] at size
  constructor
  · exact size.trans (Finset.card_le_univ S)
  intro D
  by_contra! low
  have bad : small W D.toFinset := by
    rw [small,order,Set.coe_toFinset,← Set.toFinset_compl,Set.toFinset_card,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    rcases (show cutOrder W D = 0 ∨ cutOrder W D = 1 by omega) with eq | eq <;>
      rw [eq] <;> omega
  have high := h.2 _ bad
  rw [ho,order,Set.coe_toFinset] at high
  omega

private theorem exposeSmall (D : Set (Fin n)) (small : cutOrder W D ≤ 1) :
    ∃ J, J ⊆ D ∧ Private W D J ∧ Shows (center W J) D D := by
  obtain ⟨P⟩ := chart_exists W D
  refine ⟨P.slots,P.inside,P.basis,?_⟩
  rintro g reads ⟨x,hx,ne⟩
  obtain ⟨K,le,eq⟩ := reads.sparse
  have bound := le.trans (P.rank.trans_le small)
  have pos : 0 < K.card := by
    apply Finset.card_pos.mpr
    by_contra! empty
    exact ne (by simp [eq x hx,empty])
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show K.card = 1 by omega)
  exact ⟨i,i.property,fun y hy ↦ by simpa using (eq y hy).symm⟩

private theorem expose (D : Set (Fin n)) (low : cutOrder W D ≤ 2)
    (good : cutOrder W D = 2 → ThreeConnected W ∧ 4 ≤ Nat.card D) :
    ∃ J, J ⊆ D ∧ Private W D J ∧ Shows (center W J) D D := by
  by_cases two : cutOrder W D = 2
  · obtain ⟨hc,size⟩ := good two
    have gap := (simple_connected hc).rank_gap (X := D) (by rw [two]; exact size)
    have := cutOrder_add_finrank_sectionSpace W D
    exact exposure W D hc ⟨by omega,two,by omega⟩ size
  exact exposeSmall D (by omega)

theorem augment : Augment := by
  intro n p W S f reg low good kernel
  let D := (↑S : Set (Fin n))ᶜ
  have ord : cutOrder W D = order W S := cutOrder_compl W _
  have size : Nat.card D = Sᶜ.card := by
    rw [Nat.card_eq_fintype_card,← Set.toFinset_card]
    simp [D]
  obtain ⟨J,inside,priv,shown⟩ := expose D (ord.trans_le low) (fun h ↦ by
    rw [size]
    exact good (ord.symm.trans h))
  have same : W.map (marking S f) = (center W J).map (marking S f) := by
    refine le_antisymm ?_ (Submodule.map_mono inf_le_left)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,supp,matchJ⟩ := (priv x).exists
    have off (i) (hi : i ∈ S) : z i = 0 := by_contra fun ne ↦ supp ne hi
    have zero : restrictCoords (ZMod 2) (↑S : Set (Fin n)) z = 0 :=
      funext fun i ↦ off i i.property
    have vanish := (kernel z hz).mpr (by rw [zero]; exact Submodule.zero_mem _)
    refine ⟨x - z,mem_center_iff.mpr ⟨W.sub_mem hx hz,
      fun i hi ↦ sub_eq_zero.mpr (matchJ i ⟨inside hi,hi⟩).symm⟩,?_⟩
    rw [map_sub]
    apply sub_eq_self.mpr
    funext i
    cases i with
    | inl i => exact off i i.property
    | inr j => exact vanish j
  have cleared : Regular (center W J) := regularDistance_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((center_distance _ J).trans_eq reg.zero))
  rw [same]
  apply Device.copyBits _ _ cleared
  rintro (i | j)
  · exact .inr ⟨i.val,fun _ _ ↦ rfl⟩
  have reads : Reads (center W J) D (f j) := by
    intro x hx zero
    exact (kernel x hx.1).mpr (mem_sectionSpace.mpr
      ⟨x,hx.1,funext fun i ↦ zero i i.property,rfl⟩) j
  by_cases live : ∃ x ∈ center W J, f j x ≠ 0
  · obtain ⟨i,_,eq⟩ := shown _ reads live
    exact .inr ⟨i,fun x hx ↦ (eq x hx).symm⟩
  push Not at live
  exact .inl live

end GroupOptimization.GeneralDeltaIP.RecoverRegular
