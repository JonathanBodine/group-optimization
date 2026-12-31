import GeneralDeltaChallenges.DeviceClique
import GeneralDeltaIP.CliqueSurvive.Results
import GeneralDeltaIP.CliqueEdgeWords.Triangle
import GeneralDeltaIP.GridRead.Results

/-! # Selecting at most one edge from each device -/

namespace GroupOptimization.GeneralDeltaIP.DeviceClique

open Binary Relations Replication Block Device Clique
open scoped Classical

/-- The ranges of the selected triples and the remaining singleton labels
form colour classes of size at most three. -/
private theorem colours {E C : Type} [Fintype E] {r : C → Fin 3 → E} {J : Finset C}
    (apart : Apart r J) :
    ∃ tag : E → C ⊕ E, (∀ j ∈ J, ∀ x ∈ Set.range (r j), tag x = .inl j) ∧
      ∀ a, (tag ⁻¹' {a}).ncard ≤ 3 := by
  let tag (x : E) : C ⊕ E :=
    if h : ∃ j ∈ J, x ∈ Set.range (r j) then .inl h.choose else .inr x
  refine ⟨tag,?_,?_⟩
  · intro j hj x hx
    have hit : ∃ i ∈ J, x ∈ Set.range (r i) := ⟨j,hj,hx⟩
    have eq : hit.choose = j := by
      by_contra ne
      exact Set.disjoint_left.mp (apart.2 _ hit.choose_spec.1 j hj ne) hit.choose_spec.2 hx
    unfold tag
    rw [dite_eq_left hit,eq]
  rintro (j|y)
  · have sub : tag ⁻¹' {Sum.inl j} ⊆ Set.range (r j) := by
      intro x hx
      change tag x = Sum.inl j at hx
      unfold tag at hx
      split at hx
      · next h => exact Sum.inl.inj hx ▸ h.choose_spec.2
      contradiction
    refine (Set.ncard_le_ncard sub).trans ?_
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  have sub : tag ⁻¹' {Sum.inr y} ⊆ {y} := by
    intro x hx
    change tag x = Sum.inr y at hx
    unfold tag at hx
    split at hx
    · contradiction
    exact Sum.inr.inj hx
  exact (Set.ncard_le_ncard sub).trans (by simp)

theorem chooseThin : Choose := by
  intro s
  obtain ⟨n,get⟩ := rainbow s 3
  refine ⟨n,?_⟩
  intro E C _ U r J apart minor
  obtain ⟨P,q,inj,off,eq⟩ := (Grid.readMinor U _).mp minor
  have spec : Specified U q P :=
    ⟨inj,Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩; exact off i),eq⟩
  obtain ⟨tag,same,few⟩ := colours apart
  have small (a : C ⊕ E) : ((tag ∘ q) ⁻¹' {a}).ncard ≤ 3 :=
    (Set.ncard_le_ncard_of_injOn q (fun _ h ↦ h) inj.injOn).trans (few a)
  obtain ⟨f,distinct⟩ := get n le_rfl (tag ∘ q) small
  refine ⟨_,P,spec.thin f,?_⟩
  intro j hj i hi k hk
  exact distinct ((same j hj _ hi).trans (same j hj _ hk).symm)

theorem gradientActive : Gradient := by
  intro s large
  constructor
  · intro e
    let u : Bits (Fin s) := Pi.single e.val.1 1
    refine ⟨difference s u,⟨u,rfl⟩,?_⟩
    change u e.val.1 - u e.val.2 ≠ 0
    simp [u,e.property.ne.symm]
  have spec : Specified (gradient s) id ∅ := by
    refine ⟨Function.injective_id,by simp,?_⟩
    rw [copies_id]
    ext x
    simp [Wing.mem_center_iff]
  intro e
  obtain ⟨x,hx,one,_⟩ := EdgeLift.lift spec large e
  exact ⟨x,hx,one.trans_ne one_ne_zero⟩

end GroupOptimization.GeneralDeltaIP.DeviceClique
