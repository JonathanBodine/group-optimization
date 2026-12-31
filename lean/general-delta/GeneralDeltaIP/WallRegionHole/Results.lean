import GeneralDeltaChallenges.WallRegionDiameter
import GeneralDeltaIP.WallRegionLocated.Results
import GeneralDeltaIP.WallRegionNet.Results

/-! # Finding an empty annulus and partitioning the labels across it -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks

theorem hole : Hole := by
  intro r c d n A few
  let radius (j : ℕ) := d * 8^j
  have mono : Monotone radius :=
    fun _ _ le ↦ Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) le)
  have next (j) : 8 * radius j = radius (j+1) := by
    unfold radius
    rw [Nat.mul_comm 8,pow_succ,Nat.mul_assoc]
  by_contra no
  have hit (j : Fin (n+1)) : ∃ v : A, v.val ∈ ring c (radius j) (8 * radius j) := by
    have lower : d ≤ radius j := by
      have h := mono (Nat.zero_le j.val)
      simpa [radius] using h
    have upper : 8 * radius j ≤ radius (n+1) := (next _).trans_le (mono j.isLt)
    have bad : ¬ Disjoint A (ring c (radius j) (8 * radius j)) :=
      fun dis ↦ no ⟨_,lower,upper,dis⟩
    obtain ⟨v,hv,near⟩ := Set.not_disjoint_iff.mp bad
    exact ⟨⟨v,hv⟩,near⟩
  choose p mem using hit
  have sep (i j : Fin (n+1)) (lt : i < j) : p i ≠ p j := by
    intro eq
    have le : 8 * radius i ≤ radius j := (next _).trans_le (mono lt)
    have near := (mem i).1
    rw [eq] at near
    apply (mem j).2
    unfold far within close at near ⊢
    omega
  have inj : Function.Injective p := by
    intro i j eq
    exact le_antisymm (le_of_not_gt (fun h ↦ sep _ _ h eq.symm))
      (le_of_not_gt (fun h ↦ sep _ _ h eq))
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at bound
  omega

theorem partition : Partition := by
  intro a m t P c u A size empty
  let S := {e ∈ A | ∃ v ∈ P.loc e, far u c v}
  have closeIn (e : P.Labels) (he : e ∈ A) (v) (hv : v ∈ P.loc e)
      (near : far (8*u) c v) : far u c v := by
    have mem : v ∈ P.sites A := by
      rw [sites]
      exact Set.mem_iUnion₂.mpr ⟨e,he,hv⟩
    exact Classical.byContradiction fun bad ↦ Set.disjoint_left.mp empty mem ⟨near,bad⟩
  refine ⟨S,A \ S,Set.union_sdiff_cancel (show S ⊆ A from fun _ h ↦ h.1),?_,?_⟩
  · intro v hv
    rw [sites] at hv
    obtain ⟨e,⟨he,w,hw,near⟩,loc⟩ := Set.mem_iUnion₂.mp hv
    apply closeIn e he v loc
    have distance := (located a m t P e).2.2 w hw v loc
    unfold far within close at near distance ⊢
    omega
  intro v hv near
  rw [sites] at hv
  obtain ⟨e,⟨he,out⟩,loc⟩ := Set.mem_iUnion₂.mp hv
  exact out ⟨he,v,loc,closeIn e he v loc near⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
