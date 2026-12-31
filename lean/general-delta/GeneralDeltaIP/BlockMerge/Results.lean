import GeneralDeltaChallenges.BlockLift
import GeneralDeltaIP.BlockChoose.Results
import GeneralDeltaIP.BlockClear.Pins
import GeneralDeltaIP.TangleClosure.Results

/-! # Merging a whole shore and replacing its private basis

Use a tag already present on the shore. Every other block either stays
intact or becomes empty. The new private basis may be prescribed on the
merged shore, and the projection of the center outside it is unchanged.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Block

open Module Binary
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {P : Set ι → Prop}
  {h : ℕ} {p : ι → C} {I X K : Set ι} {i : ι}

def mergeTag (p : ι → C) (X : Set ι) (i j : ι) := if j ∈ X then p i else p j

def mergePins (I X K : Set ι) := (X ∩ K) ∪ (I \ X)

theorem mergeTag_fiber (hs : Whole p X) (hi : i ∈ X) :
    fiber (mergeTag p X i) (p i) = X := by
  ext j
  change (if j ∈ X then p i else p j) = p i ↔ j ∈ X
  by_cases hj : j ∈ X
  · simp [hj]
  exact ⟨fun eq ↦ hs (Eq.symm (by simpa [hj] using eq)) hi,fun h ↦ (hj h).elim⟩

theorem mergeTag_other (hs : Whole p X) {c : C} (ne : c ≠ p i) :
    fiber (mergeTag p X i) c = ∅ ∨
      fiber (mergeTag p X i) c = fiber p c ∧ fiber p c ⊆ Xᶜ := by
  have mem (j) : j ∈ fiber (mergeTag p X i) c ↔ j ∉ X ∧ p j = c := by
    change (if j ∈ X then p i else p j) = c ↔ _
    by_cases hj : j ∈ X <;> simp [hj,ne.symm]
  by_cases sub : fiber p c ⊆ Xᶜ
  · right
    exact ⟨Set.ext fun j ↦ (mem j).trans ⟨And.right,fun hj ↦ ⟨sub hj,hj⟩⟩,sub⟩
  left
  apply Set.eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨out,eq⟩ := (mem j).mp hj
  exact sub fun k hk inside ↦ out (hs ((show p k = c from hk).trans eq.symm) inside)

theorem mergePins_inside : X ∩ mergePins I X K = X ∩ K := by
  unfold mergePins
  grind

theorem mergePins_outside {D : Set ι} (sub : D ⊆ Xᶜ) :
    D ∩ mergePins I X K = D ∩ I := by
  ext j
  by_cases hj : j ∈ D
  · simp [mergePins,hj,show j ∉ X from sub hj]
  simp [hj]

theorem merge_pivots (hp : Pivots U p I) (hs : Whole p X) (hi : i ∈ X)
    (hk : Private U X K) : Pivots U (mergeTag p X i) (mergePins I X K) := by
  intro c
  by_cases ne : c = p i
  · rw [ne,mergeTag_fiber hs hi]
    intro x
    rw [mergePins_inside]
    exact hk x
  rcases mergeTag_other hs ne with empty | ⟨same,sub⟩
  · rw [empty]
    intro x
    refine ⟨0,⟨U.zero_mem,by simp,by simp⟩,?_⟩
    exact fun y hy ↦ funext fun j ↦ by_contra fun hn ↦ hy.2.1 (show j ∈ Function.support y from hn)
  rw [same]
  intro x
  rw [mergePins_outside sub]
  exact hp c x

theorem merge_partition [Fintype ι] (hb : Partition U P h p) (hs : Whole p X)
    (hi : i ∈ X) (hc : cutOrder U X ≤ h) (hx : P X) (h0 : P ∅) :
    Partition U P h (mergeTag p X i) := by
  intro c
  by_cases ne : c = p i
  · rw [ne,mergeTag_fiber hs hi]
    exact ⟨hc,hx⟩
  rcases mergeTag_other hs ne with empty | ⟨same,_⟩
  · rw [empty]
    exact ⟨by simp,h0⟩
  rw [same]
  exact hb c

/-- Replacing the private basis leaves every linear relation among the
external coordinates intact. -/
theorem merge_project [Fintype C] (hp : Pivots U p I) (hs : Whole p X)
    (hi : i ∈ X) (hk : Private U X K) :
    project (center U (mergePins I X K)) Xᶜ = project (center U I) Xᶜ := by
  have whole : Whole (mergeTag p X i) X := by
    have all : Whole (mergeTag p X i) (fiber (mergeTag p X i) (p i)) :=
      fun _ _ eq hj ↦ eq.symm.trans hj
    rwa [mergeTag_fiber hs hi] at all
  have compl {q : ι → C} (s : Whole q X) : Whole q Xᶜ :=
    fun _ _ eq hj ht ↦ hj (s eq.symm ht)
  rw [(merge_pivots hp hs hi hk).project_center (compl whole),hp.project_center (compl hs)]
  have eq : Xᶜ ∩ mergePins I X K = Xᶜ ∩ I := mergePins_outside le_rfl
  congr 1
  ext x
  simp only [LinearMap.mem_ker,funext_iff,Pivots.slots,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.zero_apply]
  constructor
  · intro a j
    exact a ⟨j.val,eq.symm ▸ j.property⟩
  intro a j
  exact a ⟨j.val,eq ▸ j.property⟩

theorem merge_gain [Fintype ι] (hg : PrivateGain U I X) (hk : Private U X K) :
    Nat.card I < Nat.card (mergePins I X K) := by
  have outside : mergePins I X K \ X = I \ X := by
    unfold mergePins
    grind
  have before := Set.ncard_inter_add_ncard_sdiff_eq_ncard I X
  have after := Set.ncard_inter_add_ncard_sdiff_eq_ncard (mergePins I X K) X
  rw [Set.inter_comm] at before
  rw [Set.inter_comm,mergePins_inside,outside] at after
  unfold PrivateGain at hg
  rw [← hk.card] at hg
  simp only [Nat.card_coe_set_eq] at hg ⊢
  omega

theorem merge_one {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {P : Set ι → Prop} {h : ℕ} {p : ι → ι} {I X : Set ι}
    (hp : Pivots U p I) (hb : Partition U P h p) (hs : Whole p X)
    (hg : PrivateGain U I X) (hc : cutOrder U X ≤ h) (hx : P X) (h0 : P ∅) :
    ∃ (q : ι → ι) (J : Set ι), Partition U P h q ∧ Pivots U q J ∧ Nat.card I < Nat.card J := by
  obtain ⟨K,_,hk⟩ := choose_eq U X
  have pos : 0 < Nat.card ↥(X ∩ K) := hk.card.symm ▸ Nat.zero_lt_of_lt hg
  rw [Nat.card_coe_set_eq] at pos
  obtain ⟨i,hi,_⟩ := (Set.ncard_pos (X ∩ K).toFinite).mp pos
  exact ⟨mergeTag p X i,mergePins I X K,merge_partition hb hs hi hc hx h0,
    merge_pivots hp hs hi hk,merge_gain hg hk⟩

end GroupOptimization.GeneralDeltaIP.Block
