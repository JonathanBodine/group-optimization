import GeneralDeltaChallenges.DeviceMinor
import GeneralDeltaIP.DeviceTurns.Basic
import GeneralDeltaIP.WingSize.Results

/-! # Private words on at most three surviving labels -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Function Relations Binary Module
open scoped Classical

theorem simple : Simple := by
  intro I _ X four
  have three : ThreeConnected X := ⟨four.1,fun S ↦ (four.2 S).1⟩
  have simpX := Wing.simple_connected three
  refine ⟨⟨fun i ↦ simpX.1 i trivial,
    fun i j _ h ↦ simpX.distinct i trivial j trivial h⟩,?_⟩
  intro x hx small
  let S := support x
  have total := Set.ncard_add_ncard_compl S
  change S.ncard ≤ 2 at small
  rw [← Nat.card_coe_set_eq] at small
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := I)] at total
  have := three.1
  have := three.2 S
  have := cutOrder_add_finrank_sectionSpace X S
  have upper := (project X S).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
  have bot : sectionSpace X S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have pin : restrictCoords (ZMod 2) Sᶜ x = 0 :=
    funext fun i ↦ show x i = 0 from by_contra fun h ↦ i.property h
  have mem : restrictCoords (ZMod 2) S x ∈ sectionSpace X S :=
    mem_sectionSpace.mpr ⟨x,hx,pin,rfl⟩
  rw [bot,Submodule.mem_bot] at mem
  funext i
  by_contra ne
  exact ne (congrFun mem ⟨i,ne⟩)

namespace Small

variable {I C : Type} [Fintype I] {X K : Space I} {t : I → C}

def active (K : Space I) (t : I → C) : Set C :=
  {c | ∃ x ∈ K, ∃ i, t i = c ∧ x i ≠ 0}

theorem full (four : InternalFour X) (sub : K ≤ X) (ind : Clique.Independent K t)
    (small : ∀ c, (t ⁻¹' {c}).ncard ≤ 3) {x : Bits I} (hx : x ∈ K) {i : I} (hi : x i ≠ 0) :
    (t ⁻¹' {t i}).ncard = 3 ∧ (t ⁻¹' {t i}).indicator x = (t ⁻¹' {t i}).indicator 1 := by
  let S := t ⁻¹' {t i}
  have nz : S.indicator x ≠ 0 := fun eq ↦ hi
    ((Set.indicator_of_mem (show i ∈ S from rfl) x).symm.trans (congrFun eq i))
  have big : 2 < (support (S.indicator x)).ncard :=
    lt_of_not_ge fun low ↦ nz ((simple X four).2 _ (sub (ind _ _ hx)) low)
  have cover : support (S.indicator x) ⊆ S := Set.support_indicator_subset
  have lo := Set.ncard_le_ncard cover
  have upper : S.ncard ≤ 3 := small _
  have all := Set.eq_of_subset_of_ncard_le cover (by omega)
  refine ⟨show S.ncard = 3 by omega,?_⟩
  funext j
  by_cases hj : j ∈ S
  · rw [Set.indicator_of_mem hj (1 : Bits I)]
    exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (all.symm.subset hj)
  exact (Set.indicator_of_notMem hj x).trans (Set.indicator_of_notMem hj 1).symm

theorem enumerate (four : InternalFour X) (sub : K ≤ X) (ind : Clique.Independent K t)
    (small : ∀ c, (t ⁻¹' {c}).ncard ≤ 3) (c : active K t) :
    ∃ e : Fin 3 → I, Injective e ∧ Set.range e = t ⁻¹' {c.val} ∧ shift e ∈ X := by
  obtain ⟨x,hx,i,hi,nz⟩ := c.property
  obtain ⟨size,one⟩ := full four sub ind small hx nz
  rw [hi] at size one
  let S := t ⁻¹' {c.val}
  let g : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (show Fintype.card S = 3 by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact size)).symm
  have ran : Set.range (Subtype.val ∘ g) = S := by
    rw [Set.range_comp,g.surjective.range_eq]
    simp
  refine ⟨_,Subtype.val_injective.comp g.injective,ran,?_⟩
  rw [shift,ran,← one]
  exact sub (ind _ _ hx)

end Small

end GroupOptimization.GeneralDeltaIP.Device
