import TrimodularChallenges.Colors
import TrimodularIP.Representatives.RecoloringContract
import TrimodularIP.RepresentativeCode.Initial
import TrimodularIP.Toolkit.Minor

/-! # Lemma 4.3 with a uniform program and a TU equation witness -/

namespace GroupOptimization.TrimodularIP
open Circuits Representatives
open scoped Classical

namespace Recoloring

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {I : Finset ι}
  {p : ℕ} {r : ι → ℤ} {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {F : ι → ι → ℤ}

theorem Internal.setup (H : Internal V I p r) : ColoringSetup V I p r := by
  obtain ⟨_,_,T,ht,he⟩ := H.tu
  exact ⟨he ▸ Sites.UnitSpace.of_null ht,H.modulus,H.external,H.bound,H.positive,H.neutral⟩

theorem exchanges_iff : Exchanges V I c a b L F ↔ ExchangeForms V I c a b L F :=
  ⟨fun h j ↦ ⟨(h j).1,(h j).2⟩,fun h j ↦ ⟨(h j).exterior,(h j).eq⟩⟩

theorem exchange_bounds (s : ColoringSetup V I p r) (hc : Representatives.Valid V I c)
    {G : Fin p → ι → ℤ} (hg : ColorForms V I r c G) (hab : a ≠ b)
    (hl : Labels V I c a b L) (hf : ExchangeForms V I c a b L F) :
    ExchangeBounds V I r c G a b L F := by
  refine ⟨?_,fun _ hq ↦ hf.difference hab s hg hq,
    Toolkit.equations (hl.graphUnit s hc hab hf),?_⟩
  · intro σ hσ _
    exact ⟨hl.switch_valid hc σ,hl.switch hc σ,exchanges_iff.mpr (hf.switch hab hσ),
      fun _ hda hdb ↦ third_row I r c hda hdb L σ⟩
  intro q hq _
  refine ⟨fun hp ↦ hl.marks_two s hc hab hf hp hq,?_⟩
  intro hp hz d hda hdb
  have he : r ⬝ᵥ q = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : r i = 0
    · rw [hi,zero_mul]
    rw [hz i hi,mul_zero]
  exact hl.marks_three s hc hab hf hg hp hda hdb he hq

end Recoloring

theorem coloringExchangeForms : ColoringExchangeForms := by
  constructor
  · intro ι _ V I p r H
    have s := H.setup
    refine ⟨s.exists_valid,?_⟩
    intro c hc
    obtain ⟨G,hg,hd,hs,hb⟩ := colorForms s hc
    refine ⟨G,Recoloring.forms_of_colorForms hg,?_,?_,hs,hb,?_⟩
    · intro a
      apply s.vanish (h := colorRow I r c a)
      intro q hq hn
      rw [color_eval,s.internal hq.elementary.mem,s.size hq hn,
        (show Valid V I c from hc) _ hq hn,mul_one,sub_self]
    · intro a v hv
      have he := hd a v hv
      rw [dot_hide (S := (I : Set ι)) (hg a).exterior] at he
      exact he
    intro a b hab
    refine ⟨label_exists V I c a b,?_⟩
    intro L hl
    have labels : Labels V I c a b L := hl
    obtain ⟨F,hf⟩ := labels.descend s hc hab
    exact ⟨F,Recoloring.exchanges_iff.mpr hf,Recoloring.exchange_bounds s hc hg hab labels hf⟩
  obtain ⟨q,d,e,run⟩ := RepresentativeCode.timedInitial
  exact ⟨q,d,e,fun T I p r H ↦ run T I p r H.setup⟩

end GroupOptimization.TrimodularIP
