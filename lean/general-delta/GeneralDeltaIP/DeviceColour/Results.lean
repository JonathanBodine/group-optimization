import GeneralDeltaIP.DeviceColour.Basic

/-! # Colouring the components by their exposed directions -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C}
    {Y : Space E} {f : Bits E →ₗ[ZMod 2] Bits M} {i : C} {j k : M} {S : Set E}

variable [Fintype M]

theorem Colour.component (h : Listed t s Y f) (comp : Clique.Component (equations Y f) S) :
    ∃ c : C × Option M, ∀ x, Pair.Elementary (equations Y f) x → support x ⊆ S →
      (∀ y ∈ Y, x ⬝ᵥ y = 0) ∨ ∃ j, Reads Y f x j ∧ c = split s j := by
  obtain ⟨i,sub⟩ := inside h comp
  have choice : ∃ c, ∀ j ∈ s ⁻¹' {i}, Occurs Y f S j → c = split s j := by
    by_cases active : ∃ j ∈ s ⁻¹' {i}, Occurs Y f S j
    · obtain ⟨j,hj,oj⟩ := active
      refine ⟨split s j,fun k hk ok ↦ ?_⟩
      by_cases two : (s ⁻¹' {i}).ncard = 2
      · exact congrArg (split s) (unique h comp sub two hj hk oj ok)
      simp [split,show s j = i from hj,show s k = i from hk,two]
    exact ⟨(i,none),fun j hj oj ↦ (active ⟨j,hj,oj⟩).elim⟩
  obtain ⟨c,colour⟩ := choice
  refine ⟨c,fun x hx small ↦ ?_⟩
  rcases h.account _ x hx (small.trans sub) with off | ⟨j,hj,reading⟩
  · exact .inl off
  exact .inr ⟨j,reading,colour j hj ⟨x,hx,small,reading⟩⟩

theorem colourWords : ColourWords := by
  intro E M C _ _ _ t s Y f h
  obtain ⟨tag,ind,comp⟩ := Clique.splitComponents (equations Y f)
  choose colour rule using fun e ↦ Colour.component h (comp e)
  /- Use one representative of each nonempty fibre. Different labels of
  a fibre may have been given different choices when all readings vanish. -/
  let rep (d : E) := if hd : d ∈ Set.range tag then hd.choose else d
  refine ⟨colour ∘ rep ∘ tag,fun x hx ↦ ?_⟩
  obtain ⟨d,sub⟩ := hx.one_cell ind
  have same : support x ⊆ (colour ∘ rep ∘ tag) ⁻¹' {colour (rep d)} :=
    fun _ he ↦ congrArg (colour ∘ rep) (show tag _ = d from sub he)
  refine ⟨⟨_,same⟩,?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
  have hit : d ∈ Set.range tag := ⟨i,sub hi⟩
  have eq : tag (rep d) = d := by
    rw [show rep d = hit.choose from dite_eq_left hit]
    exact hit.choose_spec
  rcases rule (rep d) x hx (by rwa [eq]) with off | ⟨j,reading,c⟩
  · exact .inl off
  exact .inr ⟨j,reading,by rwa [← c]⟩

end GroupOptimization.GeneralDeltaIP.Device
