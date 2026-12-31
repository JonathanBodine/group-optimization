import GeneralDeltaChallenges.FocusGraph
import GeneralDeltaIP.MarkCycle.Results
import GeneralDeltaIP.Binary.CutOrder

/-! # Endpoints of the readings seen by a block in a graphic center -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Module Relations
open scoped Classical

private theorem prescribe {M : Type} [Fintype M] {Z : Space M} (four : InternalFour Z)
    {i j : M} (ne : i ≠ j) (x y : ZMod 2) : ∃ z ∈ Z, z i = x ∧ z j = y := by
  let S : Set M := {i,j}
  have size : Nat.card S = 2 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_eq_two.mpr ⟨i,j,ne,rfl⟩
  have full : project Z S = ⊤ := by
    have total := Set.ncard_add_ncard_compl S
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := M)] at total
    have large := four.1
    have lower := (four.2 S).1.trans (cutOrder_le_finrank_project Z S)
    have upper := (project Z S).finrank_le
    rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,← Nat.card_eq_fintype_card]
    omega
  have hit : (fun k : S ↦ if k.val = i then x else y) ∈ project Z S := by
    rw [full]
    exact Submodule.mem_top
  obtain ⟨z,hz,eq⟩ := mem_project.mp hit
  exact ⟨z,hz,by simpa using congrFun eq ⟨i,.inl rfl⟩,
    by simpa [ne.symm] using congrFun eq ⟨j,.inr rfl⟩⟩

theorem triangleTest : TriangleTest := by
  intro M _ Z e four inj parity
  have sum (z) (hz : z ∈ Z) : z (e 2) = z (e 0) + z (e 1) :=
    (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ (parity z hz)
  refine ⟨inj,fun x y z ↦ ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,rfl,rfl,rfl⟩
    exact sum u hu
  rintro rfl
  obtain ⟨u,hu,hx,hy⟩ := prescribe four (inj.ne (by decide : (0 : Fin 3) ≠ 1)) x y
  exact ⟨u,hu,hx,hy,by rw [sum u hu,hx,hy]⟩

theorem graphContacts : GraphContacts := by
  intro M V _ _ G S four shape
  rcases shape with small | ⟨e,inj,rfl,parity⟩
  · by_cases hit : S.Nonempty
    · obtain ⟨i,hi⟩ := hit
      refine ⟨{G.head i,G.tail i},?_,?_⟩
      · rw [Nat.card_coe_set_eq]
        apply (Set.ncard_insert_le _ _).trans
        rw [Set.ncard_singleton]
        decide
      intro j hj
      rw [small hj hi]
      simp
    exact ⟨∅,by simp,fun i hi ↦ (hit ⟨i,hi⟩).elim⟩
  obtain ⟨a,ainj,h₀,h₁,h₂⟩ := Mark.cycle G e (triangleTest _ e four inj parity)
  refine ⟨Set.range a,?_,?_⟩
  · rw [Nat.card_coe_set_eq,Set.ncard_range_of_injective ainj,Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have ends {i : M} {j k : Fin 3} (h : Mark.Meets G i (a j) (a k)) :
      G.head i ∈ Set.range a ∧ G.tail i ∈ Set.range a := by
    rcases h with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · exact ⟨⟨k,hh.symm⟩,⟨j,ht.symm⟩⟩
    exact ⟨⟨j,hh.symm⟩,⟨k,ht.symm⟩⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ends h₀
  · exact ends h₁
  exact ends h₂

end GroupOptimization.GeneralDeltaIP.Focus
