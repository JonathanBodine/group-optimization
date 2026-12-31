import GeneralDeltaChallenges.GridPorts
import GeneralDeltaIP.GridResponse.Results
import GeneralDeltaIP.GridDirect.Basic

/-! # From a crossing dependency to a binary sum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B : Set (Set E)} {k : ℕ}

theorem Bipartite.sums (bic : Bipartite U A B) (C : Set E) (c : C ∈ A) (D : Set E)
    (d : D ∈ B) : ∃ (e : E) (S T : Set E), ProperPart S C ∧ ProperPart T D ∧
      ∀ x ∈ U, x e = response x S + response x T := by
  obtain ⟨e,out,S,T,s,t,dep⟩ := bic.pairs C c D d
  have ca : C ∈ A ∪ B := .inl c
  have db : D ∈ A ∪ B := .inr d
  have ne : C ≠ D := fun eq ↦ Set.disjoint_left.mp bic.sep c (eq.symm ▸ d)
  have sep := (bic.direct.apart C ca D db ne).mono s.1.subset t.1.subset
  have dis : Disjoint S.toFinset T.toFinset := by simpa using sep
  have off : e ∉ S.toFinset ∪ T.toFinset := by
    intro mem
    apply out
    rcases Finset.mem_union.mp mem with m|m
    · exact ⟨C,ca,s.1.subset (Set.mem_toFinset.mp m)⟩
    exact ⟨D,db,t.1.subset (Set.mem_toFinset.mp m)⟩
  refine ⟨e,S,T,s,t,?_⟩
  intro x hx
  have zero := (dep_iff_response U _).mp dep x hx
  unfold response at zero
  have eq : ∀ w : Set E, w = insert e (S ∪ T) →
      w.toFinset = insert e (S.toFinset ∪ T.toFinset) := by
    intro w hw
    ext i
    simp [hw]
  rw [eq _ rfl,Finset.sum_insert off,
    Finset.sum_union dis] at zero
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ zero

theorem edge_injective (v : Ends k) : Injective (edge v) := by
  cases v with
  | inl i => exact fun _ _ eq ↦ congrArg Prod.snd eq
  | inr j => exact fun _ _ eq ↦ congrArg Prod.fst eq

theorem name_set {T I : Type} [Fintype T] [Fintype I] (P : Set T)
    (cnt : P.ncard = Fintype.card I) : ∃ f : I → T, Injective f ∧ ∀ i, f i ∈ P := by
  let g : P ≃ I := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,cnt])
  exact ⟨fun i ↦ (g.symm i).val,Subtype.val_injective.comp g.symm.injective,
    fun i ↦ (g.symm i).property⟩

end GroupOptimization.GeneralDeltaIP.Grid
