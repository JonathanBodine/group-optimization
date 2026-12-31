import GeneralDeltaIP.DeviceCut.Expand
import GeneralDeltaIP.MarkThin.Round

/-! # Majority assignment and the order of a single device -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Module Function Relations
open scoped Classical

namespace Cuts

variable {M : Type} {Z W : Space M} {S A : Set M} {x : Bits M} {e : Fin 3 → M}

theorem vote (sum : parity e x = 0) (sub : support x ⊆ A)
    (i : Fin 3) (hit : x (e i) ≠ 0) : Mark.votes e A := by
  by_contra no
  have zero (j : Fin 3) (out : e j ∈ Aᶜ) : x (e j) = 0 :=
    by_contra fun h ↦ out (sub h)
  unfold parity at sum
  have all : x (e 0) = 0 ∧ x (e 1) = 0 ∧ x (e 2) = 0 := by
    rcases (Mark.Thinning.votes_compl e A).mpr no with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · rw [zero _ a,zero _ b,zero_add,zero_add] at sum
      exact ⟨zero _ a,zero _ b,sum⟩
    · rw [zero _ a,zero _ b,zero_add,add_zero] at sum
      exact ⟨zero _ a,sum,zero _ b⟩
    rw [zero _ a,zero _ b,add_zero,add_zero] at sum
    exact ⟨sum,zero _ a,zero _ b⟩
  apply hit
  fin_cases i
  · exact all.1
  · exact all.2.1
  exact all.2.2

theorem order [Fintype M] (shape : Shape Z S) (le : W ≤ Z) : cutOrder W S ≤ 2 := by
  rcases shape with small|⟨e,inj,rfl,sum⟩
  · apply (cutOrder_le_card W S).trans
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_le_one_iff_subsingleton.mpr small).trans (by decide)
  apply (cutOrder_le_finrank_project W _).trans
  by_contra! large
  have card : Fintype.card (Set.range e) = 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_range_of_injective inj,Nat.card_fin]
  have full : project W (Set.range e) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have upper := (project W (Set.range e)).finrank_le
    rw [finrank_pi,card] at upper ⊢
    omega
  have one : 1 ∈ project W (Set.range e) := full.symm ▸ Submodule.mem_top
  obtain ⟨x,hx,eq⟩ := mem_project.mp one
  have value (i) : x (e i) = 1 := congrFun eq ⟨e i,i,rfl⟩
  have bad := sum x (le hx)
  rw [parity,value,value,value] at bad
  exact (show (1 : ZMod 2) + 1 + 1 ≠ 0 by decide) bad

end Cuts

theorem majority : Majority := by
  intro M C s Z shape A
  let B := {c | ∃ z ∈ Z, support z ⊆ A ∧ ∃ i ∈ support z, s i = c}
  refine ⟨B,fun z hz sub i hi ↦ ⟨z,hz,sub,i,hi,rfl⟩,?_⟩
  rintro y hy sy j hj ⟨x,hx,sx,i,hi,eq⟩
  have mem : i ∈ s ⁻¹' {s j} := eq
  have here : j ∈ s ⁻¹' {s j} := rfl
  rcases shape (s j) with small|⟨e,_,range,sum⟩
  · exact sy hj (small mem here ▸ sx hi)
  rw [← range] at mem here
  obtain ⟨a,rfl⟩ := mem
  obtain ⟨b,rfl⟩ := here
  exact (Mark.Thinning.votes_compl e A).mp
    (Cuts.vote (sum _ hy) sy b hj) (Cuts.vote (sum _ hx) sx a hi)

theorem deviceCut : DeviceCut := by
  intro E M C _ _ _ t s Y f frame U real i
  have assigned : Assigns (U.map f) (s ⁻¹' {i}) (s ⁻¹' {i}) :=
    ⟨fun _ _ h ↦ h,fun _ _ h ↦ h⟩
  exact (expandCut t s Y f frame U real _ {i} assigned).trans
    (Cuts.order (frame.shape i) (Submodule.map_mono real.1))

end GroupOptimization.GeneralDeltaIP.Device
