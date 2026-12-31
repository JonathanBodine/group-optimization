import GeneralDeltaChallenges.GridConnect
import GeneralDeltaIP.GridMany.Outside

/-! # Separating cuts and terminals shared by two linkages -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations

variable {E : Type} {U : Space E} {S T X Y : Set E} {g : ℕ}

theorem Connects.symm (h : Connects U S T g) : Connects U T S g := by
  intro A sub dis
  rw [← cutOrder_compl]
  exact h Aᶜ (fun _ hx hit ↦ Set.disjoint_left.mp dis hit hx)
    (Set.disjoint_left.mpr fun _ off ht ↦ off (sub ht))

theorem Connects.mono (h : Connects U S T g) (left : S ⊆ X) (right : T ⊆ Y) :
    Connects U X Y g :=
  fun A sub dis ↦ h A (left.trans sub) (dis.mono_right right)

variable [Fintype E]

/-- Moving the terminals on the near side to the far side bounds how
many were already on the far side. -/
private theorem far (h : Connects U S X X.ncard) (sep : Disjoint S X)
    {A : Set E} (sub : S ⊆ A) : (X \ A).ncard ≤ cutOrder U A := by
  have low := h (A \ (X ∩ A))
    (fun _ hs ↦ ⟨sub hs,fun hit ↦ Set.disjoint_left.mp sep hs hit.1⟩)
    (Set.disjoint_left.mpr fun _ hx hit ↦ hx.2 ⟨hit,hx.1⟩)
  have upper := (cutOrder_diff_le U A (X ∩ A)).trans
    (Nat.add_le_add_left (Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

theorem sharedTerminal : SharedTerminal := by
  intro E _ U S T X g _ sep size left right A sub dis
  obtain ⟨sx,tx⟩ := Set.disjoint_union_left.mp sep
  have l := far left sx sub
  have r := far right tx (show T ⊆ Aᶜ from fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht)
  rw [cutOrder_compl,Set.sdiff_compl] at r
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

end GroupOptimization.GeneralDeltaIP.Grid
