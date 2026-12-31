import GeneralDeltaIP.TerminalNear.Draw

/-! # Drawing columns at most one dimension above the public subspace -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Near
open scoped Classical

theorem nearBase : NearBase := by
  intro K _ _ _ M _ S Q t pub tr str dim
  by_cases inside : S ⊆ (Q : Set K)
  · have eq : whole S Q = Q := sup_eq_left.mpr (Submodule.span_le.mpr inside)
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 4) pub.large)
    refine draw pub tr 0 ?_ t (fun _ _ ↦ rfl) c (fun _ hx out ↦ (out (inside hx)).elim)
    intro x hx
    rw [eq] at hx
    exact iff_of_true rfl hx
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp inside
  obtain ⟨χ,ker⟩ := functional ha out dim
  let X := S \ (Q : Set K)
  let r := t + χ.smulRight (t a)
  have val (x) : r x = t x + χ x • t a := rfl
  have agree (x) (hx : x ∈ Q) : r x = t x := by
    have incl : Q ≤ whole S Q := le_sup_left
    rw [val,(ker x (incl hx)).mpr hx,zero_smul,add_zero]
  have bit (x) (hx : x ∈ X) : χ x = 1 := nz_one (mt (ker x (member hx.1)).mp hx.2)
  have sum (x y) (hx : x ∈ X) (hy : y ∈ X) : x+y ∈ Q := by
    apply (ker _ ((whole S Q).add_mem (member hx.1) (member hy.1))).mp
    rw [map_add,bit x hx,bit y hy,double_zero]
  have one : ∀ z ∈ r '' X, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    rw [val,bit _ hx,one_smul,← map_add]
    exact tr.two pub hx.1 ha hx.2 (sum x a hx ⟨ha,out⟩)
  have two : ∀ z ∈ r '' X, ∀ w ∈ r '' X, Simple (z+w) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_add,agree _ (sum x y hx hy)]
    exact tr.two pub hx.1 hy.1 hx.2 (sum x y hx hy)
  obtain ⟨c,center⟩ := star _ one two (Near.rank pub str ha out r agree)
  exact draw pub tr χ ker r agree c fun x hx nx ↦ center _ ⟨x,⟨hx,nx⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.Terminal
