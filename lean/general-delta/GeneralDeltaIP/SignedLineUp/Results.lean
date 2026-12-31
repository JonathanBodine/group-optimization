import GeneralDeltaIP.SignedLineUp.Basic

/-! # Gluing the switches of disjoint branches -/

namespace GroupOptimization.GeneralDeltaIP.Signed

open LineUp in
theorem lineUp : LineUp := by
  classical
  intro V I R _ G H C par full
  obtain ⟨active,apart,conn,_⟩ := full
  choose q h using fun i ↦ branch par (active i) (conn i)
  let p (β : R) (x : V) := if hx : ∃ i, x ∈ C i then q hx.choose β x else 0
  have agree (i : I) (β : R) : Set.EqOn (p β) (q i β) (C i) := by
    intro x hx
    have mem : ∃ j, x ∈ C j := ⟨i,hx⟩
    have eq : mem.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) mem.choose_spec hx
    simp only [p, dite_eq_left mem, eq]
  refine ⟨common G H p,p,fun _ _ _ e ↦ e.1,fun i ↦ transport (h i) (agree i),?_⟩
  intro x y b e β
  change (H β).adj x y (p β x + 0 + p β y)
  rw [add_zero]
  exact e.2 β

end GroupOptimization.GeneralDeltaIP.Signed
