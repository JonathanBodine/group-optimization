import GeneralDeltaIP.Grid.Witness

/-! # Disjoint mixed faces give independent tests on the cut -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary

variable {n : ℕ}

theorem disjoint_bound {I : Type} [Fintype I] (S : Set (Edge n)) (a b : I → Fin n)
    (hm : ∀ i, Mixed S (a i) (b i))
    (hd : ∀ i j, i ≠ j → ∀ v, touches (a i) (b i) v → ¬ touches (a j) (b j) v) :
    Nat.card I ≤ cutOrder (gradient n) S := by
  classical
  choose v hv he using fun i ↦ witness (hm i)
  refine card_le_cutOrder_of_forms _ _ (fun i ↦ boundary S (a i) (b i))
    (fun x hx i ↦ on_section _ _ _ x hx) ?_
  intro i
  refine ⟨_,⟨Pi.single (v i) 1,rfl⟩,?_⟩
  intro j
  split
  · subst j
    exact he i
  · exact off_square S (a j) (b j) (v i) (hd i j (by assumption) _ (hv i))

/-- Rows with the same parity cannot touch unless they coincide. -/
theorem parity_eq {i j : Fin n} {z : Fin (n+1)}
    (h : i.val % 2 = j.val % 2) (hi : z = i.castSucc ∨ z = i.succ)
    (hj : z = j.castSucc ∨ z = j.succ) : i = j := by
  have hi' : z.val = i.val ∨ z.val = i.val + 1 := hi.imp
    (fun e ↦ congrArg Fin.val e) (fun e ↦ congrArg Fin.val e)
  have hj' : z.val = j.val ∨ z.val = j.val + 1 := hj.imp
    (fun e ↦ congrArg Fin.val e) (fun e ↦ congrArg Fin.val e)
  omega

private theorem by_parity (T : Set (Fin n)) (w : ℕ)
    (h : ∀ k : ℕ, Nat.card {i : Fin n // i ∈ T ∧ i.val % 2 = k} ≤ w) :
    Nat.card T ≤ 2 * w := by
  classical
  let A := {i : Fin n // i ∈ T ∧ i.val % 2 = 0}
  let B := {i : Fin n // i ∈ T ∧ i.val % 2 = 1}
  let f : T → A ⊕ B := fun i ↦ if he : i.val.val % 2 = 0 then
    Sum.inl ⟨i.val,i.property,he⟩ else Sum.inr ⟨i.val,i.property,by omega⟩
  have hi : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    simpa [f,apply_dite (Sum.elim (Subtype.val : A → Fin n) (Subtype.val : B → Fin n))]
      using congrArg (Sum.elim (Subtype.val : A → Fin n) (Subtype.val : B → Fin n)) he
  calc
    Nat.card T ≤ Nat.card (A ⊕ B) := Nat.card_le_card_of_injective _ hi
    _ ≤ 2 * w := by rw [Nat.card_sum,two_mul]; exact Nat.add_le_add (h 0) (h 1)

theorem mixedLines : MixedLines := by
  classical
  intro n S
  constructor
  · apply by_parity
    intro k
    let I := {i : Fin n // i ∈ rows S ∧ i.val % 2 = k}
    choose b hb using fun i : I ↦ (show ∃ j, Mixed S i.val j from i.property.1)
    refine disjoint_bound S (fun i : I ↦ i.val) b hb ?_
    intro i j hn v hvi hvj
    exact hn (Subtype.ext (parity_eq (i.property.2.trans j.property.2.symm) hvi.1 hvj.1))
  · apply by_parity
    intro k
    let I := {j : Fin n // j ∈ cols S ∧ j.val % 2 = k}
    choose a ha using fun j : I ↦ (show ∃ i, Mixed S i j.val from j.property.1)
    refine disjoint_bound S a (fun j : I ↦ j.val) ha ?_
    intro i j hn v hvi hvj
    exact hn (Subtype.ext (parity_eq (i.property.2.trans j.property.2.symm) hvi.2 hvj.2))

end GroupOptimization.GeneralDeltaIP.Grid
