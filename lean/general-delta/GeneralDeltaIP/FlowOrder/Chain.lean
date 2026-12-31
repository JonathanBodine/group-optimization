import GeneralDeltaIP.FlowOrder.Step

/-! # Inserting singleton emissions without changing any visit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
variable {P Q : Finset (Fin n) → Prop}

def Chain (d : Space n) (k : ℕ) (P : Finset (Fin n) → Prop) :=
  Relation.ReflTransGen (fun A B ↦ Form d k A ∧ Form d k B ∧ P A ∧
    B ⊂ A ∧ ∃ u, A \ B ⊆ near d u)

theorem Chain.join (h : Chain d k P A B) (g : Chain d k P B C) : Chain d k P A C :=
  Relation.ReflTransGen.trans h g

theorem Chain.one (f : Form d k A) (g : Form d k B) (p : P A)
    (sub : B ⊆ A) (u : Fin n) (nearby : A \ B ⊆ near d u) : Chain d k P A B := by
  by_cases h : A ⊆ B
  · rw [Subset.antisymm h sub]
    exact .refl
  exact Relation.ReflTransGen.single ⟨f,g,p,⟨sub,h⟩,u,nearby⟩

theorem Chain.raise (h : Chain d k P A B) (le : k ≤ l) (imp : ∀ X, P X → Q X) :
    Chain d l Q A B := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨e.1.up le,e.2.1.up le,imp _ e.2.2.1,e.2.2.2⟩

theorem Chain.fill (f : Form d k A) (g : Form d k B)
    (h : ∀ X, B ⊆ X → X ⊆ A → P X) (sub : B ⊆ A) : Chain d (k+2) P A B := by
  let S (i : ℕ) := B ∪ A.filter fun x ↦ x.val < i
  have form (i) : Form d (k+2) (S i) := by
    by_cases hi : i < n
    · have eq : S i = B ∪ (A ∩ below ⟨i,hi⟩) := by ext; simp [S,below,Fin.lt_def]
      rw [eq]
      exact g.up.union (f.inter ((Form.low _).up (Nat.zero_le _)))
    have eq : S i = A := by
      unfold S
      rw [filter_true_of_mem (fun j _ ↦ by omega),union_eq_right.mpr sub]
    exact eq.symm ▸ f.up
  have go (i) (hi : i ≤ n) : Chain d (k+2) P (S i) B := by
    induction i with
    | zero =>
      rw [show S 0 = B by simp [S]]
      exact .refl
    | succ i ih =>
      refine Chain.join ?_ (ih (by omega))
      refine Chain.one (form _) (form _) (h _ subset_union_left
        (union_subset sub (filter_subset ..))) ?_ ⟨i,hi⟩ ?_
      · intro j hj
        simp [S] at *
        grind
      intro x hx
      obtain ⟨mem,out⟩ := mem_sdiff.mp hx
      simp [S] at mem out
      have eq : x = ⟨i,hi⟩ := Fin.ext (by simp; grind)
      simp [near,eq,d.self]
  simpa [S,union_eq_right.mpr sub] using go n le_rfl

end GroupOptimization.GeneralDeltaIP.Flow.Orders
