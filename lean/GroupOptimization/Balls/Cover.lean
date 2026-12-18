import GroupOptimization.Balls.Reach

/-!
# Output and quantitative contract for the two-ball subroutine

The input to the search does not include the family of sets or any of
the walks. Count occurrences in lists, including parallel arcs and
repetitions. The extra m in C allows even open walks.
-/

namespace GroupOptimization.Balls

open GainGraphs Finset
open scoped Classical

variable {V E A G U : Type*}

def Cross (W : GainMultidigraph V A U) (S : Finset V) (a : A) :=
  ¬ (W.tail a ∈ S ↔ W.head a ∈ S)

noncomputable def num (xs : List A) (F : A → Prop) : ℕ :=
  (xs.filter fun a ↦ decide (F a)).length

@[simp] theorem num_nil (F : A → Prop) : num [] F = 0 := rfl

@[simp] theorem num_cons (a : A) (xs : List A) (F : A → Prop) :
    num (a :: xs) F = (if F a then 1 else 0) + num xs F := by
  by_cases h : F a <;> simp [num,h, Nat.add_comm]

@[simp] theorem num_append (xs ys : List A) (F : A → Prop) :
    num (xs ++ ys) F = num xs F + num ys F := by simp [num]

theorem num_mono {xs : List A} {F H : A → Prop} (h : ∀ a ∈ xs, F a → H a) :
    num xs F ≤ num xs H := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [num_cons,num_cons]
    refine Nat.add_le_add ?_ (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    have ha := h a List.mem_cons_self
    split_ifs <;> first | omega | tauto

theorem num_zero {xs : List A} {F : A → Prop} (h : ∀ a ∈ xs, ¬ F a) :
    num xs F = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [num_cons, ite_eq_right (h a List.mem_cons_self), zero_add]
    exact ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)

def PackingBound (B : Set (Finset V)) (m : ℕ) :=
  ∀ t (f : Fin t → Finset V), (∀ i, (f i).Nonempty ∧ f i ∈ B) →
    Pairwise (fun i j ↦ Disjoint (f i) (f j)) → t < m

def Fitted (D : GainMultidigraph V E G) (d : E → ℚ)
    (W : GainMultidigraph V A U) (w : A → ℚ) (xs : List A) : Prop :=
  ∀ a ∈ xs, 0 ≤ w a ∧ (w a ≤ δ →
    ∃ e, D.tail e = W.tail a ∧ D.head e = W.head a ∧ d e ≤ w a)

variable [AddCommGroup G]

end GroupOptimization.Balls
