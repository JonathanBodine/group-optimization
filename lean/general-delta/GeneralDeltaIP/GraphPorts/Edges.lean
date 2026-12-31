import GeneralDeltaIP.GraphPorts.Network

/-! # Realizing a step between signed positions

A step supplies an allowed transfer family with the imbalance of its
endpoints. After a reversible correction the family records exactly
the positive source and negative target, if present.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

open Finset Assembly StarRefinement Signed
open scoped Classical

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

variable {V : Type} [Fintype I] {A : I → Fin 3 → V}

def mark (b : Bool) (x : Token I) : I → Transfer :=
  fun i j ↦ if x = (b, i, j) then 1 else 0

theorem step (h : D.Valid (.graphic v G) K P) {x y : Token I}
    (edge : (graph D A).Adj x y) :
    ∃ t : I → Transfer, (∀ i, D.allow i (t i)) ∧
      (x.1 = true → D.Paid x.2.1 (t x.2.1)) ∧
      (∀ H, net A t H = H (A x.2.1 x.2.2) - H (A y.2.1 y.2.2)) ∧
      ∀ i, D.Free i (mark true x i - mark false y i - t i) := by
  obtain ⟨b, i, p⟩ := x
  obtain ⟨c, j, q⟩ := y
  simp only [graph] at edge
  rcases edge with ⟨rfl, rfl, rfl, paid⟩ | ⟨rfl, rfl, t, fr, eq⟩
  · refine ⟨single i (root p q), ?_, fun _ ↦ ?_, net_single i p q, ?_⟩
    · intro l
      by_cases he : i = l
      · subst l
        simpa [single] using paid.1
      simp [single, he, h.zero]
    · simpa [single] using paid
    intro l
    have same : mark true (true, i, p) l - mark false (false, i, q) l =
        single i (root p q) l := by
      funext r
      by_cases he : i = l
      · subst l
        simp [mark, single, root, eq_comm]
      simp [mark, single, he]
    rw [same, sub_self]
    exact ⟨h.zero l, by rw [neg_zero]; exact h.zero _⟩
  refine ⟨t, fun l ↦ (fr l).1, by simp, eq, fun l ↦ ?_⟩
  have nil : mark true (false, i, p) l - mark false (true, j, q) l = 0 := by
    funext r
    simp [mark]
  rw [nil, zero_sub]
  exact ⟨(fr l).2, by rw [neg_neg]; exact (fr l).1⟩

omit [Fintype I] in
/-- A paid summand cannot be cancelled by the remaining allowed transfers. -/
theorem paid_sum_ne {α : Type} (h : D.Valid (.graphic v G) K P)
    (i : I) (s : Finset α) (f : α → Transfer) (hf : ∀ j ∈ s, D.allow i (f j))
    {x : α} (hx : x ∈ s) (paid : D.Paid i (f x)) : ∑ j ∈ s, f j ≠ 0 := by
  intro zero
  rw [← add_sum_erase _ _ hx, add_eq_zero_iff_neg_eq] at zero
  apply paid.2
  rw [zero]
  exact allow_sum h i _ _ fun j hj ↦ hf j (mem_of_mem_erase hj)

end GroupOptimization.GeneralDeltaIP.Packing.GraphPorts
