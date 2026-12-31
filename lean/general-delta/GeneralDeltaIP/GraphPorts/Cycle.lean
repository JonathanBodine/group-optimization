import GeneralDeltaIP.GraphPorts.Edges

/-! # Lifting an alternating cycle to a feasible graphic vector

Adding the edge witnesses telescopes every potential difference.
A positive token supplies a paid summand. After correction the trace
at each position is the difference of its two token indicators.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.GraphPorts

open Finset Assembly StarRefinement Signed
open scoped Classical

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

variable [Fintype I]

def ends (D : Ports I a n) (G : Graph v a) := fun i ↦ endpoint G (D.slot i)

def record (S : Finset (Token I)) (i : I) : Transfer :=
  (∑ u ∈ S, mark true u i) - ∑ u ∈ S, mark false u i

theorem cycle_vector (h : D.Valid (.graphic v G) K P)
    {S : Finset (Token I)} (ne : S.Nonempty) (f : Token I → Token I)
    (perm : S.image f = S)
    (edge : ∀ u ∈ S, (graph D (ends D G)).Adj u (f u)) :
    ∃ z, D.Feasible (.graphic v G) z ∧
      ∀ i, D.Free i (record S i - D.read z i) := by
  have reindex {α : Type} [AddCommMonoid α] (g : Token I → α) :
      ∑ u ∈ S, g (f u) = ∑ u ∈ S, g u := by
    have inj : Set.InjOn f S := card_image_iff.mp (congrArg Finset.card perm)
    rw [← sum_image inj, perm]
  obtain ⟨u, hu, pos⟩ : ∃ u ∈ S, u.1 = true := by
    obtain ⟨u, hu⟩ := ne
    rcases edge u hu with l|r
    · exact ⟨u, hu, l.1⟩
    exact ⟨f u, perm ▸ mem_image_of_mem f hu, r.2.1⟩
  choose! t allowed paid flow correct using fun j hj ↦ step h (edge j hj)
  have allow (i) : D.allow i ((∑ j ∈ S, t j) i) := by
    rw [Finset.sum_apply]
    exact allow_sum h i _ _ fun j hj ↦ allowed j hj i
  obtain ⟨z, hz⟩ := assemble h _ allow
  refine ⟨z, ⟨?_, by rw [hz]; exact allow, u.2.1, ?_⟩, ?_⟩
  · rw [balance h]
    intro H
    change net (ends D G) (D.read z) H = 0
    rw [hz, net_sum, sum_congr rfl (fun j hj ↦ flow j hj H), sum_sub_distrib]
    exact sub_eq_zero.mpr (reindex (fun j ↦ H (ends D G j.2.1 j.2.2))).symm
  · rw [hz, Finset.sum_apply]
    exact paid_sum_ne h _ _ _ (fun j hj ↦ allowed j hj _) hu (paid u hu pos)
  intro i
  have fr := free_sum h i S (fun j ↦ mark true j i - mark false (f j) i - t j i)
    (fun j hj ↦ correct j hj i)
  rw [sum_sub_distrib, sum_sub_distrib, reindex (fun j ↦ mark false j i)] at fr
  rw [hz, Finset.sum_apply]
  exact fr

end GroupOptimization.GeneralDeltaIP.Packing.GraphPorts
