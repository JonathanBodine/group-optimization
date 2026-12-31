import GeneralDeltaChallenges.SquareTestSpokes
import GeneralDeltaIP.SquareTestFaces.Results

/-! # Prefix sums on the first side of a grounded wheel -/

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Relations Finset
open scoped Classical

variable {n : ℕ} {J : Type}

private theorem frontStep (t : Fin (n+1)) :
    front t.succ = front t.castSucc + Pi.single (slot 0 t) 1 := by
  have pos : (slot 0 t).val = t.val := by simpa using (rimLabels.2 0 t).2.2
  funext j
  by_cases eq : j = slot 0 t
  · subst j
    simp [front, pos]
  · have ne : j.val ≠ t.val := fun e ↦ eq (Fin.ext (e.trans pos.symm))
    simp only [front, Fin.val_succ, Fin.val_castSucc, Pi.add_apply,
      Pi.single_eq_of_ne eq, add_zero]
    split_ifs <;> first | rfl | omega

theorem prefixValue : PrefixValue := by
  intro n x i
  induction i using Fin.induction with
  | zero =>
    have eq : front (0 : Fin (n+2)) = 0 := funext fun j ↦ by simp [front]
    rw [eq, zero_dotProduct, CharTwo.add_self_eq_zero]
  | succ t ih =>
    rw [frontStep, add_dotProduct, ih, single_dotProduct, one_mul,
      Function.comp_apply, (rimLabels.2 0 t).1]
    exact (by decide : ∀ a b c : ZMod 2, a + b + (a - c) = c + b) _ _ _

private theorem readTop (x : Bits (Grid.Vertex (n+1))) (m : Bits (Fin (n+2))) :
    transpose front m ⬝ᵥ (Grid.difference (n+1) x ∘ rimEdge) =
      m ⬝ᵥ (fun i ↦ x (i,0) + x (0,0)) := by
  have eq : (fun i ↦ x (i,0) + x (0,0)) =
      (fun i ↦ front i ⬝ᵥ (Grid.difference (n+1) x ∘ rimEdge)) :=
    funext fun i ↦ (prefixValue x i).symm
  rw [eq]
  simp only [dotProduct, transpose, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem ground : Ground := by
  intro n J M
  let label : (J ⊕ Fin (n+2)) ⊕ Grid.Edge (n+1) → J ⊕ Fin (n+2) ⊕ Grid.Edge (n+1) :=
    Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  let norm := fun (x : Bits (Grid.Vertex (n+1))) v ↦ x v + x (0,0)
  have read (x : Bits (Grid.Vertex (n+1))) :
      wheel M (norm x) ∘ label = around (prepare M) x := by
    funext e
    rcases e with (j | t) | e
    · exact (readTop x (M j)).symm
    · exact (prefixValue x t).symm
    · change Grid.difference (n+1) (norm x) e = Grid.difference (n+1) x e
      cases e <;> simp [Grid.difference, norm]
  refine ⟨{Sum.inr (.inl 0)}, label, ?_, ?_⟩
  · intro x pin
    have hz : x (0,0) = 0 := pin _ rfl
    have eq : norm x = x := funext fun _ ↦ by simp [norm, hz]
    exact ⟨x, by simpa only [eq] using read x⟩
  · intro x
    refine ⟨norm x, ?_, read x⟩
    rintro e rfl
    exact CharTwo.add_self_eq_zero _

end GroupOptimization.GeneralDeltaIP.SquareTest
