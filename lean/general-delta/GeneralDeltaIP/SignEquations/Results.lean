import GeneralDeltaChallenges.SignEquations

/-! # Equivalence between sign tests and the homogeneous binary system -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Matrix Finset
open scoped Classical

private theorem bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) z

private theorem test_iff (p : ZMod 2 → Prop) (some : ∃ z, p z) (unique : ¬ (p 0 ∧ p 1))
    (t : ZMod 2) : p t ↔ t + (if p 0 then 0 else 1) = 0 := by
  by_cases h : p 0
  · have h' : ¬ p 1 := fun h1 ↦ unique ⟨h, h1⟩
    rcases bit_cases t with rfl | rfl <;> simp [h, h']
  have h' : p 1 := by
    obtain ⟨z, hz⟩ := some
    rcases bit_cases z with rfl | rfl
    · exact (h hz).elim
    exact hz
  rcases bit_cases t with rfl | rfl <;> simp [h, h', show (1 : ZMod 2) + 1 = 0 by decide]

private theorem row_iff {n : ℕ} {S : Finset (Fin n)} {T : labels n}
    {x : Fin n → ZMod 2} (ok : Admits S T x) (v : Fin n → ZMod 2) (a b : Fin n) :
    equation S T a b ⬝ᵥ Fin.cons 1 v = 0 ↔
      (a ∈ S → b ∈ S → a ≠ b → T a b (v a + v b)) := by
  unfold equation
  split
  · next forced =>
    obtain ⟨ha, hb, ne, unique⟩ := forced
    simp only [add_dotProduct, single_dotProduct, one_mul, Fin.cons_zero, Fin.cons_succ,
      mul_one, ha, hb, show (a ≠ b) = True from eq_true ne, true_implies]
    exact (test_iff (T a b) ⟨_, ok a ha b hb ne⟩ unique _).symm
  next free =>
    rw [zero_dotProduct, eq_self, true_iff]
    intro ha hb ne
    have both : T a b 0 ∧ T a b 1 := by_contra fun h ↦ free ⟨ha, hb, ne, h⟩
    rcases bit_cases (v a + v b) with h | h
    · rw [h]; exact both.1
    rw [h]; exact both.2

theorem equations_ok : Equations := by
  rintro n S T ⟨x, ok⟩ v
  rw [funext_iff, finProdFinEquiv.surjective.forall, Prod.forall]
  simp only [mulVec, equations, of_apply, Equiv.symm_apply_apply, Pi.zero_apply, row_iff ok]
  exact ⟨fun h a b ha hb ne ↦ h a ha b hb ne, fun h a ha b hb ne ↦ h a b ha hb ne⟩

end GroupOptimization.GeneralDeltaIP.SignTable
