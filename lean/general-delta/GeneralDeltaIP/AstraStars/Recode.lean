import GeneralDeltaIP.AstraStars.Node

/-! # Recoding a dual wing. Test the two nonzero coordinate readings. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open GroupSFM.Machine Binary PortChart Paper.S4 Paper.S4.Center
open Paper.S4.Pruning (Tree)
open scoped Classical

variable {e n m k : ℕ}

open Matrix BinaryCode

namespace Recode

def word (d : ℕ) (a b : Bin) : Triple :=
  ![if 0 < d then a else 0,if 1 < d then b else 0,if d = 2 then a+b else 0]

theorem port_pair (d : ℕ) (le : d ≤ 2) (x t : Triple) (h : allowed d x) :
    x ⬝ᵥ t = x 0 * zeta d t 0 + x 1 * zeta d t 1 := by
  rcases h with ⟨a,b,c⟩
  interval_cases d <;> simp [zeta,dotProduct,Fin.sum_univ_three] at *
  · simp [a,b,c]
  · simp [b,c]
  rw [c]
  ring

theorem tests (d : ℕ) (le : d ≤ 2) (t : Triple) :
    word d (word d 1 0 ⬝ᵥ t) (word d 0 1 ⬝ᵥ t) = zeta d t := by
  ext i
  interval_cases d <;> fin_cases i <;> simp [word,zeta,dotProduct,Fin.sum_univ_three]
  exact (by decide : ∀ a b c : Bin, a + c + (b + c) = a + b) _ _ _

theorem classify (x : Triple) (h : allowed 2 x) (ne : x ≠ 0) :
    x = ![1,0,1] ∨ x = ![0,1,1] ∨ x = ![1,1,0] := by
  have form : x = ![x 0,x 1,x 0 + x 1] := by
    ext i
    fin_cases i
    · rfl
    · rfl
    exact h.2.2.trans (ite_eq_left rfl)
  have bit : ∀ a : Bin, a = 0 ∨ a = 1 := by decide
  rcases bit (x 0) with a|a <;> rcases bit (x 1) with b|b <;> rw [form,a,b]
  · exact (ne (by rw [form,a,b]; decide)).elim
  · exact .inr (.inl rfl)
  · exact .inl rfl
  exact .inr (.inr rfl)

theorem order (x y : Triple) (a : allowed 2 x) (b : allowed 2 y)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) :
    ∃ π : Equiv.Perm (Fin 3), x ∘ π = word 2 1 0 ∧ y ∘ π = word 2 0 1 := by
  rcases classify x a nx with rfl|rfl|rfl <;>
    rcases classify y b ny with rfl|rfl|rfl <;> try exact (ne rfl).elim
  · exact ⟨Equiv.refl _,rfl,rfl⟩
  · exact ⟨Equiv.swap 0 2,by decide⟩
  · exact ⟨Equiv.swap 0 1,by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2),by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),by decide⟩
  exact ⟨Equiv.swap 1 2,by decide⟩

theorem align {d : ℕ} (le : d ≤ 2) (x y : Triple) (a : allowed d x) (b : allowed d y)
    (nx : x = 0 ↔ word d 1 0 = 0) (ny : y = 0 ↔ word d 0 1 = 0)
    (ne : x = y ↔ word d 1 0 = word d 0 1) :
    ∃ π : Equiv.Perm (Fin 3), (d ≤ 1 → π = Equiv.refl _) ∧
      x ∘ π = word d 1 0 ∧ y ∘ π = word d 0 1 := by
  interval_cases d
  · exact ⟨Equiv.refl _,fun _ ↦ rfl,(nx.mpr (by decide)).trans (by decide),
      (ny.mpr (by decide)).trans (by decide)⟩
  · refine ⟨Equiv.refl _,fun _ ↦ rfl,?_,(ny.mpr (by decide)).trans (by decide)⟩
    have x1 := a.2.1 le_rfl
    have x2 := a.2.2.trans (ite_eq_right (by decide : (1:ℕ) ≠ 2))
    have x0 : x 0 ≠ 0 := by
      intro h
      exact (by decide : word 1 1 0 ≠ 0) (nx.mp (by ext i; fin_cases i <;> assumption))
    ext i
    fin_cases i
    · exact (by decide : ∀ z : Bin, z ≠ 0 → z = 1) _ x0
    · exact x1
    exact x2
  obtain ⟨π,e⟩ := order x y a b (mt nx.mp (by decide)) (mt ny.mp (by decide)) (mt ne.mp (by decide))
  exact ⟨π,by simp,e⟩

end Recode

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
