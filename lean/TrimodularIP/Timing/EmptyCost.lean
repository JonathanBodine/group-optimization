import TrimodularIP.Timing.DirectCode

/-! # Zero solutions for the two empty cost arrays of §2.1 -/

namespace GroupOptimization.TrimodularIP.Label

open Matrix Polyhedra IP GroupSFM.Machine

theorem zeroDirect {m n : ℕ} (P : Label (Fin m) n) (w : Fractions n)
    (hn : n = 0) (ht : P.target = 0) :
    P.directAccepts w (.ipAnswer (IP.Answer.optimal (0 : Vec ℤ n))) := by
  subst n
  refine ⟨.optimal 0,rfl,⟨?_,?_,?_,?_⟩,fun y _ ↦ ?_⟩
  · simp
  · simp
  · simp
  · simp [ht]
  rw [Subsingleton.elim y 0]

/-- The secondary weight also vanishes when there are no positions. -/
theorem zeroPrice {m n : ℕ} (P : Label (Fin m) n) (w : Fractions m)
    (hm : m = 0) (ht : P.target = 0) :
    P.accepts w (.ipAnswer (IP.Answer.optimal (0 : Vec ℤ n))) := by
  subst m
  refine ⟨some 0,rfl,⟨?_,?_,?_,?_⟩,fun y _ ↦ ?_⟩
  · simp
  · simp
  · simp
  · simp [ht]
  simp [dotProduct,weight]

end GroupOptimization.TrimodularIP.Label
