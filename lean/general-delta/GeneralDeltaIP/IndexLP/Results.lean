import GeneralDeltaChallenges.FiniteLP

/-! # Certificates on arbitrary finite index types

Number the constraints and variables independently. The integer
primal and dual scales stay fixed when pulling the answer back.
Each numbered matrix supplies its own finite coefficient bound.
-/

namespace GroupOptimization.GeneralDeltaIP.FiniteLP

open Finset Matrix

variable {I J : Type} {m n : ℕ}

def Problem.reindex (P : Problem I J) (e : Fin m ≃ I) (f : Fin n ≃ J) :
    Problem (Fin m) (Fin n) :=
  ⟨P.A.submatrix e f, P.b ∘ e, P.c ∘ f⟩

def Witness.reindex (Z : Witness (Fin m) (Fin n)) (e : Fin m ≃ I) (f : Fin n ≃ J) :
    Witness I J :=
  ⟨Z.p, Z.q, Z.x ∘ f.symm, Z.y ∘ e.symm⟩

variable [Fintype J] {P : Problem I J}

private theorem transfer {R : Type} [Semiring R] (f : Fin n ≃ J)
    (a : J → R) (x : Fin n → R) :
    (a ∘ f) ⬝ᵥ x = a ⬝ᵥ (x ∘ f.symm) := by
  unfold dotProduct
  exact Fintype.sum_equiv f _ _ fun i ↦ by simp

theorem Problem.Ok.reindex (h : P.Ok) (e : Fin m ≃ I) (f : Fin n ≃ J) :
    (P.reindex e f).Ok := by
  obtain ⟨⟨x, feasible⟩, bounded⟩ := h
  constructor
  · refine ⟨x ∘ f, fun i ↦ ?_⟩
    exact (f.sum_comp (fun j ↦ (P.A (e i) j : ℚ) * x j)).trans_le (feasible (e i))
  intro z recession
  apply (transfer f (fun j ↦ (P.c j : ℚ)) z).trans_le
  apply bounded
  intro i
  obtain ⟨k, rfl⟩ := e.surjective i
  exact (transfer f (fun j ↦ (P.A (e k) j : ℚ)) z).symm.trans_le (recession k)

theorem Problem.unindex [Fintype I] (e : Fin m ≃ I) (f : Fin n ≃ J) {Z : Witness (Fin m) (Fin n)}
    (h : (P.reindex e f).Cert Z) : P.Cert (Z.reindex e f) := by
  refine ⟨h.pos, h.denom, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    exact (transfer f (P.A (e k)) Z.x).symm.trans_le (h.primal k)
  · exact fun i ↦ h.nonneg (e.symm i)
  · funext j
    obtain ⟨k, rfl⟩ := f.surjective j
    exact (transfer e (P.Aᵀ (f k)) Z.y).symm.trans (congrFun h.dual k)
  change (Z.q : ℤ) * (P.c ⬝ᵥ (Z.x ∘ f.symm)) = (Z.p : ℤ) * (P.b ⬝ᵥ (Z.y ∘ e.symm))
  rw [← transfer, ← transfer]
  exact h.tight

theorem optimalPairOfProgram : Program → OptimalPair := by
  intro program I J _ _ P ok
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let Q := P.reindex e f
  let B := univ.sup fun i ↦ univ.sup fun j ↦ (Q.A i j).natAbs.size
  have small : Q.Small B := by
    intro i j
    exact (le_sup (f := fun j ↦ (Q.A i j).natAbs.size) (mem_univ j)).trans
      (le_sup (f := fun i ↦ univ.sup fun j ↦ (Q.A i j).natAbs.size) (mem_univ i))
  obtain ⟨_, _, _, run⟩ := program B
  obtain ⟨_, _, _, _, _, _, Z, cert, _⟩ := run Q small (ok.reindex e f)
  exact ⟨Z.reindex e f, Problem.unindex e f cert⟩

end GroupOptimization.GeneralDeltaIP.FiniteLP
