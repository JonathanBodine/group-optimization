import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.FiniteRun

noncomputable section
namespace GroupOptimization
namespace GroupConstrainedIP

open GroupSFM.Machine IP Polyhedra Circuits FiniteBox

/-- Corollary E.4 (Finite intervals and improving directions).
Preprocess either presentation, scaling an improving ray in the original coordinates
as in Appendix E.3 if the relaxation is unbounded. Restrict the search to intervals of
width at most 2NmD, preserving feasibility and an optimum of the working objective.
For fixed D or a polynomially bounded index D, one program per case handles both
presentations and all groups. The time and register-width degrees are computable
functions of m = |G|. Only the coefficient C may depend on the individual group. -/
theorem finiteIntervals :
    (∀ D : ℕ, 1 ≤ D →
      ∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
        ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
        ∀ (basis : Bool) (I : Presentation basis),
          Restricts G false p (d I.L.m) (e I.L.m) D I C) ∧
    -- The same program reads D for every polynomial range. Count D in the dimension sum.
    (∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (D : ℕ) (basis : Bool) (I : Presentation basis),
        1 ≤ D → Restricts G true p (d I.L.m) (e I.L.m) D I C) := by
  constructor
  · intro D _
    obtain ⟨q,d,e,h⟩ := Intervals.Data.run false D
    refine ⟨q, fun _ ↦ d, fun _ ↦ e, .const d, .const e, fun _ _ _ ↦ ⟨1, ?_⟩⟩
    intro β I _ hi hx hm
    exact h ⟨β,I,D,rfl,hi,hx,hm⟩
  obtain ⟨q,d,e,h⟩ := Intervals.Data.run true 0
  refine ⟨q, fun _ ↦ d, fun _ ↦ e, .const d, .const e, fun _ _ _ ↦ ⟨1, ?_⟩⟩
  intro D β I _ _ hi hx hm
  exact h ⟨β,I,D,trivial,hi,hx,hm⟩

end GroupConstrainedIP

end GroupOptimization
