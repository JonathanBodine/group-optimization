import GeneralDeltaChallenges.Profile
import GeneralDeltaIP.Record.Basic

/-! # Finitely many profiles at fixed cap and trace rank

The comparison cost is at most the input trace rank. The comparison
records have bound one, and the trace pairs form a subspace of a fixed
finite binary space. These bounds hold across all choices of labels.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Panel

theorem datum_finite (t b : ℕ) :
    {d : Datum t b | ∃ (X : Type) (P : Panel X t), d ∈ P.candidates b}.Finite := by
  have h : (Set.univ :
      Set (Submodule (ZMod 2) ((Fin t → ZMod 2) × (Fin b → ZMod 2)))).Finite :=
    Set.finite_univ
  refine ((Set.finite_Iic t).prod ((bounded_records 1 b).prod h)).subset ?_
  rintro _ ⟨X,P,R,hR,hcost,rfl⟩
  exact ⟨hcost,⟨X,R,hR,rfl⟩,Set.mem_univ _⟩

theorem profile_finite (D t : ℕ) :
    {r : Profile t | ∃ (X : Type) (P : Panel X t), P.Bounded D ∧ P.profile = r}.Finite := by
  have hf := Set.Finite.pi (fun b : Fin (4 * t + 1) ↦ (datum_finite t b.val).powerset)
  refine ((bounded_records D t).prod hf).subset ?_
  rintro _ ⟨X,P,hP,rfl⟩
  exact ⟨⟨X,P,hP,rfl⟩,fun _ _ _ hd ↦ ⟨X,P,hd⟩⟩

theorem profileFinite : ProfileFinite := profile_finite

end GroupOptimization.GeneralDeltaIP.Panel
