import OAI.Optimization.LinearProgramming.Recovery.LP

/-! Size of the inputs to the actual repeated subspace calls in Section 2.3. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery

open Matrix Presentation Geometry
open scoped Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d n : ℕ}

/-- All entries of both matrices in one presentation satisfy `P`. -/
def Presentation.entriesSatisfy (u : Presentation K n) (P : K → Prop) : Prop :=
  (∀ i j, P (u.equations i j)) ∧ ∀ i j, P (u.output i j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Presentation.restrict_entries {u : Presentation K n} {P : K → Prop} (h : u.entriesSatisfy P)
    (hz : P 0) (s : Finset (Fin n)) : (u.restrict s).entriesSatisfy P := by
  refine ⟨?_,h.2⟩
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · change P (Fin.append (fun r a => u.equations r a) (fun k => if k ∈ s then 0 else u.output k)
        (Fin.castAdd n k) j)
    rw [Fin.append_left]; exact h.1 k j
  · change P (Fin.append (fun r a => u.equations r a) (fun k => if k ∈ s then 0 else u.output k)
        (Fin.natAdd u.rows k) j)
    rw [Fin.append_right]
    by_cases hk : k ∈ s
    · simp only [ite_eq_left hk]; exact hz
    · simp only [ite_eq_right hk]; exact h.2 k j

end Recovery
end LinearProgramming
end Optimization
end OAI
