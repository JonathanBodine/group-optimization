import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions
import GroupOptimization.DeltaModularIP.Shared.FiniteLP.OptionalLP

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace cutwidthAndBalancing_aux_round

open Finset Shared GroupSFM

variable {n m k : ℕ} {H : SignedGraph (Fin n) (Fin m)}

/-- Antisymmetric potentials on the two copies of each vertex. The edge variables
measure twice the lengths, so the Lipschitz inequalities have ternary coefficients. -/
abbrev Rows (n m : ℕ) := Fin n ⊕ (Fin n × Fin m × Bool)

abbrev Cols (n m : ℕ) := Fin m ⊕ (Fin n × Fin n)

variable {Z : FiniteLP.Witness (Rows n m) (Cols n m)}

section

open GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {H : ∀ i, SignedGraph (Fin (n i)) (Fin (m i))}
    {Z : ∀ i, FiniteLP.Witness (Rows (n i) (m i)) (Cols (n i) (m i))}

lemma inputCode (h : SP E (fun i ↦ graphInput (H i))) :
    SP E (fun i ↦ .integerMatrix (H i).incidence) := by
  refine h.fst.vec fun _ l v ↦ (h.snd.len.pull l).vector fun D r e ↦ ?_
  have a := (h.snd.pull (r.trans l)).get (i := fun i ↦ i.2) e
  have u := (v.pull r).eqFin (j := fun i : Steps (fun u : Steps n ↦ m u.1) ↦ (H i.1.1).left i.2) a.fst.fst
  have w := (v.pull r).eqFin (j := fun i : Steps (fun u : Steps n ↦ m u.1) ↦ (H i.1.1).right i.2) a.fst.snd
  have one := Run.oneQ D
  have p := u.iteQ (a.snd.fst.iteQ one.negQ one) (Run.zeroQ D)
  have q := w.iteQ (a.snd.snd.iteQ one.negQ one) (Run.zeroQ D)
  refine (p.addQ q).congr fun ⟨⟨i,v⟩,e⟩ ↦ ?_
  rcases Int.units_eq_one_or ((H i).ε e) with he|he <;>
    rcases Int.units_eq_one_or ((H i).ε' e) with he'|he' <;>
    simp [SignedGraph.incidence,he,he',apply_ite Int.cast]

end
end cutwidthAndBalancing_aux_round
end GroupOptimization.DeltaModularIP
end
