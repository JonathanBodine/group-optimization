import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.StableSets.SimultaneousStableSetsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

open oddCyclePackingLP_aux_Proof
open stableSetsWithPackingCertificate_aux_data
open simultaneousStableSets_aux_data

/-- Theorem 15.3 (Simultaneous lists of stable sets). A strongly polynomial list
serves all bounded-arity labels and targets. Given an explicit query, a strongly
polynomial algorithm returns an optimum or reports infeasibility. -/
theorem simultaneousStableSets (q g ν : ℕ) (hg : 1 ≤ g) (hν : 1 ≤ ν) :
    ∃ (list solve : Program) (d e : ℕ), ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → ℤ),
      OddPackingAtMost H q →
      (StrongRun list d e n (graphInput H p) fun out ↦
        ∃ xs : List (Finset (Fin n)), out = .ofList .mask xs ∧ xs.length ≤ (n + 2)^d ∧
          (∀ X ∈ xs, H.IsIndepSet ↑X) ∧
          ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
            ∀ ψ : Finset (Fin n) → G, AritySum ν (fun i X ↦ i ∈ X) ψ →
              ListsMaxima xs (fun X ↦ H.IsIndepSet ↑X) (weight p) ψ) ∧
      ∀ {G : Type} [AddCommGroup G] {m l : ℕ} (a : Fin m ≃ G) (f : Fin l → Term n G) (r : G),
        m ≤ g → (∀ j, (f j).arity ≤ ν) →
        StrongRun solve d e (n + l)
          (.pair (graphInput H p) (.pair (.fixedTable a)
            (.pair (.vec l fun i ↦ (f i).input a) (.groupIndex a r))))
          (StableReply H p (fun X ↦ ∑ j, (f j).eval X) r) := by
  obtain ⟨list,solve,d,e,run⟩ := simultaneousStableSets_aux_programs q g ν hg hν
  exact ⟨.code list,.code solve,d,e,run⟩

end GroupOptimization.DeltaModularIP.StableBox
end
