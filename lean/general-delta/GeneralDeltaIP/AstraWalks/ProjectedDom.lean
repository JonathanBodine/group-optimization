import GeneralDeltaIP.AstraWalks.Dominated
import GeneralDeltaIP.AstraWalks.RoundRank
import GeneralDeltaIP.FlowEquality.PlaneCut

/-! # Combining a rank certificate and the dominator cut -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Flow.Equality
open Finset Matrix Module
open scoped Classical
open private cover from GeneralDeltaIP.FlowEquality.PlaneCut

theorem projected_dom {V I U : Type} [Fintype V] [Fintype I] [Fintype U] (f : I → Dart V)
    (p d : ℕ) (s : U → State V) (W : Submodule (Fn V I) (U → Fn V I))
    (pack : ∀ A, Covers (Edge (directed f)) A →
      ∃ X ⊆ A, X.card ≤ p ∧ Pairs (Edge (directed f)) (A \ X))
    (dim : finrank (Fn V I) W ≤ d) :
    let P := (generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) id
    let S := univ.image s
    ∃ X : Finset V, X.card ≤ 4*(d+p)^2+8*(d+p)+2 ∧
      ∀ e, ¬ Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e)) →
        Access (directed f) S (both X) (leftEnd f e) →
        Access (directed f) S (both X) (rightEnd f e) →
          ∃ w, Dom (directed f) S (both X) w (leftEnd f e) ∧
            Dom (directed f) S (both X) w (rightEnd f e) := by
  let P := (generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) id
  let bad := fun e ↦ ¬Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e))
  have small (A) (wrong : ∀ e ∈ A, bad e) (_ : (ends f A).card = 2*A.card)
      (joined : Joins (directed f) (univ.image s) (ends f A) (2*A.card)) :
      A.card ≤ d+p := by
    let T := ends f A
    let t : T → State V := Subtype.val
    have eq : univ.image t = ends f A := by
      ext x
      simp [t,T]
    rw [← eq] at joined
    have lower := rank_of_round f p _ (fun _ ↦ 1) s t pack (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) joined
    obtain ⟨Q,_,inc,size⟩ := cover W f P A wrong
    have le : ((generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) t).rank ≤ finrank _ Q :=
      Submodule.finrank_mono (space_le _ (fun i ↦ inc _ i.property))
    omega
  exact dominated f (univ.image s) bad (d+p) small

end GroupOptimization.GeneralDeltaIP.Flow.Equality
