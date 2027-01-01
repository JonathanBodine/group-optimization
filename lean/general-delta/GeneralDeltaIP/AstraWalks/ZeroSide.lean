import GeneralDeltaIP.AstraWalks.HeadStep
import GeneralDeltaIP.AstraWalks.Departed

/-! # Same-side leaf entries vanish in the pruned graph -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable [Fintype I] [Fintype P] {d : Bool}

omit [Fintype I] [Fintype P] in
theorem trim_access {U E : Type} [Fintype U] [Fintype E] [DecidableEq U] (d : E → Dart U)
    (c : E ⊕ U → ℂ) (base : ∀ v, c (.inr v) = 1) (O : Finset U)
    (u v : State U) (m : v.1 ∉ O) (n : (generic d (trim d O c))⁻¹ u v ≠ 0) :
    Access (directed d) {mate u} (both O) v := by
  have z : inv d (trim d O c) u v ≠ 0 := by
    unfold Equality.inv
    convert n using 6
  exact (trim_reach c base (arrived (mem_singleton_self (mate u))) z).toAccess m

theorem zero_side (h : separated f p side d X)
    (γ : Node I P → G) (χ : AddChar G ℂ) (i j : P) (e : side i = side j) :
    padded f p γ χ (dropSet f p side d X) i j = 0 := by
  let O := dropSet f p side d X
  by_cases m : Sum.inr j ∈ O
  · exact (deleted_zero f p γ χ O (leaf j) (leaf i) m (by simp [leaf,mate])).2
  by_contra n
  apply no_diagonal h e
  rw [step_directions]
  exact trim_access (dirs f p) (twist (toll f p γ) χ) (by simp [twist,charge]) O
    (leaf i) (leaf j) m n

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports