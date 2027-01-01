import GeneralDeltaChallenges.AstraWalksDifference
import GeneralDeltaIP.AstraWalks.TrimVars

/-! # Specializing more transition variables -/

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
variable [Fintype I] [Fintype P]

theorem padded_empty (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) : padded f p γ χ ∅ = responseAt f p γ χ := by
  have h : trim (dirs f p) ∅ (twist (toll f p γ) χ) = twist (toll f p γ) χ := by
    funext e
    cases e <;> simp [trim]
  rw [padded,h]
  rfl

theorem trimMore (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O R : Finset (I ⊕ P)) :
    (Equality.poly (dirs f p) (trim (dirs f p) O (twist (toll f p γ) χ))).map
      (zeta ℂ (affected f p R)) = cutT f p γ χ (O ∪ R) := by
  rw [Equality.poly,adjacency_map,cutT,generic_eq]
  congr 1
  funext e
  rw [map_mul,eval_X,eval_C,map_mul]
  cases e with
  | inl e =>
    have h : Sum.inl e ∈ affected f p R ↔ e.val.1.1 ∈ R ∨ e.val.2.1 ∈ R := by
      constructor
      · rintro ⟨j,k,n⟩
        obtain rfl := Sum.inl.inj k
        exact n
      exact fun n ↦ ⟨e,rfl,n⟩
    simp only [h,trim,dirs,mate,mem_union]
    by_cases m : e.val.1.1 ∈ R ∨ e.val.2.1 ∈ R
    · rcases m with m|m <;> simp [m]
    by_cases n : e.val.1.1 ∈ O ∨ e.val.2.1 ∈ O <;> simp [not_or.mp m,n]
  | inr => simp [affected,trim]

theorem more (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ)
    (O R : Finset (I ⊕ P)) (i j) :
    evaluates (affected f p R) (padded f p γ χ O i j) (padded f p γ χ (O ∪ R) i j) := by
  change evaluates _ ((cutT f p γ χ O)⁻¹ (leaf i) (leaf j))
    ((cutT f p γ χ (O ∪ R))⁻¹ (leaf i) (leaf j))
  rw [← trimMore]
  exact eval_inv _ (unit_cut f p γ χ O) (by rw [trimMore]; exact unit_cut ..) _ _

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports