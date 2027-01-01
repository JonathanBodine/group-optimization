import GeneralDeltaChallenges.AstraWalksDifference
import GeneralDeltaIP.AstraWalks.Restriction

/-! # Large test spaces and ranks of individual blocks -/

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
open Module LinearMap
variable [Fintype P] {Y : ∀ b, Submodule K (Vector K side b)}
  {A B : Matrix P P K}

def blockAt (A : Matrix P P K) (side : P → Bool) (d e : Bool) :=
  A.submatrix (fun i : Side side d ↦ i.val) (fun j : Side side e ↦ j.val)

def large (side : P → Bool) (c : ℕ) (Y : ∀ b, Submodule K (Vector K side b)) :=
  ∀ d, Fintype.card (Side side d) ≤ finrank K (Y d) + c

def freeAt (Y : ∀ b, Submodule K (Vector K side b)) (x : Column K side) := x.2 ∈ Y x.1

theorem fromLin {W : Type} [Fintype W] (U : Submodule K (W → K)) :
    ∃ t : Matrix W (Fin (finrank K U)) K, range t.mulVecLin = U := by
  let g := U.subtype.comp (Module.finBasis K U).equivFun.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' g,?_⟩
  rw [← Matrix.toLin'_apply']
  simp [g,range_comp]

theorem viaSpaces {U W : Type} [Fintype U] [Fintype W] {s t : ℕ} (M : Matrix U W K)
    (E : Submodule K (U → K)) (F : Submodule K (W → K))
    (a : Fintype.card U ≤ finrank K E + s) (b : Fintype.card W ≤ finrank K F + t)
    (van : ∀ x ∈ E, ∀ y ∈ F, x ⬝ᵥ M *ᵥ y = 0) : M.rank ≤ s+t := by
  obtain ⟨X,u⟩ := fromLin E
  obtain ⟨Z,v⟩ := fromLin F
  rw [← u] at a
  rw [← v] at b
  rw [← u,← v] at van
  exact (rankRestriction M X Z s t a b).2 van

theorem pad_dot (x : Column K side) (y : P → K) :
    pad x ⬝ᵥ y = x.2 ⬝ᵥ (fun i ↦ y i.val) := by
  unfold dotProduct
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ side i = x.1)]
  have z (i : {i // ¬ side i = x.1}) : pad x i.val = 0 := dite_eq_right i.property
  simp only [z,zero_mul,sum_const_zero,add_zero]
  exact sum_congr rfl fun i _ ↦ by simp [pad,i.property]

theorem test_block (A : Matrix P P K) (x y : Column K side) :
    test A x y = x.2 ⬝ᵥ blockAt A side x.1 y.1 *ᵥ y.2 := by
  rw [test,pad_dot]
  apply congrArg (dotProduct x.2)
  funext i
  rw [mulVec,dotProduct_comm,pad_dot,dotProduct_comm]
  rfl

theorem rankBlock (size : large side c Y) (A : Matrix P P K) (d e : Bool)
    (h : ∀ x ∈ Y d, ∀ y ∈ Y e, test A ⟨d,x⟩ ⟨e,y⟩ = 0) :
    (blockAt A side d e).rank ≤ 2*c := by
  rw [two_mul]
  exact viaSpaces _ _ _ (size d) (size e) (by simpa only [test_block] using h)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports