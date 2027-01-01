import GeneralDeltaChallenges.AstraWalksTests

/-! # A simultaneous kernel of test functionals on one side -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {side : P → Bool} {K : Type} [Field K] {ρ : G}

def extendBy (K : Type) [Field K] (side : P → Bool) (b : Bool) :
    Vector K side b →ₗ[K] (P → K) where
  toFun x := pad ⟨b,x⟩
  map_add' x y := by ext i; by_cases h : side i = b <;> simp [pad,h]
  map_smul' c x := by ext i; by_cases h : side i = b <;> simp [pad,h]

variable [Fintype P] {J : Type} [Fintype J]

def constrain (B : J → Matrix P P K) (U : List (Column K side)) (b : Bool) :
    Vector K side b →ₗ[K] (J × Fin U.length → K) where
  toFun x j := pad (U.get j.2) ⬝ᵥ B j.1 *ᵥ extendBy K side b x
  map_add' x y := by ext j; simp [mulVec_add,dotProduct_add]
  map_smul' c x := by ext j; simp [mulVec_smul,dotProduct_smul]

theorem free_vectors (B : J → Matrix P P K) (U : List (Column K side)) :
    ∃ Y : ∀ b, Submodule K (Vector K side b),
      (∀ b, Fintype.card (Side side b) ≤
        Module.finrank K (Y b) + Fintype.card J * U.length) ∧
      ∀ x : Column K side, x.2 ∈ Y x.1 → Free (fun j ↦ test (B j)) U x := by
  refine ⟨fun b ↦ LinearMap.ker (constrain B U b),?_,?_⟩
  · intro b
    let g := constrain B U b
    have h := g.finrank_range_add_finrank_ker
    have r := (LinearMap.range g).finrank_le
    rw [Module.finrank_pi] at h r
    rw [Fintype.card_prod,Fintype.card_fin] at r
    change Fintype.card (Side side b) ≤ Module.finrank K (LinearMap.ker g) + _
    omega
  rintro ⟨b,x⟩ m j y n
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp n
  exact congrFun (LinearMap.mem_ker.mp m) (j,i)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
