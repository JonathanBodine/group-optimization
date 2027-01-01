import GeneralDeltaIP.AstraWalks.Coordinates
import GeneralDeltaIP.AstraWalks.DerivePair
import GeneralDeltaIP.FlowEquality.Joint

/-! # At most four objects vary in a wedge direction -/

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
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}

variable [Fintype P] [Algebra ℂ K] {d : Derivation ℂ K K}
  {x₀ y₀ z₀ w₀ : P → K}

theorem Motion.small (m : Motion d M N Y x₀ y₀ z₀ w₀) :
    space (Y.map d) ≤ plane K x₀ y₀ ⊔ plane K z₀ w₀ := by
  rintro _ ⟨v,rfl⟩
  rw [mulVecLin_apply,m.turn,sub_mulVec]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (wedge_in _ _ _))
    (Submodule.mem_sup_right (wedge_in _ _ _))

theorem Motion.hits (m : Motion d M N Y x₀ y₀ z₀ w₀)
    (h : basisChange M N Y u θ) (j : Fin 2) :
    let D := (pairCols M u * θ.map d).col j
    D ∈ plane K (M.col u) (M.col (mate u)) ∧
      D ∈ space Y ⊔ (plane K x₀ y₀ ⊔ plane K z₀ w₀) := by
  dsimp only
  rw [pair_value]
  exact ⟨plane_mem.mpr ⟨_,_,rfl⟩,change_in h d m.small
    (fun i ↦ Submodule.mem_sup_left (m.first i))
    (fun i ↦ Submodule.mem_sup_right (m.second i)) j⟩

theorem Motion.count (m : Motion d M N Y x₀ y₀ z₀ w₀)
    (θ : State J → Two K) (A : Finset (State J)) (l : Joint (space Y) M A)
    (rep : ∀ u ∈ A, basisChange M N Y u (θ u)) :
    (A.filter fun u ↦ (θ u).map d ≠ 0).card ≤ 4 := by
  let B := A.filter fun u ↦ (θ u).map d ≠ 0
  have k := l.mono (show B ⊆ A from filter_subset _ _)
  apply (k.loss (plane K x₀ y₀ ⊔ plane K z₀ w₀) _).trans
  · exact (dim_sum _ _).trans (Nat.add_le_add (dim_plane _ _) (dim_plane _ _))
  intro u h a
  exact (mem_filter.mp h).2 (change_zero (rep _ (mem_filter.mp h).1) d m.small
    (fun i ↦ Submodule.mem_sup_left (m.first i))
    (fun i ↦ Submodule.mem_sup_right (m.second i)) a)

theorem theta : Theta := by
  intro V I P G _ _ _ f p γ ψ g M N Y
  refine ⟨fun _ h ↦ theta_ex h,?_⟩
  intro K _ _ φ d a b a' b' t u
  have m := graph_motion γ ψ g φ d a b a' b' t u
  refine ⟨fun _ _ h j ↦ m.hits (grow_basis φ.toRingHom h) j,?_⟩
  intro A θ h r
  exact m.count (fun u ↦ (θ u).map φ) A (grow_joint φ.toRingHom _ _ _ h)
    (fun u z ↦ grow_basis φ.toRingHom (r u z))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports