import GeneralDeltaIP.AstraWalks.Frame

/-! # Subtracting two skew responses -/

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

variable [Fintype U] [Algebra ℂ K]

omit [Fintype U] [Algebra ℂ K] in
theorem skew_response (g : P → K) (l : P → U) (A B : Matrix U U K)
    (a : Aᵀ = -A) (b : Bᵀ = -B) :
    let M := rowsAt 1 l A
    let N := rowsAt g l B
    (responseDiff g l M N)ᵀ = -responseDiff g l M N := by
  intro M N
  ext i j
  have e : A (l j) (l i) = -A (l i) (l j) := congrArg (fun C ↦ C (l i) (l j)) a
  have h : B (l j) (l i) = -B (l i) (l j) := congrArg (fun C ↦ C (l i) (l j)) b
  simp [responseDiff,M,N,rowsAt,rescale,e,h]
  ring

theorem response_motion (g : P → K) (l : P → U) (A B : Matrix U U K)
    (sk : Aᵀ = -A) (tk : Bᵀ = -B) (d : Derivation ℂ K K)
    (zero : ∀ i, d (g i) = 0) (a b a' b' : U → K)
    (t : A.map d = wedge (A *ᵥ a) (A *ᵥ b))
    (u : B.map d = wedge (B *ᵥ a') (B *ᵥ b')) :
    let M := rowsAt 1 l A
    let N := rowsAt g l B
    Motion d M N (responseDiff g l M N)
      (M *ᵥ a) (M *ᵥ b) (N *ᵥ a') (N *ᵥ b') := by
  intro M N
  obtain ⟨r,s⟩ := frame 1 l A d a b (by simp) t
  obtain ⟨w,z⟩ := frame g l B d a' b' zero u
  refine ⟨skew_response g l A B sk tk,?_,s,z⟩
  ext i j
  have p : d (M i (l j)) = wedge (M *ᵥ a) (M *ᵥ b) i j := by
    simpa only [Pi.one_apply,mul_one] using r i j
  change d (M i (l j) - N i (l j) * g j) = _
  rw [map_sub,p,w]
  rfl

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports