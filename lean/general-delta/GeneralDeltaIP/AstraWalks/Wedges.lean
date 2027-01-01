import GeneralDeltaIP.AstraWalks.Grows
import GeneralDeltaIP.AstraWalks.UnitDet

/-! # Wedges, bases, and families of independent pairs -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Equality Finset Matrix Module
open scoped Classical

variable {U K L J : Type} [Field K] [Field L] {W : Submodule K (U → K)}
  {x y a b : U → K} {Y : Matrix U U K} {θ : Matrix (Fin 2) (Fin 2) K}

theorem wedges : Wedges := by
  intro K U _ _ Y sk
  refine ⟨fun _ _ _ _ m n ↦ wedge_congr sk m n,wedge_eval,fun _ _ ↦ wedge_zero sk,
    ?_,fun φ ↦ ⟨(grow_space φ Y).indep,fun x H ↦ ((grow_space φ Y).sup H).iff x⟩⟩
  intro x y a b h l
  obtain ⟨θ,m⟩ := represented sk h l
  exact ⟨θ,m,determinant_one sk h l m,fun _ n ↦ fits_unique l n m⟩

variable [Fintype U]

theorem grow_joint (φ : K →+* L) (P : Matrix U (State J) K) (Y : Matrix U U K)
    (A : Finset (State J)) (h : Joint (space Y) P A) :
    Joint (space (Y.map φ)) (P.map φ) A := by
  intro B s x m n
  let H := {z | ∃ y ∈ B, z = P.col y ∨ z = P.col (mate y)}
  have a := ((grow_space φ Y).sup H).indep _ _ |>.mp (h B s x m n)
  have e : (fun z ↦ φ ∘ z) '' H =
      {z | ∃ y ∈ B, z = (P.map φ).col y ∨ z = (P.map φ).col (mate y)} := by
    ext z
    constructor
    · rintro ⟨u,⟨y,t,rfl|rfl⟩,rfl⟩
      · exact ⟨y,t,.inl rfl⟩
      exact ⟨y,t,.inr rfl⟩
    rintro ⟨y,t,rfl|rfl⟩
    · exact ⟨_,⟨y,t,.inl rfl⟩,rfl⟩
    exact ⟨_,⟨y,t,.inr rfl⟩,rfl⟩
  rw [e] at a
  exact a

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports