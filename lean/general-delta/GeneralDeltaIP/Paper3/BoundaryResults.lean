import GeneralDeltaIP.Paper3.BoundaryBasis
import GeneralDeltaIP.Paper3.BoundaryEdges
import GeneralDeltaIP.Paper3.BoundaryInterpolation
import GeneralDeltaIP.GridRead.Results

/-!
# Every selected boundary table is read by a physical minor
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Boundary

open PairRepair Interpolation Matrix SquareTest CyclicTest WallGraph


open LinkedTest

theorem rootedGrid : RootedGrid := by
  intro I V E L _ _ _ _ d m a b p large many A R H Y U ys eq B v idRows j
  obtain ⟨q,D,grp,model,root⟩ := rootedModel large many A j
  obtain ⟨g,inj,off,read⟩ := coordinates model
  let P : Set (E ⊕ I) := {t | Sum.elim (· ∉ B) (· ∈ internalEdges a b D) t}
  let f : B ⊕ Grid.Edge (m+1) → E ⊕ I := Sum.map Subtype.val g
  have out (i) : f i ∉ P := by
    cases i with
    | inl i => exact not_not.mpr i.property
    | inr e => exact off e
  let T := CyclicTest.select (fun i : B ↦ Y (v i.val)) j
  have evaluate (w : Bits E) (x : Bits V) (y : Bits (Grid.Vertex (m+1)))
      (flat : ∀ h, ∀ t ∈ D h, x t = y h)
      (onBasis : ∀ i ∈ B, w i = Y (v i) ⬝ᵥ cyclic d (x ∘ p)) :
      Sum.elim w (Clique.cuts a b x) ∘ f = around T y := by
    have h : x ∘ p = edges y ∘ q := funext fun i ↦ flat _ _ (root i)
    funext i
    cases i with
    | inl i =>
      rw [h] at onBasis
      exact (onBasis _ i.property).trans (retained grp (Y (v i.val)) y)
    | inr i => exact congrFun (read x y flat) i
  refine ⟨Grid.pinRead U P f,(Grid.readMinor _ _).mpr
    ⟨P,f,Subtype.val_injective.sumMap inj,out,rfl⟩,?_⟩
  intro z
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨w,hw,pin,rfl⟩
    obtain ⟨w,x,sys,rfl⟩ := (eq _).mp hw
    obtain ⟨y,flat⟩ := descend model x (fun i h s t ↦ pin (.inr i) ⟨h,s,t⟩)
    have zero : ∀ i ∉ B, w i = 0 := fun i hi ↦ pin (.inl i) hi
    exact ⟨y,(evaluate w x y flat ((solve ys idRows zero _).mp sys)).symm⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,flat⟩ := extend model y
  let w : Bits E := fun i ↦ if i ∈ B then Y (v i) ⬝ᵥ cyclic d (x ∘ p) else 0
  have onBasis : ∀ i ∈ B, w i = Y (v i) ⬝ᵥ cyclic d (x ∘ p) := fun _ h ↦ ite_eq_left h
  have zero : ∀ i ∉ B, w i = 0 := fun _ h ↦ ite_eq_right h
  refine ⟨_,(eq _).mpr ⟨w,x,(solve ys idRows zero _).mpr onBasis,rfl⟩,?_,
    evaluate w x y flat onBasis⟩
  rintro (i|i) hi
  · exact zero i hi
  change i ∈ internalEdges a b D at hi
  obtain ⟨h,s,t⟩ := hi
  change x (a i) + x (b i) = 0
  rw [flat _ _ s,flat _ _ t,CharTwo.add_self_eq_zero]

theorem interpolationAndGrids : InterpolationAndGrids :=
  ⟨⟨tripleExclusion,CyclicTest.sampleBoth⟩,⟨coordinatesExist,basisInterpolation⟩,
    rootedGrid,gridBound⟩

end Boundary

end GroupOptimization.GeneralDeltaIP.Paper.S3
