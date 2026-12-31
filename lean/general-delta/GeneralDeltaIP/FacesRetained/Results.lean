import GeneralDeltaChallenges.FacesRetained
import GeneralDeltaIP.FacesStitch.Results

/-! # The ordered dual on the graph after omitting the small regions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

open Torso

theorem copy : Copy := by
  intro E V I n a b H l r L Z p fit inside agree
  have change (S : Set V) (sub : S ⊆ Z) (t : Tied l r L S) : Tied a b H S := by
    intro x h
    apply t x
    intro u hu v hv edge
    by_cases eq : u = v
    · rw [eq]
    exact h u hu v hv ((agree u (sub hu) v eq).mp edge)
  refine ⟨inside,fit.inj,fit.rim,?_,?_⟩
  · intro S sub live
    have le : fringe a b H (Z \ S) S ⊆ fringe l r L (Z \ S) S := by
      rintro y ⟨hy,x,hx,edge⟩
      have ne : x ≠ y := fun eq ↦ hy.2 (eq ▸ hx)
      exact ⟨hy,x,hx,(agree x (sub hx).1 y ne).mpr edge⟩
    have ge : fringe l r L (Z \ S) S ⊆ fringe a b H (Z \ S) S := by
      rintro y ⟨hy,x,hx,edge⟩
      have ne : x ≠ y := fun eq ↦ hy.2 (eq ▸ hx)
      exact ⟨hy,x,hx,(agree x (sub hx).1 y ne).mp edge⟩
    rw [Set.Subset.antisymm ge le]
    exact fit.four S sub live
  intro S hs T ht left right
  exact fit.flat S hs T ht (change S hs left) (change T ht right)

theorem realize : Faces.Realize := by
  intro E V _ G o h W p Z data core H
  have hit : vertices Prod.fst Prod.snd H ⊆ Z := by
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.1
    exact he.2.1
  have fit : Fit Prod.fst Prod.snd H Z p :=
    ⟨hit,data.distinct,core.corners,core.four,core.flat⟩
  exact ⟨plane _ _ _ _ _ fit,fun l r L inside agree ↦
    plane l r L Z p (copy _ _ H l r L Z p fit inside agree)⟩

end GroupOptimization.GeneralDeltaIP.Faces
