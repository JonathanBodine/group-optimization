import GeneralDeltaIP.AstraWalks.SmallCut
import GeneralDeltaIP.AstraWalks.Collections
import GeneralDeltaIP.AstraWalks.CrossMask
import GeneralDeltaIP.AstraWalks.LargeBlocks
import GeneralDeltaIP.AstraWalks.ZeroSide
import GeneralDeltaIP.AstraWalks.Failed

/-! # A bounded-rank difference preserving every balanced collection -/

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

theorem difference : Difference := by
  intro V I P G _ _ _ _ _ f p γ side q ρ zero few miss c
  obtain ⟨ψ,Y,ne,sz,fail⟩ := failedTests f p γ side ρ zero miss
  have s : large side c Y := fun b ↦ (sz b).le
  by_cases h : ∀ d, 10*c+10 < (blockAt (responseAt f p γ 1) side d d).rank
  · obtain ⟨ω,n,r⟩ := largeBlocks s fail h
    refine ⟨∅,∅,ψ,ω,by simp,⟨?_,?_⟩,ne,n,r⟩
    · intro o
      cases o <;> simp [through]
    intro X t u v Q _ _ m k x a
    simpa using m k x a
  push Not at h
  obtain ⟨d,l⟩ := h
  obtain ⟨X,b,e⟩ := side_cut few l
  exact ⟨X,_,ψ,1,b,keeps_side e,ne,one_ne_zero,smallBlocks s fail (zero_side e γ)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports