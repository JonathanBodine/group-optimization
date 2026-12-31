import GeneralDeltaIP.AlignHoles.Results
import GeneralDeltaIP.LooseCover.Results
import GeneralDeltaIP.PortRounding.Results

/-! # Physical paths with unused terminals

The subset retained for the symmetric cover has size between the
requested order and twice that order, independently of the pool size.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {D : Digraph (State V)} {U : Type} {E : U → U → Prop} {A : Finset U}

theorem loose_permutation [Fintype V] (h : Displays f D) (j : Joins D S (S.image mate) k) :
    ∃ T ⊆ S, k ≤ T.card ∧ T.card ≤ 2*k ∧ Covers (Edge D) (available T) := by
  obtain ⟨X,Y,sx,sy,nx,ny,cov⟩ := LooseCover.exact_size j
  obtain ⟨Z,sub,size,cover⟩ := alignHoles _ (fun _ _ e ↦ h.symmetric e)
    univ X Y (subset_univ _) (subset_univ _) cov
  have upper : Z.card ≤ X.card + Y.card := by
    let : DecidableEq (State V) := Classical.typeDecidableEq _
    exact (card_le_card sub).trans (card_union_le X Y)
  have allowed : Z ⊆ S.image mate := by
    let : DecidableEq (State V) := Classical.typeDecidableEq _
    intro x hx
    exact (mem_union.mp (sub hx)).elim (@sx _) (@sy _)
  have twice (A : Finset (State V)) : (A.image mate).image mate = A := by
    simp [image_image,Function.comp_def,mate_twice]
  have count : (Z.image mate).card = Z.card :=
    card_image_of_injective _ (Function.LeftInverse.injective (g := mate) mate_twice)
  refine ⟨Z.image mate, ?_, by omega, by omega, ?_⟩
  · exact (image_mono mate allowed).trans (twice S).subset
  unfold available
  rw [twice]
  convert cover using 1
  congr 2
  exact Subsingleton.elim ..

theorem looseLinkage : LooseLinkage := by
  intro V I _ f D h p pack S n sheet joins
  obtain ⟨T,sub,size,_,cov⟩ := loose_permutation h joins
  obtain ⟨X,le,cost,matching⟩ := portRounding f D h p pack _ cov
  have small : Sheet T := fun x hx m ↦ sheet _ (sub hx) (sub m)
  obtain ⟨k,P,count,paths,dis⟩ := tracePairs f D h T X small le matching
  exact ⟨T,sub,size,k,P,by omega,paths,dis⟩

end GroupOptimization.GeneralDeltaIP.Flow
