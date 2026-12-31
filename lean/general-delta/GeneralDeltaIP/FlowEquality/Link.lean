import GeneralDeltaIP.FlowEquality.Minor
import GeneralDeltaIP.FlowEquality.MinorLift
import GeneralDeltaIP.FlowEquality.Nullity
import GeneralDeltaIP.FlowEquality.Realization

/-! # Transfer rank from disjoint access paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Matrix Finset DirectedPaths LinkCover
open scoped Classical

namespace LooseCover

open private partial_of_inj from GeneralDeltaIP.LooseCover.Results

theorem rectangular {V : Type} [Fintype V] {D : Digraph (State V)}
    {S T : Finset (State V)} {n : ℕ} (joins : Joins D S T n) :
    ∃ X Y : Finset (State V), X ⊆ T ∧ Y ⊆ S.image mate ∧
      X.card = n ∧ Y.card = n ∧ PartialCover (Edge D) univ X Y := by
  obtain ⟨X,Y,right,left,sizeX,sizeY,L,next,step⟩ := choose_steps joins
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  refine ⟨X,Y.image mate,right,image_mono _ left,sizeX,
    by rw [card_image_of_injective _ inj,sizeY],?_⟩
  apply partial_of_inj (σ := mate ∘ next)
  · rw [card_image_of_injective _ inj,sizeX,sizeY]
  · intro x hx mem
    obtain ⟨y,hy,eq⟩ := mem_image.mp mem
    exact (step x hx).2 (inj eq ▸ hy)
  · intro x hx y hy eq
    exact (step x hx).1.injective ((inj eq).symm ▸ (step y hy).1)
  intro x hx
  rcases (step x hx).1.adj with same | edge
  · exact Or.inl (congrArg mate same.symm)
  exact Or.inr (by simpa only [Function.comp_apply,mate_twice] using edge)

end LooseCover

namespace Equality

private theorem restrict_le {K V U W : Type} [Field K] [DecidableEq V] [Fintype U] [Fintype W]
    (A : Matrix V V K) (s : U → V) (t : W → V) (X Y : Finset V)
    (right : X ⊆ univ.image t) (left : Y ⊆ univ.image s) :
    (A.submatrix ((↑) : Y → V) ((↑) : X → V)).rank ≤ (A.submatrix s t).rank := by
  choose r _ hr using fun i : X ↦ mem_image.mp (right i.property)
  choose l _ hl using fun j : Y ↦ mem_image.mp (left j.property)
  have eq : (A.submatrix s t).submatrix l r = A.submatrix ((↑) : Y → V) ((↑) : X → V) := by
    ext
    simp [hr,hl]
  rw [← eq]
  exact rank_submatrix_le _ _ _

theorem linkRank : LinkRank := by
  intro V I U W _ _ _ _ f p n c s t pack nz base joins
  obtain ⟨X,Y,right,left,sx,sy,cov⟩ := LooseCover.rectangular joins
  obtain ⟨D,B,size,sub,sk,allowed,clean⟩ := skewMinor f p pack _ X Y
    (subset_univ _) (subset_univ _) cov
  obtain ⟨a,e⟩ := realize f (A := univ) (B := B) ⟨sk,allowed⟩ c nz
  rw [← e] at clean
  have lifted := clean_generic (poly f c) a (by
    rw [card_sdiff_of_subset (sub.trans inter_subset_left),
        card_sdiff_of_subset (sub.trans inter_subset_right),
        card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),sx,sy]) clean
  rw [image_image] at left
  rw [← sx]
  exact (nullity _ (generic_unit f c base) X Y D lifted).trans
    (Nat.add_le_add (restrict_le _ _ _ X Y right left) size)

end Equality
end GroupOptimization.GeneralDeltaIP.Flow
