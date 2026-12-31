import GeneralDeltaIP.CyclicSample.Basic
import GeneralDeltaIP.CyclicOrder.Results
import GeneralDeltaIP.CyclicSparse.Results

/-! # Passing from arbitrarily large fixed samples to the full table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CyclicTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem sparseWitness : SparseWitness := sparseWitness_of_order cyclicReading keepAdjacent

theorem smallTest : SmallTest := by
  intro k
  obtain ⟨b,w,give⟩ := laminarWitness k
  refine ⟨max k b,2 * columnBound (rowBound k) + w,?_⟩
  intro J _ n f fail
  have left : ¬changesAt f k := by
    rintro ⟨V,dim,fit⟩
    exact fail (.inl ⟨V,dim.trans (le_max_left ..),fit⟩)
  have right : ¬laminarCost f Set.univ b := by
    rintro ⟨g,lam,rk⟩
    exact fail (.inr ⟨g,lam,rk.trans (le_max_right ..)⟩)
  obtain ⟨X,sx,hard⟩ := sparseWitness f k left
  obtain ⟨Y,sy,nested'⟩ := give f right
  refine ⟨X ∪ Y,(Set.ncard_union_le ..).trans (Nat.add_le_add sx sy),?_⟩
  intro m p sub test
  exact test.elim (hard p (Set.subset_union_left.trans sub))
    (nested' p (Set.subset_union_right.trans sub))

theorem sampleSparse : SampleSparse := by
  intro k
  refine ⟨2 * columnBound (rowBound k),?_⟩
  intro m n big le J _ f small
  by_contra fail
  obtain ⟨C,num,hard⟩ := sparseWitness f k fail
  obtain ⟨p,sub⟩ := pad C (num.trans big) le
  exact hard p sub (small p)

theorem sampleBoth : SampleBoth := by
  intro k
  obtain ⟨b,w,test⟩ := smallTest k
  refine ⟨b,w,?_⟩
  intro m n big le J _ f small
  by_contra fail
  obtain ⟨C,num,hard⟩ := test f fail
  obtain ⟨p,sub⟩ := pad C (num.trans big) le
  exact hard p sub (small p)

end GroupOptimization.GeneralDeltaIP.CyclicTest
