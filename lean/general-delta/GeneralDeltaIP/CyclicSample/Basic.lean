import GeneralDeltaIP.CyclicTriples.Results
import GeneralDeltaIP.LaminarInverse.Results
import GeneralDeltaIP.InterpolationProduct.Results

/-! # Laminar cost is detected on a bounded set of columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CyclicTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem pins_of_laminar [Fintype I] [Fintype J] (lam : laminarCost f Set.univ k) :
    Laminar.nearPins f k := by
  obtain ⟨g,good,small⟩ := lam
  intro R
  apply laminarPairs f R k
  refine ⟨g,fun i _ j _ ↦ good i (Set.mem_univ _) j (Set.mem_univ _),
    (Submodule.finrank_mono ?_).trans small⟩
  exact Submodule.span_mono (Set.image_mono (Set.subset_univ _))

theorem laminarWitness_of_select (map : SelectEdit) (keep : KeepTriples) : LaminarWitness := by
  intro k
  let H (r : ℕ) := 3*(k+r+3)+1
  obtain ⟨b,_,test⟩ := Laminar.exclusion H (by intro r; unfold H; omega)
  refine ⟨b,3 * H b,?_⟩
  intro I J _ _ _ f fail
  have no : ¬Laminar.avoids f H b := mt (test f) fail
  unfold Laminar.avoids at no
  push Not at no
  obtain ⟨r,rb,g,cost,bad⟩ := no
  obtain ⟨C,num,kept⟩ := keep g (H r) bad
  refine ⟨C,num.trans (by unfold H; omega),?_⟩
  intro L _ p sub low
  have h := Laminar.stairBound _ _ k r _ (pins_of_laminar low) (map f g p r cost) (kept p sub)
  exact Nat.not_succ_le_self _ h

theorem laminarWitness : LaminarWitness := laminarWitness_of_select selectEdit keepTriples

end GroupOptimization.GeneralDeltaIP.CyclicTest
