import GroupOptimization.DeltaModularIP.Shared.CyclicTest.CyclicOrder
import GroupOptimization.DeltaModularIP.Shared.Interpolation.Product
import GroupOptimization.DeltaModularIP.Shared.Laminar.Collapse

/-! # Laminar cost is detected on a bounded set of columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CyclicTest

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

theorem laminarWitness_of_select (map : (
    ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f g : J → Bits I) (p : L → I)
      (r : ℕ), Laminar.edit f g Set.univ r → Laminar.edit (select f p) (select g p) Set.univ r)) (keep : (
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (t : ℕ),
      Laminar.forbidden f t →
      ∃ C : Set I, C.ncard ≤ 3*t ∧ ∀ {L : Type} [Fintype L] (p : L → I),
        C ⊆ Set.range p → Laminar.forbidden (select f p) t)) :
    ∀ k : ℕ, ∃ b w : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
      (f : J → Bits I), ¬laminarCost f Set.univ b →
      ∃ C : Set I, C.ncard ≤ w ∧ ∀ {L : Type} [Fintype L] (p : L → I),
        C ⊆ Set.range p → ¬laminarCost (select f p) Set.univ k := by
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

theorem laminarWitness :
    ∀ k : ℕ, ∃ b w : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
      (f : J → Bits I), ¬laminarCost f Set.univ b →
      ∃ C : Set I, C.ncard ≤ w ∧ ∀ {L : Type} [Fintype L] (p : L → I),
        C ⊆ Set.range p → ¬laminarCost (select f p) Set.univ k := laminarWitness_of_select selectEdit keepTriples

end GroupOptimization.DeltaModularIP.Shared.CyclicTest

end

/-! # Passing from arbitrarily large fixed samples to the full table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CyclicTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem sparseWitness :
    ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))) (k : ℕ),
      ¬changesAt f k → ∃ C : Set (Fin (n+1)), C.ncard ≤ 2 * columnBound (rowBound k) ∧
        ∀ {m : ℕ} (p : Fin (m+1) ↪o Fin (n+1)), C ⊆ Set.range p → ¬changesAt (select f p) k := sparseWitness_of_order cyclicReading keepAdjacent

theorem smallTest :
    ∀ k : ℕ, ∃ b w : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ}
      (f : J → Bits (Fin (n+1))), ¬good f b →
      ∃ C : Set (Fin (n+1)), C.ncard ≤ w ∧
        ∀ {m : ℕ} (p : Fin (m+1) ↪o Fin (n+1)), C ⊆ Set.range p → ¬good (select f p) k := by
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

theorem sampleSparse :
    ∀ k : ℕ, ∃ w : ℕ, ∀ {m n : ℕ}, w ≤ m+1 → m ≤ n →
      ∀ {J : Type} [Fintype J] (f : J → Bits (Fin (n+1))),
      (∀ p : Fin (m+1) ↪o Fin (n+1), changesAt (select f p) k) → changesAt f k := by
  intro k
  refine ⟨2 * columnBound (rowBound k),?_⟩
  intro m n big le J _ f small
  by_contra fail
  obtain ⟨C,num,hard⟩ := sparseWitness f k fail
  obtain ⟨p,sub⟩ := pad C (num.trans big) le
  exact hard p sub (small p)

theorem sampleBoth :
    ∀ k : ℕ, ∃ b w : ℕ, ∀ {m n : ℕ}, w ≤ m+1 → m ≤ n →
      ∀ {J : Type} [Fintype J] (f : J → Bits (Fin (n+1))),
      (∀ p : Fin (m+1) ↪o Fin (n+1), good (select f p) k) → good f b := by
  intro k
  obtain ⟨b,w,test⟩ := smallTest k
  refine ⟨b,w,?_⟩
  intro m n big le J _ f small
  by_contra fail
  obtain ⟨C,num,hard⟩ := test f fail
  obtain ⟨p,sub⟩ := pad C (num.trans big) le
  exact hard p sub (small p)

end GroupOptimization.DeltaModularIP.Shared.CyclicTest

end
