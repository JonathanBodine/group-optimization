import GeneralDeltaIP.LaminarBasics.Basic

/-! # Root a compatible split system at a common zero column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem rootCompatible : RootCompatible := by
  intro I J _ _ f R A good
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · refine ⟨0,?_,by simp,?_⟩
    · rintro i hi B (rfl : B = ∅) _ h
      exact h.elim
    intro i hi j hj
    exact .inl Set.Subset.rfl
  let g (i) := A.indicator (fun y ↦ f i y - f i x)
  have change : flips f g R {A} := by
    rintro i hi B (rfl : B = A) y hy z hz
    simp [g,hy,hz]
  have inside (i) (y) (hy : y ∈ support (g i)) : y ∈ A :=
    by_contra fun off ↦ hy (Set.indicator_of_notMem off _)
  refine ⟨g,change,fun i _ y hy ↦ inside i y hy,?_⟩
  intro i hi j hj
  by_cases ij : support (g i) ⊆ support (g j)
  · exact .inl ij
  by_cases ji : support (g j) ⊆ support (g i)
  · exact .inr (.inl ji)
  right
  right
  apply Set.disjoint_left.mpr
  intro w wi wj
  obtain ⟨y,yi,yj⟩ := Set.not_subset.mp ij
  obtain ⟨z,zj,zi⟩ := Set.not_subset.mp ji
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have zero (l) : g l x = 0 := by simp [g,hx]
  apply (change.compatible_iff.mp good) i hi j hj
  intro a b
  rcases eq_or_ne a 0 with rfl|ha <;> rcases eq_or_ne b 0 with rfl|hb
  · exact ⟨x,hx,zero i,zero j⟩
  · exact ⟨z,inside j z zj,of_not_not zi,(one _ zj).trans (one b hb).symm⟩
  · exact ⟨y,inside i y yi,(one _ yi).trans (one a ha).symm,of_not_not yj⟩
  exact ⟨w,inside i w wi,(one _ wi).trans (one a ha).symm,(one _ wj).trans (one b hb).symm⟩

end GroupOptimization.GeneralDeltaIP.Laminar
