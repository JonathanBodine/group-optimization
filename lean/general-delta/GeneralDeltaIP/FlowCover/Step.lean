import GeneralDeltaIP.FlowCover.History

/-! # An accepted transition at no greater incremental cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem choose (edge : s.A.Edge X Y) (hx : Atlas.hits s.R.graph s.W X ≤ s.B)
    (hy : Atlas.hits s.R.graph s.W Y ≤ s.B) :
    ∃ j, s.Q.ok j ∧ s.Q.src j = s.node X ∧ s.Q.dst j = s.node Y ∧
      cost J.T (s.hist X) + s.Q.price j ≤ cost J.T (s.hist Y) := by
  have le := edge.2.2.1.1
  obtain ⟨j,eq,π,σ,U,p,accept⟩ := s.complete.covers (s.trial X Y) edge
    (s.disjoint_guess X Y) (s.few hx hy)
  obtain ⟨yes,cheap⟩ := accept _ (s.fits le) (s.allowed_local p) (s.cheap_local X Y)
  have lives := (s.complete.valid j yes).2.2.2
  have sep : J.separate (J.token X Y (s.guess X Y)) (s.w j).child := by
    apply separate.symm
    intro i hi
    have base := (mem_filter.mp (lives i hi)).2.2.2.1
    rw [eq] at base
    change s.guess X Y i = J.x i at base
    simp [token,base]
  refine ⟨j,yes,?_,?_,?_⟩
  · change (s.w j).test.src = s.node X
    rw [eq]
    simp only [Trial.src,trial,node,s.frontier (X := X) (Y := Y) (Z := X) subset_union_left]
  · change (s.w j).test.dst = s.node Y
    rw [eq]
    simp only [Trial.dst,trial,node,s.frontier (X := X) (Y := Y) (Z := Y) subset_union_right]
  change cost J.T (s.hist X) + (cost J.T ((s.w j).test.label (s.w j).child) -
    cost J.T J.x) ≤ cost J.T (s.hist Y)
  rw [eq,Trial.label]
  simp only [trial]
  rw [sep.cost_eq,s.price le]
  omega

end Plan

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
