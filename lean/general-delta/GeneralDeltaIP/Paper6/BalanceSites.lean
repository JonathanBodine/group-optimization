import GeneralDeltaIP.Paper6.BalanceGlobal
import GeneralDeltaIP.Paper6.Cells

/-! # The site and table partition for Theorem 6.9

The smallest vertex of a connected component owns its sites and all
tables placed there. Unused indices correspond to empty pieces. An
extra piece receives the tables with no placed terminals. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

namespace Task

variable (J : Task)

abbrev Piece := Fin (J.n+1)

def adjacency : Polyhedra.Mat ℚ J.n J.n := Matrix.of fun x y ↦
  if ∃ j, J.touch j x ∧ J.touch j y then 1 else 0

def site (b : J.Piece) (v : Fin J.n) :=
  ∃ a : Fin J.n, a.castSucc = b ∧ v ∈ Slice.cell J.adjacency a

def owns (b : J.Piece) (j : Fin J.s) :=
  (∃ v, J.touch j v ∧ J.site b v) ∨ (b = Fin.last J.n ∧ ¬∃ v, J.touch j v)

theorem site_eq {b : J.Piece} {j x y} (hx : J.touch j x) (hy : J.touch j y) :
    J.site b x ↔ J.site b y := by
  have link : J.adjacency x y ≠ 0 := by
    simp [adjacency,show ∃ i, J.touch i x ∧ J.touch i y from ⟨j,hx,hy⟩]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ Slice.cell_edge J.adjacency a link

theorem own_site {b : J.Piece} {j x} (hx : J.touch j x) :
    J.owns b j ↔ J.site b x := by
  constructor
  · rintro (⟨y,hy,sy⟩|⟨_,none⟩)
    · exact (J.site_eq hy hx).mp sy
    exact False.elim (none ⟨x,hx⟩)
  exact fun s ↦ .inl ⟨x,hx,s⟩

theorem covered (v : Fin J.n) : ∃! b, J.site b v := by
  obtain ⟨a,ha,uniq⟩ := Slice.oneCell J.adjacency v
  refine ⟨a.castSucc,⟨a,rfl,ha⟩,?_⟩
  rintro _ ⟨c,rfl,hc⟩
  rw [uniq c hc]

theorem partition (j : Fin J.s) : ∃! b, J.owns b j := by
  by_cases placed : ∃ v, J.touch j v
  · obtain ⟨v,hv⟩ := placed
    simp_rw [J.own_site hv]
    exact J.covered v
  refine ⟨Fin.last J.n,.inr ⟨rfl,placed⟩,?_⟩
  rintro b (⟨v,hv,_⟩|⟨e,_⟩)
  · exact False.elim (placed ⟨v,hv⟩)
  exact e

def owner (j : Fin J.s) := (J.partition j).exists.choose

theorem own (j) : J.owns (J.owner j) j := (J.partition j).exists.choose_spec

theorem owner_eq {b j} : J.owns b j ↔ b = J.owner j :=
  ⟨fun h ↦ (J.partition j).unique h (J.own j),fun h ↦ h.symm ▸ J.own j⟩

theorem in_component {b : J.Piece} {x : Fin J.n} (hx : J.site b x)
    {U : Finset (Fin J.n)} (hu : J.closed U) (xu : x ∈ U) :
    ∀ y, J.site b y → y ∈ U := by
  obtain ⟨a,rfl,ha⟩ := hx
  have stable (v w) (e : J.adjacency v w ≠ 0) : v ∈ (U : Set (Fin J.n)) ↔ w ∈ U := by
    simp [adjacency] at e
    obtain ⟨j,hv,hw⟩ := e
    exact hu j v w hv hw
  have aIn : a ∈ U := by
    have path := Slice.back J.adjacency ha.1
    clear ha
    induction path with
    | refl => exact xu
    | tail _ e ih =>
      rcases (mem_filter.mp e).2 with h|h
      · exact (stable _ _ h).mp ih
      exact (stable _ _ h).mpr ih
  rintro y ⟨c,e,hc⟩
  obtain rfl := Fin.castSucc_injective _ e
  exact Slice.cell_subset J.adjacency _ (S := U) aIn stable hc

end Task
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
