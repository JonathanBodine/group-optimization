import GeneralDeltaIP.Paper6.ArityRebuild

/-! # All private equations together uniquely prescribe the directed differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Subdivision
open Charts (rval)
namespace Draw

variable {k v : ℕ} {L : Rational k} {P S : Shore.Family k} {p : Fin k → ℕ}
  {D : Boards (Shore.Domain S) p} {a z : Fin (k*3) → Fin (v+1)}

theorem locals {w y : Fin k → ℚ} {x : Price v}
    (h : ∀ i, FitsAt S D a z x w i) (g : ∀ i, FitsAt S D a z x y i) :
    (w - y) ∘ Shore.physical S ∈ core ℚ D (Y := Empty) := by
  refine ⟨fun i ↦ i.elim,fun i ↦ ?_⟩
  have sub := (Cap.rowSpace (D i).T).sub_mem (h i) (g i)
  rw [sub_sub_sub_cancel_right] at sub
  exact sub

theorem determines (c : Articulation L P S D a z) {w : Fin k → ℚ} {x : Price v}
    (h : ∀ i, FitsAt S D a z x w i) :
    w ∈ L ∧ edge a z x = pay S D w := by
  obtain ⟨y,hy,eq⟩ := backward c x
  have differ := locals h (realized c hy eq)
  constructor
  · obtain ⟨u,hu,off⟩ := mem_copies.mp ((fitted c).1 differ)
    have exactU : u = w - y := funext fun j ↦ by
      obtain ⟨r,rfl⟩ := (Shore.columns S c.partition).2 j
      exact congrFun off r
    rw [exactU] at hu
    simpa using L.add_mem hu hy
  have zero : pay S D (w-y) = 0 := by
    funext j
    rcases j with ⟨i,t⟩|b
    · obtain ⟨l,r⟩ := private_zero (c.valid i).1 (differ.2 i)
      fin_cases t <;> simp [pay,pull,l,r]
    exact b.elim
  rw [eq]
  apply Eq.symm
  apply sub_eq_zero.mp
  unfold pay
  rw [← map_sub]
  exact zero

theorem rigid (c : Articulation L P S D a z) {x y : Price v}
    (equal : edge a z x = edge a z y) {i} (eq : x i = y i) : x = y := by
  let f := Subdivision.diff ℚ a z
  have same : x - y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker,map_sub]
    apply sub_eq_zero.mpr
    ext j
    simpa [f,edge,Subdivision.diff] using congrFun equal (Shore.ports k j)
  have dim : finrank ℚ (LinearMap.ker f) = 1 := by
    have d := c.dimension
    rw [c.graph] at d
    have h := f.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,Fintype.card_fin] at h
    change finrank ℚ (LinearMap.range f) = _ at d
    omega
  let q : Price v := fun _ ↦ 1
  have qmem : q ∈ LinearMap.ker f := by
    ext j
    simp [f,Subdivision.diff,q]
  have nq : q ≠ 0 := fun bad ↦ one_ne_zero (congrFun bad i)
  have span : LinearMap.ker f = ℚ ∙ q := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by simpa using qmem))
    rw [finrank_span_singleton nq,dim]
  rw [span,Submodule.mem_span_singleton] at same
  obtain ⟨u,hu⟩ := same
  have zero : u = 0 := by simpa [q,eq] using congrFun hu i
  exact sub_eq_zero.mp (hu.symm.trans (by simp [zero]))

end Draw

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
