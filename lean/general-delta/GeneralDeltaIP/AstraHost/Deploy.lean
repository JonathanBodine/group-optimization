import GeneralDeltaIP.AstraHost.Lists

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Passing from the final configuration to disjoint private blocks -/

variable {m v : ℕ}

abbrev deploy (D : Mat ℤ v (m+1)) (C : Config m) (N : Network C.toBoard) : Family v where
  e := C.e
  p := C.p
  z := C.d+1
  t := C.t
  w := C.d+1
  M := C.M
  P := D * (place N.p)ᵀ * (N.U * C.P)
  Q := outside N.p * (N.U * C.P)
  owner := C.owner
  row := C.owner ∘ C.I
  D := assign D N.p
  list u := endpoints (N.U * C.T u)

namespace Config.Valid

variable {B : Block v (m+1)} {C : Config m} {N : Network C.toBoard} (c : C.Valid) (h : N.Valid)

include c h in
theorem arrows (u j) : Arrow ((N.U * C.T u).col j) := by
  rw [col_mul_eq_mulVec_col]
  exact h.carries (c.marked u j)

include c h in
theorem outputs {x} (g : Circuits.Circuit (Circuits.null C.M) x)
    {j} (nz : x j ≠ 0) :
    let F := deploy B.D C N
    F.coupling *ᵥ x = 0 ∨ ∃ a ∈ F.list (F.owner j), ∃ b ∈ F.list (F.owner j),
      F.coupling *ᵥ x = F.D.col a - F.D.col b := by
  intro F
  have e : F.coupling *ᵥ x = F.D *ᵥ N.U *ᵥ C.P *ᵥ x := by
    simp only [F,Family.coupling,deploy,assign]
    rw [rjoin_vec,rjoin_vec]
    simp only [← mulVec_mulVec]
  rw [e]
  have r := (c.exports x g j nz).map N.U
  rcases arrow_endpoints (c.arrows h _) r with a|⟨i,hi,l,hl,q⟩
  · exact .inl (by rw [a,mulVec_zero])
  exact .inr ⟨i,hi,l,hl,by rw [q,edge,mulVec_sub,mulVec_single_one,mulVec_single_one]⟩

include c h in
theorem valid (le : B.n ≤ C.e) : (deploy B.D C N).Valid B where
  extendsCols := le
  small s := by have := C.large; omega
  tu := c.tu
  localRows := c.localRows
  lists u := arity (h.shape (c.shape u)) (c.arrows h u)
  signs := assign_signed B.signs h.pins
  terminals j := by
    by_cases a : j ∈ Set.range N.p
    · obtain ⟨i,rfl⟩ := a
      exact .inl ⟨i,assign_old h.pins i⟩
    exact .inr ⟨j,assign_new a⟩
  exports _ g _ nz := c.outputs h g nz

end Config.Valid

end GroupOptimization.GeneralDeltaIP.Astra.Host
