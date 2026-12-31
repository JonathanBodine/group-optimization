import GeneralDeltaChallenges.TerminalEncode

/-! # Encoding a relation by columns

The quotient coordinate records membership in the original space.
The other coordinate records the prescribed terminal reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations
open scoped Classical

theorem encode : Encode := by
  intro E M _ _ A f large pair
  let K := Bits M × (Bits E ⧸ A)
  let Q : Submodule (ZMod 2) K := (even M).prod ⊥
  let t : K →ₗ[ZMod 2] Bits M := LinearMap.fst _ _ _
  let m : Bits E →ₗ[ZMod 2] K := f.prod A.mkQ
  have public_mem (x : K) : x ∈ Q ↔ x.1 ∈ even M ∧ x.2 = 0 := Iff.rfl
  refine ⟨K,inferInstance,inferInstance,Fintype.ofFinite _,Q,t,m,
    ⟨large,?_,?_⟩,⟨?_,fun _ _ ↦ rfl,?_⟩⟩
  · intro x hx y hy eq
    exact Prod.ext eq (((public_mem x).mp hx).2.trans ((public_mem y).mp hy).2.symm)
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((public_mem x).mp hx).1
    intro hz
    exact ⟨(z,0),(public_mem _).mpr ⟨hz,rfl⟩,rfl⟩
  · intro x
    rw [public_mem]
    change f x ∈ even M ∧ A.mkQ x = 0 ↔ x ∈ A
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    refine ⟨And.right,fun hx ↦ ⟨LinearMap.mem_ker.mpr ?_,hx⟩⟩
    simpa [parity] using pair.1 x hx
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_inf,LinearMap.mem_ker]
  change (f x,A.mkQ x) = (0,0) ↔ _
  rw [Prod.mk.injEq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,and_comm]

end GroupOptimization.GeneralDeltaIP.Terminal
