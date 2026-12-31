import GeneralDeltaIP.Trace.Basic
import GeneralDeltaIP.Cost.Basic

/-! # Computing the replacement cost from local trace pairs

Read the two traces on the left of a common word. Membership in each
gluing makes these also its two traces on the right. Independent witnesses
of one trace pair on both shores combine into a common word.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Trace

open Module Replication

variable {K X Y Z W : Type} [Field K]
variable {A : Side K X Z} {R : Side K X W}

theorem mem_pairs {z : (Z → K) × (W → K)} :
    z ∈ pairs A R ↔ ∃ x ∈ A.space, x ∈ R.space ∧ A.trace x = z.1 ∧ R.trace x = z.2 := by
  constructor
  · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
    exact ⟨x, hx, hr, rfl, rfl⟩
  · rintro ⟨x, hx, hr, hz, hw⟩
    exact ⟨x, ⟨hx, hr⟩, Prod.ext hz hw⟩

variable (A) (B : Side K Y Z) (R) (S : Side K Y W)

theorem map_inf_glue :
    (glue A B ⊓ glue R S).map ((A.trace.prod R.trace).comp (read K Sum.inl)) =
      pairs A R ⊓ pairs B S := by
  ext z
  rw [Submodule.mem_inf, mem_pairs, mem_pairs]
  constructor
  · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
    obtain ⟨hx, hy, hz⟩ := mem_glue.mp hu
    obtain ⟨hr, hs, hw⟩ := mem_glue.mp hv
    exact ⟨⟨_, hx, hr, rfl, rfl⟩, ⟨_, hy, hs, hz.symm, hw.symm⟩⟩
  · rintro ⟨⟨x, hx, hr, hxz, hxw⟩, y, hy, hs, hyz, hyw⟩
    exact ⟨Sum.elim x y, ⟨mem_glue_elim.mpr ⟨hx, hy, hxz.trans hyz.symm⟩,
      mem_glue_elim.mpr ⟨hr, hs, hxw.trans hyw.symm⟩⟩, Prod.ext hxz hxw⟩

theorem ker_inf_glue :
    (glue A B ⊓ glue R S) ⊓ LinearMap.ker ((A.trace.prod R.trace).comp (read K Sum.inl)) =
      Binary.directSum (A.privateSpace ⊓ R.privateSpace) (B.privateSpace ⊓ S.privateSpace) := by
  ext u
  simp only [Submodule.mem_inf, mem_glue, LinearMap.mem_ker,
    Binary.mem_directSum, mem_privateSpace]
  constructor
  · rintro ⟨⟨⟨hx, hy, hz⟩, hr, hs, hw⟩, h0⟩
    have hxz : A.trace (u ∘ Sum.inl) = 0 := congrArg Prod.fst h0
    have hxw : R.trace (u ∘ Sum.inl) = 0 := congrArg Prod.snd h0
    exact ⟨⟨⟨hx, hxz⟩, hr, hxw⟩, ⟨hy, hz.symm.trans hxz⟩, hs, hw.symm.trans hxw⟩
  · rintro ⟨⟨⟨hx, hxz⟩, hr, hxw⟩, ⟨hy, hyz⟩, hs, hyw⟩
    exact ⟨⟨⟨hx, hy, hxz.trans hyz.symm⟩, hr, hs, hxw.trans hyw.symm⟩, Prod.ext hxz hxw⟩

variable [Fintype X] [Fintype Y]

theorem finrank_inf_glue :
    finrank K ↥(glue A B ⊓ glue R S) =
      finrank K ↥(A.privateSpace ⊓ R.privateSpace) +
      finrank K ↥(B.privateSpace ⊓ S.privateSpace) + finrank K ↥(pairs A R ⊓ pairs B S) := by
  have h := Binary.finrank_map_add_finrank_inf_ker (glue A B ⊓ glue R S)
    ((A.trace.prod R.trace).comp (read K Sum.inl))
  rw [map_inf_glue, ker_inf_glue, Binary.finrank_directSum, add_comm] at h
  exact h.symm

theorem costIdentity : CostIdentity := by
  intro K X Y Z W _ _ _ _ _ A B R S
  have h := Binary.codimSum_add_twice_finrank_inf (glue A B) (glue R S)
  rw [finrank_glue, finrank_glue, finrank_inf_glue] at h
  have := Binary.codimSum_add_twice_finrank_inf A.privateSpace R.privateSpace
  have := Binary.codimSum_add_twice_finrank_inf B.privateSpace S.privateSpace
  omega

end GroupOptimization.GeneralDeltaIP.Trace
