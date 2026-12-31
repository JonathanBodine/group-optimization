import GeneralDeltaChallenges.PortLift
import GeneralDeltaIP.PortMap.Results
import GeneralDeltaIP.Replication.Spectrum
import GeneralDeltaIP.Cost.Basic

/-! # A graphic comparison for the numbered coefficient space -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Binary Replication Subdivision Saturation

variable {J R V W : Type}

theorem copies_tension (K : Type) [Field K] (a z : J → V) (σ : R → J) :
    copies (tension K a z) σ = tension K (a ∘ σ) (z ∘ σ) := by
  rw [copies,tension,← LinearMap.range_comp]
  rfl

/-- Changing the names of the vertices preserves all potential differences. -/
theorem reindex_tension (K : Type) [Field K] (a z : J → V) (e : V ≃ W) :
    tension K a z = tension K (e ∘ a) (e ∘ z) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨x ∘ e.symm,?_⟩
    funext j
    simp [diff]
  rintro _ ⟨x,rfl⟩
  exact ⟨x ∘ e,rfl⟩

private theorem numbered {N k : ℕ} {U : Submodule (ZMod 2) (Fin N → ZMod 2)}
    [Fintype V] (a z : Fin N → V) (h : distance U (tension (ZMod 2) a z) ≤ k) :
    close U k ∧ RecoverGraph.near U (2*k) := by
  let e := Fintype.equivFin V
  rw [reindex_tension (ZMod 2) a z e] at h
  exact ⟨⟨_,e ∘ a,e ∘ z,h⟩,⟨tension (ZMod 2) (e ∘ a) (e ∘ z),⟨_,_,_,rfl⟩,
    (codimSum_le_twice_distance _ _).trans (Nat.mul_le_mul_left 2 h)⟩⟩

theorem start : Start := by
  intro I Y _ _ E _ p D N h k valid σ L W fit cap dist compat
  constructor
  · exact (rho_copies σ.surjective _).trans_le ((compress valid L fit).2.trans_le cap)
  obtain ⟨V,_,a,z,graph⟩ := compat
  have bound := (near (K := ZMod 2) (D := D) (Y := Y)).2 (modTwo L) W
  apply numbered (a ∘ σ) (z ∘ σ)
  rw [code,modTwo_copies σ.surjective,saturated valid L fit,
    ← copies_tension (ZMod 2) a z σ,← graph]
  exact (distance_map_le (coefficients (ZMod 2) D (modTwo L))
    (coefficients (ZMod 2) D W) (read (ZMod 2) σ)).trans (bound.trans dist)

end GroupOptimization.GeneralDeltaIP.PortMap
