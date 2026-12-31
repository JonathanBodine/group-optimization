import GeneralDeltaChallenges.CliqueCellLimit
import GeneralDeltaIP.BlockSimple.Results

/-! # Counting edge labels by the rank of their projection

Single-vertex potentials distinguish all edge labels. The binary
simple-space bound then counts labels by distinct linear forms.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Block

namespace EdgeTests

variable {n : ℕ}

theorem detects (e : Edge n) (a : Fin n) :
    difference n (Pi.single a 1) e ≠ 0 ↔ e.val.1 = a ∨ e.val.2 = a := by
  have ne := e.property.ne
  by_cases h : e.val.1 = a
  · subst a
    simp [difference,ne.symm]
  by_cases k : e.val.2 = a
  · subst a
    simp [difference,ne]
  simp [difference,h,k]

theorem simple (n : ℕ) : Simple (gradient n) := by
  refine ⟨fun i _ ↦ ?_,fun i _ j _ eq ↦ ?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · exact ⟨_,⟨Pi.single i.val.1 1,rfl⟩,(detects i _).mpr (.inl rfl)⟩
  have same (a : Fin n) : (i.val.1 = a ∨ i.val.2 = a) ↔ (j.val.1 = a ∨ j.val.2 = a) := by
    rw [← detects,← detects,eq _ (show difference n (Pi.single a 1) ∈ gradient n from ⟨_,rfl⟩)]
  have lo := (same i.val.1).mp (.inl rfl)
  have hi := (same i.val.2).mp (.inr rfl)
  have := i.property
  have := j.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

end EdgeTests

theorem countEdges : CountEdges := by
  intro n S
  rw [← Nat.card_coe_set_eq]
  exact (simpleBound _ (EdgeTests.simple n) S).le

end GroupOptimization.GeneralDeltaIP.Clique
