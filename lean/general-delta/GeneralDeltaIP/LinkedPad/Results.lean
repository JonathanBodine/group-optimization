import GeneralDeltaChallenges.LinkedSpoke
import GeneralDeltaIP.ExteriorVertex.Results
import GeneralDeltaIP.CyclicSparse.Results
import GeneralDeltaIP.PrefixExtra.Results

/-! # Padding a table on the spoke vertices and restoring the apex column -/

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Relations Exterior SquareTest CyclicTest Function Matrix
open scoped Classical

theorem padTest : PadTest := by
  intro M J _ n j f
  funext x e
  rcases e with i | e
  · let y := fun a ↦ x (a,0)
    change f i ⬝ᵥ Replication.read (ZMod 2) j (zeroAtApex y) = (push j (f i) ∘ some) ⬝ᵥ y
    rw [← pushDot, dotProduct, Fintype.sum_option]
    simp [zeroAtApex,dotProduct]
  · rfl

private theorem push_at {M N : Type} [Fintype M] [Fintype N]
    (j : M → N) (inj : Injective j) (x : Bits M) (i : M) : push j x (j i) = x i := by
  have single : Replication.read (ZMod 2) j (Pi.single (j i) 1) = Pi.single i 1 := by
    funext a
    change (Pi.single (j i) 1 : Bits N) (j a) = (Pi.single i 1 : Bits M) a
    simp only [Pi.single_apply, inj.eq_iff]
  have eq := pushDot j x (Pi.single (j i) 1)
  rwa [single, dotProduct_single, dotProduct_single, mul_one, mul_one] at eq

theorem restore : Restore := by
  intro M J _ _ n k j f inj cheap
  let B : Set (Option (Fin (n+1))) := {none}
  have cover : Bᶜ ⊆ Set.range some := by
    rintro (_ | i) out
    · exact (out rfl).elim
    · exact ⟨i,rfl⟩
  have cost := pullCost (push j ∘ f) Bᶜ (pad j f) some k
    (fun _ _ h ↦ Option.some.inj h) cover (fun _ _ _ ↦ rfl) cheap
  obtain ⟨V,rank,close⟩ := PrefixTest.extra _ B k cost
  refine ⟨V.map (readCols j), (Submodule.finrank_map_le _ _).trans ?_, ?_⟩
  · simpa [B] using rank
  intro i hi
  obtain ⟨v,hv,small⟩ := close i hi
  refine ⟨readCols j v, Submodule.mem_map_of_mem hv, ?_⟩
  unfold wt
  rw [← Set.ncard_image_of_injective _ inj]
  refine le_trans (Set.ncard_le_ncard ?_) small
  rintro _ ⟨a,hit,rfl⟩
  change push j (f i) (j a) - v (j a) ≠ 0
  rw [push_at j inj]
  exact hit

end GroupOptimization.GeneralDeltaIP.LinkedTest
