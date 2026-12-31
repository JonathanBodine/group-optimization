import GeneralDeltaIP.CliqueRepair.Maximum
import GeneralDeltaIP.CliqueRepair.Parity
import GeneralDeltaIP.Binary.Duality

/-! # Restricting vertex potentials to repair all physical sections -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Relations Module

theorem repair_of_enlarge : CleanBound → Relations.Enlarge → Repair := by
  intro clean enlarge D hd
  obtain ⟨b,bound⟩ := clean D hd
  refine ⟨3*b,?_⟩
  intro E M _ _ L B q cap pot _
  let c := Sum.elim (0 : Bits E) (1 : Bits M)
  have dot (x : Bits (E ⊕ M)) : c ⬝ᵥ x = ∑ i, x (.inr i) := by
    simp [c,dotProduct,Fintype.sum_sum_type]
  have even : EvenMarks (dual B) := by
    intro x hx
    rw [← dot]
    exact mem_dual.mp hx _ pot.constant
  obtain ⟨s,r,maximal⟩ := Relations.maximum (dual B)
  obtain ⟨X,sec,hx,_,size⟩ := maximal.1
  have rb : r ≤ b := size ▸ bound L B q cap pot X sec hx
  obtain ⟨W,le,rank,gen⟩ := enlarge (dual B) s r even maximal
  -- Retain the constant potential by imposing one parity equation on W.
  let R := Parity.evenPart W
  have lower : dual B ≤ R :=
    fun x hx ↦ ⟨le hx,LinearMap.mem_ker.mpr (even x hx)⟩
  have upper : R ≤ W := inf_le_left
  refine ⟨dual R,?_,?_,?_,?_⟩
  · simpa using dual_antitone lower
  · have eq : finrank (ZMod 2) B + finrank (ZMod 2) (dual B) =
        finrank (ZMod 2) R + finrank (ZMod 2) (dual R) :=
      (finrank_add_finrank_dual B).trans (finrank_add_finrank_dual R).symm
    have h : finrank (ZMod 2) R ≤ finrank (ZMod 2) (dual B) + 3*r :=
      (Submodule.finrank_mono upper).trans rank
    change finrank (ZMod 2) B ≤ finrank (ZMod 2) (dual R) + 3*b
    omega
  · apply mem_dual.mpr
    intro x hx
    change x ⬝ᵥ c = 0
    rw [dotProduct_comm,dot]
    exact LinearMap.mem_ker.mp hx.2
  · rw [dual_dual]
    exact Parity.pairGen gen

end GroupOptimization.GeneralDeltaIP.Clique
