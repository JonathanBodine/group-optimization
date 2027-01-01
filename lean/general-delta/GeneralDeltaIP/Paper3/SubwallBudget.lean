import GeneralDeltaIP.Paper3.DiamondThin
import GeneralDeltaIP.Cost.Basic
import GeneralDeltaIP.Restore.Deficit
import GeneralDeltaIP.Minors.Step
import GeneralDeltaIP.Descent.Cap
import GeneralDeltaIP.Replication.Spectrum

/-!
# A projection budget for binary discrepancies and resaturation
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

variable [Fintype E]

theorem codim_le (U W : Space E) (S : Set E) :
    codimSum (project U S) (project W S) ≤ codimSum U W :=
  Nat.add_le_add (deficit_map_le U W _) (deficit_map_le W U _)

theorem smaller {z : Bits E} (hz : z ∈ U) (no : z ∉ W) (match' : ∃ y ∈ W, Set.EqOn y z S) :
    codimSum (project U S) (project W S) < codimSum U W := by
  let f := restrictCoords (ZMod 2) S
  obtain ⟨y,hy,agree⟩ := match'
  have strict : W ⊓ LinearMap.ker f < (U ⊔ W) ⊓ LinearMap.ker f := by
    refine lt_of_le_not_ge (inf_le_inf_right _ le_sup_right) ?_
    intro wrong
    have clean : z - y ∈ (U ⊔ W) ⊓ LinearMap.ker f := by
      refine ⟨(U ⊔ W : Space E).sub_mem ((show U ≤ U ⊔ W from le_sup_left) hz)
        ((show W ≤ U ⊔ W from le_sup_right) hy),LinearMap.mem_ker.mpr ?_⟩
      exact funext fun i ↦ sub_eq_zero.mpr (agree i.property).symm
    exact no ((Submodule.sub_mem_iff_left W hy).mp (wrong clean).1)
  refine Nat.add_lt_add_of_lt_of_le ?_ (deficit_map_le W U f)
  change deficit (U.map f) (W.map f) < _
  rw [deficit_eq_sup,deficit_eq_sup,← Submodule.map_sup]
  have := Submodule.finrank_lt_finrank_of_lt strict
  have := finrank_map_add_finrank_inf_ker W f
  have := finrank_map_add_finrank_inf_ker (U ⊔ W) f
  have := Submodule.finrank_mono (show W.map f ≤ (U ⊔ W).map f from Submodule.map_mono le_sup_right)
  omega

/-- Using twice the cap avoids logarithms. The coarser bound still gives
linear order for each fixed pair of parameters. -/
def cost (L : Submodule ℚ (E → ℚ)) (W : Space E) := 2 * rho L + codimSum (modTwo L) W

theorem gain (L : Submodule ℚ (E → ℚ)) (S : Set E) :
    codimSum (modTwo (project L S)) (project (modTwo L) S) + rho (project L S) ≤ rho L := by
  rw [codimSum_comm,codimSum_of_le (project_modTwo_le _ _),← distance_of_le (project_modTwo_le _ _),
    distance_comm]
  let h := distance (modTwo (project L S)) (project (modTwo L) S)
  have pow : h + 1 ≤ 2^h := Nat.lt_two_pow_self
  have pos := rho_pos (project L S)
  calc
    _ = h + rho (project L S) := rfl
    _ ≤ (h+1) * rho (project L S) := by rw [Nat.add_mul,one_mul]; gcongr; exact Nat.le_mul_of_pos_right _ pos
    _ ≤ _ := (Nat.mul_le_mul_right _ pow).trans (project_distance_mul_cap L S)

theorem decreases (h : rho (project L S) < rho L ∨
    codimSum (project (modTwo L) S) (project W S) < codimSum (modTwo L) W) :
    cost (project L S) (project W S) < cost L W := by
  have := gain L S
  have := codim_le (modTwo L) W S
  have := codimSum_triangle (modTwo (project L S)) (project (modTwo L) S) (project W S)
  unfold cost
  omega

theorem initial {D b : ℕ} (cap : rho L ≤ D) (near : distance (modTwo L) W ≤ b) :
    cost L W ≤ 2*D + 2*b := by
  have := codimSum_le_twice_distance (modTwo L) W
  unfold cost
  omega

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
