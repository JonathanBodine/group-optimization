import GeneralDeltaIP.DeviceRead.Basic

/-! # Compressing the mark blocks does not increase nonregularity -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Replication Function Finset
open GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E M C : Type} {U : Space E} {r : C → Fin 3 → E} {J : Finset C}

/-- Each freely chosen center bit disappears when we take the differences. -/
theorem Apart.free_comap (apart : Apart r J) (U : Space E) :
    Free (U.comap (turn r J)) r J := by
  intro i hi
  have dis : Apart r (insert i (J.erase i)) := by rwa [insert_erase hi]
  have zero : turn r J (shift (r i)) = 0 := by
    rw [← insert_erase hi,dis.turn_insert (notMem_erase i J),LinearMap.comp_apply,
      dis.turn_shift (notMem_erase i J)]
    change shift (r i) + parity (r i) (shift (r i)) • shift (r i) = 0
    rw [parity_shift (apart.1 i hi),one_smul]
    funext a
    exact CharTwo.add_self_eq_zero _
  exact Submodule.mem_comap.mpr (zero.symm ▸ U.zero_mem)

theorem Even.map_comap_turn (even : Even U r J) :
    (U.comap (turn r J)).map (turn r J) = U := by
  refine le_antisymm (Submodule.map_comap_le _ _) ?_
  intro x hx
  have eq : turn r J x = x := by
    change x + ∑ i ∈ J, parity (r i) x • shift (r i) = x
    rw [sum_eq_zero (fun i hi ↦ by rw [even i hi x hx,zero_smul]),add_zero]
  exact ⟨x,Submodule.mem_comap.mpr (eq.symm ▸ hx),eq⟩

theorem compressionFlags_of_extract (extract : Extract) : CompressionFlags := by
  intro E M C _ _ _ t s Y f fr U hu
  obtain ⟨I,_,r,P,l,apart,even,inj,dis,eq⟩ := extract _ _ _ _ fr U hu
  have le := (readMinor U P l inj dis).1
  rw [eq] at le
  have bound := turnFlags _ r univ apart (apart.free_comap (U.map f))
  rw [even.map_comap_turn] at bound
  exact bound.trans le

end GroupOptimization.GeneralDeltaIP.Device
