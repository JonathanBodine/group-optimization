import GeneralDeltaChallenges.CutPrice
import GeneralDeltaChallenges.ZeroExtend
import GeneralDeltaIP.DisjointCap.Results
import GeneralDeltaIP.Descent.Basic

/-! # Separating the two shores of a cut

Independent projections enlarge the space by exactly the cut order.
The cap multiplies across this separation. For the two individual
projected caps, a nonregular section on the opposite shore gives the
stronger bound of half the original cap.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Matrix Module Cap Binary
open scoped Classical

private theorem opposite {N : ℕ} (s : Fin N → Bool) (d : Bool) :
    (shore s d)ᶜ = shore s (!d) := by
  ext i
  cases d <;> simp [shore]

private theorem shore_congr {N : ℕ} (X : Submodule ℚ (Fin N → ℚ))
    {S T : Set (Fin N)} [hS : Fintype S] [hT : Fintype T] (eq : S = T) :
    rho (project X S) = rho (project X T) ∧
    rho (sectionSpace X S) = rho (sectionSpace X T) := by
  subst T
  cases Subsingleton.elim hS hT
  exact ⟨rfl,rfl⟩

theorem separate_eq : Separate := by
  intro N X s
  have sub := le_cutSum_project X (shore s false)
  unfold separate
  refine ⟨sub,?_,?_⟩
  · rw [distance_of_le sub,finrank_cutSum,cutOrder]
  rw [disjointCap]
  exact congrArg (rho (project X (shore s false)) * ·) (shore_congr X (opposite s false)).1

theorem to_supplied {N a k D : ℕ} (X : Submodule ℚ (Fin N → ℚ))
    (z : GroupSFM.Machine.Value) (cap : rho X ≤ D) (h : privateCut a k N X z) :
    supplied (D / 2) a k N X z := by
  obtain ⟨dist,s,eq,order,large⟩ := h
  refine ⟨dist,s,eq,order,fun d ↦ ?_⟩
  have pair := (rho_project_mul_section_compl_le X (shore s d)).trans cap
  rw [(shore_congr X (opposite s d)).2] at pair
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((Nat.mul_le_mul_left _ (large (!d))).trans pair)

private theorem split_padded {ι : Type} (S : Set ι)
    (U : Submodule ℚ (S → ℚ)) (V : Submodule ℚ (↥(Sᶜ : Set ι) → ℚ)) :
    padded S U ⊔ padded Sᶜ V = cutSum S U V := by
  apply le_antisymm
  · refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨hu,hz⟩ := mem_cutSum.mp hx
      exact mem_cutSum.mpr ⟨hu,(bot_le : ⊥ ≤ V) hz⟩
    obtain ⟨hv,hz⟩ := mem_cutSum.mp hx
    rw [compl_compl] at hz
    exact mem_cutSum.mpr ⟨(bot_le : ⊥ ≤ U) hz,hv⟩
  intro x hx
  obtain ⟨hu,hv⟩ := mem_cutSum.mp hx
  obtain ⟨y,zero,eq⟩ := exists_zero_extension S (restrictCoords ℚ S x)
  refine Submodule.mem_sup.mpr ⟨y,mem_cutSum.mpr ⟨eq.symm ▸ hu,
    by rw [Submodule.mem_bot,zero]⟩,x-y,mem_cutSum.mpr ⟨?_,?_⟩,by abel⟩
  · rwa [map_sub,zero,sub_zero]
  rw [compl_compl, Submodule.mem_bot, map_sub,eq,sub_self]

theorem padded_sup {N : ℕ} (X : Submodule ℚ (Fin N → ℚ)) (s : Fin N → Bool) :
    Binary.padded (shore s false) (Binary.project X (shore s false)) ⊔
      Binary.padded (shore s true) (Binary.project X (shore s true)) = separate X s := by
  have eq : shore s true = (shore s false)ᶜ := (opposite s false).symm
  rw [eq]
  exact split_padded _ _ _

end GroupOptimization.GeneralDeltaIP.Gain.Cut
