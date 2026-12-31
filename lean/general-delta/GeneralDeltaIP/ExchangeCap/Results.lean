import GeneralDeltaChallenges.ExchangePins
import GeneralDeltaIP.Cap.Descent
import GeneralDeltaIP.ZeroExtend.Results

/-! # Rational pinning, reduction, and the cost of additional pins -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Binary Cap Module Saturation
open scoped Classical

variable {E F : Type}

/-- Pinning with the original label set retained is a padded section. -/
private theorem pin_cap {X : Type} [Fintype X] (L : Submodule ℚ (X → ℚ)) (S : Set X) :
    rho (L ⊓ LinearMap.ker (restrictCoords ℚ S)) ≤ rho L := by
  have eq : L ⊓ LinearMap.ker (restrictCoords ℚ S) = padded Sᶜ (sectionSpace L Sᶜ) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro x ⟨hx,hz⟩
      have zero := LinearMap.mem_ker.mp hz
      rw [padded,mem_cutSum,Submodule.mem_bot,compl_compl]
      exact ⟨mem_sectionSpace.mpr ⟨x,hx,by rw [compl_compl]; exact zero,rfl⟩,zero⟩
    rw [padded,finrank_cutSum,finrank_bot,add_zero,
      finrank_sectionSpace_eq_finrank_inf_ker,compl_compl]
  rw [eq,(padded_eq _ _).1]
  exact rho_section_le L _

private theorem pin_rank {K X : Type} [Field K] [Fintype X]
    (L : Submodule K (X → K)) (S : Set X) :
    finrank K (project L S) + finrank K ↥(L ⊓ LinearMap.ker (restrictCoords K S)) =
      finrank K L :=
  finrank_map_add_finrank_inf_ker L (restrictCoords K S)

theorem offCap : OffCap := by
  intro F E _ _ L H
  let S := (Sum.inl : F → F ⊕ E) '' H
  have sub : modTwo (off F E ℚ L H) ≤ off F E (ZMod 2) (modTwo L) H := by
    intro x hx
    obtain ⟨z,⟨hz,zero⟩,rfl⟩ := mem_modTwo.mp hx
    refine ⟨mem_modTwo.mpr ⟨z,hz,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext i
    have van : (z i : ℚ) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
    exact (congrArg (Int.cast : ℤ → ZMod 2) (Int.cast_eq_zero.mp van)).trans Int.cast_zero
  refine ⟨pin_cap L S,sub,?_⟩
  rw [distance_of_le sub,finrank_modTwo]
  have rat := pin_rank L S
  have red := pin_rank (modTwo L) S
  rw [finrank_modTwo] at red
  have := rank_loss_le_log_rho L S
  unfold off
  dsimp only [S] at rat red this
  omega

private theorem off_union (L : Submodule ℚ (F ⊕ E → ℚ)) (H J : Set F) :
    off F E ℚ L (H ∪ J) = off F E ℚ (off F E ℚ L H) J := by
  have mem (U : Submodule ℚ (F ⊕ E → ℚ)) (A : Set F) (x : F ⊕ E → ℚ) :
      x ∈ off F E ℚ U A ↔ x ∈ U ∧ ∀ i ∈ A, x (.inl i) = 0 := by
    rw [off,Submodule.mem_inf,LinearMap.mem_ker]
    refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨_,Set.mem_image_of_mem _ hi⟩,?_⟩
    intro h
    funext i
    obtain ⟨_,j,hj,rfl⟩ := i
    exact h j hj
  ext x
  rw [mem,mem,mem]
  simp only [Set.mem_union,or_imp,forall_and,and_assoc]

theorem nested : Nested := by
  intro F E _ _ L H J
  rw [off_union]
  have sub : modTwo (off F E ℚ (off F E ℚ L H) J) ≤ modTwo (off F E ℚ L H) :=
    modTwo_mono inf_le_left
  refine ⟨sub,?_⟩
  rw [distance_of_le sub,finrank_modTwo,finrank_modTwo]
  let S := (Sum.inl : F → F ⊕ E) '' J
  rw [← pin_rank (off F E ℚ L H) S]
  change _ + finrank ℚ (off F E ℚ (off F E ℚ L H) J) - _ ≤ _
  rw [Nat.add_sub_cancel]
  apply (Submodule.finrank_le _).trans
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact Set.ncard_image_le

end GroupOptimization.GeneralDeltaIP.PathExchange
