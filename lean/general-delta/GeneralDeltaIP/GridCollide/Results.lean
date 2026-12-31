import GeneralDeltaIP.GridCollide.Basic

/-! # Counting losses under contraction

The flats avoiding the contracted label split into fibers over the image.
Each fiber costs its cardinality minus one, so only collisions contribute.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block Finset
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F : Set (Set E)} {e : E} {j : ℕ}

namespace Collision

omit [Fintype E] in
private theorem card (A : Set (Set E)) [Fintype A] : A.toFinset.card = A.ncard := by
  rw [Set.toFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem count (U : Space E) (F : Set (Set E)) (e : E) :
    {P ∈ F | e ∉ P}.ncard =
    (reduceAt U F e).ncard +
      ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) := by
  let A := {P ∈ F | e ∉ P}
  let f := hull (center U {e})
  have maps : ∀ P ∈ A.toFinset, f P ∈ (reduceAt U F e).toFinset :=
    fun P hp ↦ Set.mem_toFinset.mpr ⟨P,Set.mem_toFinset.mp hp,rfl⟩
  calc
    _ = ∑ _P ∈ A.toFinset, (1 : ℕ) := by
      rw [sum_const,smul_eq_mul,mul_one,card]
    _ = ∑ Q ∈ (reduceAt U F e).toFinset, (1 + ((overFlat U F e Q).ncard - 1)) := by
      rw [← sum_fiberwise_of_maps_to maps]
      refine sum_congr rfl fun Q hq ↦ ?_
      have eq : A.toFinset.filter (fun P ↦ f P = Q) = (overFlat U F e Q).toFinset := by
        ext P
        rw [mem_filter, Set.mem_toFinset, Set.mem_toFinset]
        exact and_assoc
      obtain ⟨P,⟨hp,out⟩,same⟩ := Set.mem_toFinset.mp hq
      have pos : 0 < (overFlat U F e Q).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨P,hp,out,same⟩
      rw [sum_const,smul_eq_mul,mul_one,eq,card]
      omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card]

theorem excess (level : Level U j F) (e : E) :
    ∑ Q ∈ (reduceAt U F e).toFinset, ((overFlat U F e Q).ncard - 1) =
    ∑ Q ∈ (above U j F).toFinset, ((overFlat U F e Q).ncard - 1) := by
  have sum_eq (A : Set (Set E)) (sub : ∀ Q, 2 ≤ (overFlat U F e Q).ncard → Q ∈ A) :
      ∑ Q ∈ A.toFinset, ((overFlat U F e Q).ncard - 1) =
      ∑ Q, ((overFlat U F e Q).ncard - 1) := by
    refine sum_subset (subset_univ _) fun Q _ out ↦ ?_
    have := mt (sub Q) (mt Set.mem_toFinset.mpr out)
    omega
  refine (sum_eq _ ?_).trans (sum_eq _ (fun _ ↦ above_of_many level)).symm
  intro Q many
  obtain ⟨P,mem,out,same⟩ := (Set.ncard_pos (overFlat U F e Q).toFinite).mp (by omega)
  exact ⟨P,⟨mem,out⟩,same⟩

end Collision

theorem lossFormula : LossFormula := by
  intro E _ U j F e level _
  have split : {P ∈ F | e ∈ P}.ncard + {P ∈ F | e ∉ P}.ncard = F.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard F {P | e ∈ P}
  rw [Collision.count U, Collision.excess level] at split
  omega

end GroupOptimization.GeneralDeltaIP.Grid
