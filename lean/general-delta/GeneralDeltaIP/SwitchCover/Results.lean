import GeneralDeltaChallenges.SwitchTriangle

/-! # Covering all sparse words by the supports of a sparse basis -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Function Module Submodule
open scoped Classical

private theorem union_bound {V : Type} [Fintype V] (B : Set (Bits V)) (k : ℕ)
    (small : ∀ x ∈ B, wt x ≤ k) :
    (⋃ x ∈ B, support x).ncard ≤ B.ncard * k := by
  induction B, Set.toFinite B using Set.Finite.induction_on with
  | empty => simp
  | @insert x B hx _ ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hx, Nat.succ_mul, add_comm (B.ncard * k)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small x (Set.mem_insert _ _))
      (ih fun y hy ↦ small y (Set.mem_insert_of_mem _ hy)))

/-- A coordinate vanishing on a basis of sparse words vanishes on every sparse word. -/
theorem cover : Cover := by
  intro V _ U k
  let T := {x : Bits V | x ∈ U ∧ wt x ≤ k}
  obtain ⟨B,sub,_,spans,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) (id : Bits V → Bits V)) (Set.empty_subset T)
  rw [Set.image_id, Set.image_id] at spans
  have rank : B.ncard ≤ finrank (ZMod 2) U := by
    have hi : LinearIndependent (ZMod 2) (Subtype.val : B → Bits V) := ind
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← finrank_span_eq_card hi,
      Subtype.range_coe]
    exact Submodule.finrank_mono (span_le.mpr fun _ h ↦ (sub h).1)
  refine ⟨⋃ x ∈ B, support x, ?_, ?_⟩
  · rw [Nat.mul_comm k]
    exact (union_bound B k fun _ h ↦ (sub h).2).trans (Nat.mul_le_mul_right k rank)
  intro x hx light v hv
  by_contra miss
  have zero : span (ZMod 2) B ≤ LinearMap.ker (LinearMap.proj v : Bits V →ₗ[ZMod 2] ZMod 2) := by
    apply span_le.mpr
    intro y hy
    exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ miss (Set.mem_biUnion hy ne))
  exact hv (LinearMap.mem_ker.mp (zero (spans ⟨hx,light⟩)))

end GroupOptimization.GeneralDeltaIP.Switch
