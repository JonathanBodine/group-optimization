import GeneralDeltaChallenges.Reserve

/-! # Choosing disjoint layers of representatives

Each layer takes one remaining arm of every private subgroup still
present. Every subgroup left after the last layer is therefore
represented in every layer. There are at most 2^|G| subgroups.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Reserve

open Finset

variable {G I : Type} [AddCommGroup G] [Fintype G] [DecidableEq I]

private theorem representatives (D : I → AddSubgroup G) (s : Finset I) :
    ∃ R ⊆ s, R.card ≤ 2^(Fintype.card G) ∧ ∀ i ∈ s, ∃ j ∈ R, D i = D j := by
  classical
  let key := fun i ↦ (D i : Set G)
  let types := s.image key
  have pick (t : types) : ∃ i ∈ s, key i = t.val := mem_image.mp t.property
  choose f mem eq using pick
  refine ⟨univ.image f, image_subset_iff.mpr (fun t _ ↦ mem t), ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_coe]
    simpa [Fintype.card_set] using card_le_univ types
  intro i hi
  let t : types := ⟨key i, mem_image_of_mem _ hi⟩
  exact ⟨f t, mem_image_of_mem _ (mem_univ t), SetLike.coe_injective (eq t).symm⟩

variable [Fintype I]

theorem layers (D : I → AddSubgroup G) (m : ℕ) :
    ∃ L : Fin m → Finset I, Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ j, (L j).card ≤ 2^(Fintype.card G)) ∧
      ∀ i, i ∉ univ.biUnion L → ∀ j, ∃ r ∈ L j, D i = D r := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ j ↦ j.elim0⟩
  | succ m ih =>
    obtain ⟨L, pw, small, reps⟩ := ih
    obtain ⟨R, sub, size, cover⟩ := representatives D (univ.biUnion L)ᶜ
    have fresh (j) : Disjoint R (L j) := disjoint_left.mpr fun i hi hj ↦
      (mem_compl.mp (sub hi)) (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
    refine ⟨Fin.cons R L, ?_, ?_, ?_⟩
    · intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · rename_i j
        simpa using fresh j
      · rename_i i
        simpa using (fresh i).symm
      · rename_i i j
        simpa using pw (show i ≠ j from fun h ↦ ne (congrArg Fin.succ h))
    · intro j
      cases j using Fin.cases with
      | zero => simpa using size
      | succ j => simpa using small j
    intro i hi j
    have old : i ∉ univ.biUnion L := by
      intro h
      obtain ⟨r, _, hr⟩ := mem_biUnion.mp h
      exact hi (mem_biUnion.mpr ⟨r.succ, mem_univ _, by simpa using hr⟩)
    cases j using Fin.cases with
    | zero => simpa using cover i (mem_compl.mpr old)
    | succ j => simpa using reps i old j

end GroupOptimization.GeneralDeltaIP.Packing.Reserve
