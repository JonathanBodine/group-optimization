import GeneralDeltaIP.CliqueCount.Support

/-! # Counting the active points of a complete difference list

For each nonzero shift supported on S at most h+1 unit projections
have this shift. The active points project to these units or zero.
The two-coordinate exceptional case uses the ambient dimension directly.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Function
open scoped Classical

namespace Counting

variable {M T : Type} [Fintype M] [DecidableEq M] {a h : ℕ}

omit [DecidableEq M] in
theorem shifts {S : Set M} (small : S.ncard ≤ a) :
    {z : M → ZMod 2 | support z ⊆ S}.ncard ≤ 2 ^ a := by
  let X := {z : M → ZMod 2 | support z ⊆ S}
  let read := fun z : ↥X ↦ fun j : S ↦ z.val j
  have one : Injective read := by
    intro z w eq
    apply Subtype.ext
    funext j
    by_cases hit : j ∈ S
    · exact congrFun eq ⟨j,hit⟩
    have hz : z.val j = 0 := by_contra fun ne ↦ hit (z.property ne)
    have hw : w.val j = 0 := by_contra fun ne ↦ hit (w.property ne)
    rw [hz,hw]
  have le := Nat.card_le_card_of_injective read one
  rw [Nat.card_coe_set_eq,Nat.card_fun,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,ZMod.card] at le
  exact le.trans (Nat.pow_le_pow_right (by decide) small)

theorem union (p : T → M → ZMod 2) (X : Set (M → ZMod 2))
    (each : ∀ z ∈ X, (shifted p z).ncard ≤ h + 1) :
    (⋃ z ∈ X, shifted p z).ncard ≤ X.ncard * (h+1) := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => simp
  | @insert z X hz _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hz,Nat.succ_mul,add_comm (X.ncard * _)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (each z (Set.mem_insert _ _))
      (ih fun _ h ↦ each _ (Set.mem_insert_of_mem _ h)))

end Counting

open Counting

theorem countPoints : CountPoints := by
  intro a h
  refine ⟨2^a * max 4 (1 + 2^a * (h+1)),?_⟩
  intro M T ι _ _ _ _ _ A p S pts sc sparseS limit
  by_cases few : Sᶜ.ncard ≤ 2
  · have dim : Nat.card M ≤ a + 2 := by
      rw [← Set.ncard_univ]
      have le := Set.ncard_union_le S Sᶜ
      rw [Set.union_compl_self] at le
      omega
    have le := Nat.card_le_card_of_injective p pts.inj
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card] at le
    have upper := le.trans (Nat.pow_le_pow_right (by decide) dim)
    rw [pow_add] at upper
    refine le_trans ?_ (Nat.mul_le_mul_left _ (le_max_left ..))
    exact (Set.ncard_le_ncard (Set.subset_univ (Active p))).trans (by simpa using upper)
  let X := {z : M → ZMod 2 | support z ⊆ S}
  let Y := ⋃ z ∈ X \ {0}, shifted p z
  let F := insert (0 : M → ZMod 2) ((fun j ↦ Pi.single j (1 : ZMod 2)) '' Y)
  have xs : X.ncard ≤ 2^a := shifts sc
  have ys : Y.ncard ≤ 2^a * (h+1) :=
    (Counting.union p (X \ {0}) (h := h) (fun z hz ↦ limit z hz.2)).trans
      (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard Set.sdiff_subset).trans xs))
  have fs : F.ncard ≤ 1 + 2^a * (h+1) := by
    rw [add_comm]
    exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right (le_trans Set.ncard_image_le ys) _)
  have sub : p '' (Active p) ⊆ (fun z : (M → ZMod 2) × (M → ZMod 2) ↦ z.2 + z.1) '' (X ×ˢ F) := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases inside : support (p t) ⊆ S
    · exact ⟨(p t,0),⟨inside,Set.mem_insert ..⟩,zero_add _⟩
    obtain ⟨j,hit,out⟩ := Set.not_subset.mp inside
    obtain ⟨z,sz,ne,mem⟩ := repeated pts sparseS (lt_of_not_ge few) ht hit out
    have jY : j ∈ Y := Set.mem_iUnion₂.mpr ⟨z,⟨sz,ne⟩,mem⟩
    exact ⟨(S.indicator (p t),Pi.single j 1),⟨Set.support_indicator_subset ..,
      .inr ⟨j,jY,rfl⟩⟩,(extra pts sparseS (lt_of_not_ge few) hit out).symm⟩
  have le := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [Set.ncard_image_of_injective _ pts.inj,Set.ncard_prod] at le
  exact le.trans (Nat.mul_le_mul xs (fs.trans (le_max_right ..)))

end GroupOptimization.GeneralDeltaIP.Clique
