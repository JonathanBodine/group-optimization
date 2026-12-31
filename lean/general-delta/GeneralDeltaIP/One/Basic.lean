import GeneralDeltaIP.One.Reduction
import GeneralDeltaIP.One.Transfer
import GeneralDeltaIP.One.Binary
import GeneralDeltaIP.Augment.Basic

/-! # Rational compression using at most one actual label

A binary rank loss can turn an order-one cut into a direct sum. In that
case we choose whichever rational operation has the correct binary image.
Otherwise an augmented TU space restores the original shore exactly.
-/

namespace GroupOptimization.GeneralDeltaIP.One

open Binary Replication Saturation Cap Splitting Module

variable {ι : Type} [Fintype ι]

theorem marker_outside {r : ℕ} (P : Submodule (ZMod 2) (ι → ZMod 2))
    (J : Fin r → ι) (j : ι) (hd : finrank (ZMod 2) P = r + 1)
    (hj : ∀ p ∈ P, (∀ i, p (J i) = 0) → p j = 0 → p = 0) : ∀ i, J i ≠ j := by
  rintro i rfl
  let f := read (ZMod 2) J
  have he : P ⊓ LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    have hpJ : ∀ i, p (J i) = 0 := congrFun (LinearMap.mem_ker.mp hp.2)
    rw [Submodule.mem_bot]
    exact hj p hp.1 hpJ (hpJ i)
  have ht := finrank_map_add_finrank_inf_ker P f
  have := (P.map f).finrank_le
  rw [finrank_pi, Fintype.card_fin] at this
  rw [he,finrank_bot,hd] at ht
  omega

theorem card_insert (X : Set ι) (j : X) :
    Nat.card ↥(insert j.val Xᶜ) ≤ Nat.card ↥(Xᶜ : Set ι) + 1 := by
  classical
  let f : ↥(Xᶜ : Set ι) ⊕ Unit → ↥(insert j.val Xᶜ) :=
    Sum.elim (fun i ↦ ⟨i.val,Set.mem_insert_of_mem _ i.property⟩)
      (fun _ ↦ ⟨j.val,Set.mem_insert _ _⟩)
  have hf : Function.Surjective f := by
    rintro ⟨i,hi⟩
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact ⟨.inr (),rfl⟩
    · exact ⟨.inl ⟨i,hi⟩,rfl⟩
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f hf

theorem compression : Compression := by
  classical
  intro ι _ L X _ hp hs ht
  by_cases hzero : cutOrder (modTwo L) X = 0
  · exact zero L X hp hs ht hzero
  have := order_le L X
  have h1 : cutOrder L X = 1 := by omega
  obtain ⟨hX,hY⟩ := exact_of_order_eq L X (by omega)
  let r := finrank ℚ (sectionSpace L X)
  have hd : finrank ℚ (project L X) = r + 1 := by
    rw [← cutOrder_add_finrank_sectionSpace,h1,add_comm]
  obtain ⟨B,hB,hne,hpB,hz,hu⟩ :=
    orderOneAugmentation _ _ (sectionSpace_le_project L X) hs hp hd
  rw [← hX] at hz
  rw [← hY] at hpB
  obtain ⟨A,hA⟩ := exists_presentation (sectionSpace L X)
  obtain ⟨J,hm⟩ := hA.exists_ne_zero
  have hbase : CoordinateBasis (sectionSpace L X) J := ⟨A,hA,hm⟩
  have hJ := (hbase.bijective hs).2
  have hsurj (v : Fin r → ZMod 2) : ∃ p ∈ sectionSpace (modTwo L) X, ∀ i, p (J i) = v i := by
    obtain ⟨p,he⟩ := hJ.2 v
    rw [hX]
    exact ⟨p.val,p.property,congrFun he⟩
  have hdim : finrank (ZMod 2) (project (modTwo L) X) = r + 1 := by
    rw [hY,finrank_modTwo,hd]
  obtain ⟨j,hj⟩ := exists_marker _ J hdim fun v ↦ by
    obtain ⟨p,hp,he⟩ := hsurj v
    exact ⟨p,sectionSpace_le_project _ _ hp,he⟩
  have hjJ := marker_outside _ J j hdim hj
  have hdis (i) : (J i).val ∉ insert j.val Xᶜ := by
    intro hi
    rcases Set.mem_insert_iff.mp hi with he | hi
    · exact hjJ i (Subtype.ext he)
    · exact hi (J i).property
  obtain ⟨κ,hκ,M,hM,hc,f,hf⟩ :=
    transfer L X J (insert j.val Xᶜ) hX hJ (Set.subset_insert _ _) hdis
  obtain ⟨g,hg⟩ := reconstruct _ X J j B hsurj hj hne hpB hz hu
  rw [residual,hf] at hg
  refine ⟨κ,hκ,M,hM,?_,?_,?_⟩
  · rw [h1]
    exact hc.trans_le (card_insert X j)
  · rw [hg]
    exact ((Expansion.refl.read f).edge hB hne _).read g
  · rw [d₂,hg]
    exact (regularDistance_copies_le _ _).trans
      ((hB.edge_le _ _ _).trans (regularDistance_copies_le _ _))

end GroupOptimization.GeneralDeltaIP.One
