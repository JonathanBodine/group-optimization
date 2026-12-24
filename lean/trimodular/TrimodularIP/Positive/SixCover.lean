import TrimodularIP.Positive.Transfer
import TrimodularIP.Sites.Six

/-!
# Six hit sets on the original face, Section 10
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Finset Sites Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}
  {j : κ} {S : Set ι} {I : Finset ι} {P : Matrix (Fin n) (Fin s) ℤ}
  {u : Fin s → S} {i k : ι} {m : κ → ℤ}


/-- A cancellation of height 1/3 supplies an actual centered row on
the whole cone. No target exclusion is needed. -/
theorem cone_hit (h : Projection.LocalData D F γ I) {W : Finset ι}
    (hw : Projection.Hit h W) :
    ∃ a, ∀ y, 0 ≤ realMat D *ᵥ y →
      sumAt D W y - sumAt D I y / 3 ≤ -(F *ᵥ y) a := by
  obtain ⟨hs,q,hq,hb,he⟩ := hw
  obtain ⟨a,ha⟩ := Projection.one_upper D F hq.2 hb
  refine ⟨a,fun y hy ↦ le_trans ?_ (ha y hy)⟩
  rw [← Projection.normal_read h hq,Projection.normal_eval]
  have he' : sumAt D W y = ∑ i ∈ I, if i ∈ W then (realMat D *ᵥ y) i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    rfl
  rw [he',sumAt,sum_div,← sum_sub_distrib,
    Finset.sum_subtype I (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)]
  apply sum_le_sum
  intro i _
  have hp := hy i.val
  change 0 ≤ _ at hp
  dsimp only
  split
  · next hi => rw [he i hi]; linarith
  rcases Projection.hit_values h hq hb i with e|e <;> rw [e] <;> linarith

theorem Restriction.hit (c : Restriction D F γ S I P u) {W : Finset ι}
    (hw : Projection.Hit c.data W) : Hit D F S I W := by
  obtain ⟨a,ha⟩ := cone_hit c.data hw
  refine ⟨hw.1,a,fun y hy hn ↦ ?_⟩
  have he : realMat P *ᵥ (realMat (Face.read D u) *ᵥ y) = y := c.chart.inverse y hy
  specialize ha _ (show 0 ≤ realMat (D * P) *ᵥ (realMat (Face.read D u) *ᵥ y) by
    rw [restrict_eval,he]; exact hn)
  rwa [sumAt,sumAt,restrict_eval,he,← mulVec_mulVec,he] at ha

theorem Restriction.pair (c : Restriction D F γ S I P u) (hn : NoTwo D S I)
    (hi : i ∈ I) (hk : k ∈ I) (h : Single D F S I i k) :
    Projection.Hit c.data {i,k} := by
  have hp : ({i,k}:Finset ι).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hm : ¬ Projection.Marked (D * P) I {i,k} := fun hh ↦ by have := hh.1;omega
  have hs : ({i,k}:Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hk)
  exact (Projection.hit_iff c.data hs (c.noTwo hn) (by omega) hm).mpr ((c.single hi hk).mp h)

theorem local_six (h : Local D F γ j S I) (hn : NoTwo D S I) (hc : 2 ≤ I.card)
    (ha : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Single D F S I i k) :
    ∃ W : Fin 6 → Finset ι, (∀ a, Hit D F S I (W a)) ∧ ∀ i ∈ I, ∃ a, i ∈ W a := by
  have hi : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨s,P,u,c⟩ := h.restriction hi
  obtain ⟨i,hI⟩ := hi
  obtain ⟨k,hk,hki⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset ι).card < I.card by rw [card_singleton]; omega)
  have hne : i ≠ k := Ne.symm (by simpa using hki)
  have hp l hl hne := c.pair hn hI hl (ha i hI l hl hne)
  have hs : Projection.Hit c.data {i} := by
    obtain ⟨_,q,hq,hb,he⟩ := hp k hk hne
    refine ⟨singleton_subset_iff.mpr hI,q,hq,hb,fun t ht ↦ he t ?_⟩
    simp only [mem_singleton] at ht
    exact mem_insert.mpr (Or.inl ht)
  obtain ⟨Z,hZ,hh,hw⟩ := Projection.six c.data hI hs
  obtain ⟨q,hq,_⟩ := hw k hk hne.symm (hp k hk hne)
  have : Nonempty Z := ⟨⟨q,hq⟩⟩
  have hb : Fintype.card Z ≤ 6 := by simpa using hZ
  let e : Z → Fin 6 := fun q ↦ Fin.castLE hb (Fintype.equivFin Z q)
  have he : Injective e := by
    intro x y h
    exact (Fintype.equivFin Z).injective (Fin.ext (congrArg (Fin.val (n := 6)) h))
  refine ⟨fun a ↦ Projection.hitSet c.data (invFun e a).val,fun a ↦ ?_,fun l hl ↦ ?_⟩
  · obtain ⟨ht,hb,_⟩ := hh _ (invFun e a).property
    exact c.hit (Projection.hitSet_hit c.data ht hb)
  have hall : ∃ t : Z, l ∈ Projection.hitSet c.data t.val := by
    by_cases h : i = l
    · exact ⟨⟨q,hq⟩,h ▸ (hh q hq).2.2⟩
    obtain ⟨u,hu,hu'⟩ := hw l hl (Ne.symm h) (hp l hl h)
    exact ⟨⟨u,hu⟩,hu'⟩
  obtain ⟨t,ht⟩ := hall
  exact ⟨e t,by dsimp only; rw [leftInverse_invFun he t]; exact ht⟩

end GroupOptimization.TrimodularIP.Positive
