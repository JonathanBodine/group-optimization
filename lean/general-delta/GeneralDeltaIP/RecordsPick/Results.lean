import GeneralDeltaChallenges.RecordsSeries

/-! # Choosing three fresh pairs invisible to the previous rows -/

namespace GroupOptimization.GeneralDeltaIP.Records

open Relations PairRepair CyclicTest Module Function
open scoped Classical

theorem pickOf (maj : Majority) : Pick := by
  intro I J C _ _ _ f c hard
  by_contra missing
  apply hard
  refine ⟨LinearMap.range (readCols c),
    (LinearMap.finrank_range_le _).trans_eq (finrank_pi (R := ZMod 2)), ?_⟩
  intro j _
  by_contra! far
  obtain ⟨p, witness⟩ := maj (f j) c (fun y ↦ far _ ⟨y,rfl⟩)
  exact missing ⟨j,p,witness⟩

theorem nextOf (find : Pick) : Next := by
  intro h
  refine ⟨h + 2^h, ?_⟩
  intro I J _ _ f B A ha hb hard
  let c : I → ↥B ⊕ Bits A := fun i ↦
    if hi : i ∈ B then .inl ⟨i,hi⟩ else .inr (fun j ↦ f j i)
  have bound : Fintype.card (↥B ⊕ Bits A) ≤ h + 2^h := by
    rw [Fintype.card_sum, Fintype.card_fun, ZMod.card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Nat.add_le_add hb (Nat.pow_le_pow_right (by decide) ha)
  obtain ⟨r,p,inj,tests⟩ := find f c (by
    rintro ⟨V,rank,fits⟩
    exact hard ⟨V,rank.trans bound,fits⟩)
  have clean (a) : p a false ∉ B ∧ p a true ∉ B ∧
      ∀ j ∈ A, f j (p a false) = f j (p a true) := by
    have eq := (tests a).1
    have ne : p a false ≠ p a true := by
      intro same
      exact (tests a).2 (congrArg (f r) same)
    by_cases left : p a false ∈ B <;> by_cases right : p a true ∈ B <;>
      simp [c,left,right,ne] at eq
    exact ⟨left,right,fun j hj ↦ congrFun eq ⟨j,hj⟩⟩
  refine ⟨⟨r,p⟩, ⟨?_,inj,fun i ↦ ⟨(clean i).1,(clean i).2.1,(tests i).2⟩⟩,
    fun j hj b ↦ (clean b).2.2 j hj⟩
  exact fun hr ↦ (tests 0).2 ((clean 0).2.2 r hr)

end GroupOptimization.GeneralDeltaIP.Records
