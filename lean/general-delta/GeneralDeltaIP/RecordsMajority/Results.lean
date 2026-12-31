import GeneralDeltaChallenges.RecordsPick

/-! # Pairing minority entries within each colour -/

namespace GroupOptimization.GeneralDeltaIP.Records

open Relations Function
open scoped Classical

theorem majority : Majority := by
  intro I C _ v c far
  let fiber (d : C) (b : ZMod 2) := {i | c i = d ∧ v i = b}
  have chooseBit (d : C) : ∃ b : ZMod 2, {i | c i = d ∧ v i ≠ b}.ncard ≤
      (fiber d b).ncard := by
    have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases le_total (fiber d 0).ncard (fiber d 1).ncard with low | high
    · refine ⟨1, le_trans (Set.ncard_le_ncard ?_) low⟩
      exact fun i h ↦ ⟨h.1, (binary (v i)).resolve_right h.2⟩
    · refine ⟨0, le_trans (Set.ncard_le_ncard ?_) high⟩
      exact fun i h ↦ ⟨h.1, (binary (v i)).resolve_left h.2⟩
  choose y bound using chooseBit
  let miss (d : C) := {i | c i = d ∧ v i ≠ y d}
  have embed (d : C) : Nonempty (↥(miss d) ↪ ↥(fiber d (y d))) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    exact bound d
  let e (d : C) := (embed d).some
  let D := support (v - y ∘ c)
  have three : Nonempty (Fin 3 ↪ ↥D) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact far y
  obtain ⟨pick⟩ := three
  let a (i : Fin 3) : I := (pick i).val
  have err (i : Fin 3) : v (a i) ≠ y (c (a i)) :=
    sub_ne_zero.mp (pick i).property
  let b (i : Fin 3) : I := (e (c (a i)) ⟨a i, rfl, err i⟩).val
  have paired (i : Fin 3) : c (b i) = c (a i) ∧ v (b i) = y (c (a i)) :=
    (e (c (a i)) ⟨a i, rfl, err i⟩).property
  have dis (i j : Fin 3) : a i ≠ b j := by
    intro eq
    apply err i
    rw [eq, (paired j).1, (paired j).2]
  have ai : Injective a := Subtype.val_injective.comp pick.injective
  have bi : Injective b := by
    intro i j eq
    have same : c (a i) = c (a j) := (paired i).1.symm.trans ((congrArg c eq).trans (paired j).1)
    have move (k : Fin 3) (d : C) (hd : c (a k) = d) :
        b k = (e d ⟨a k, hd, hd ▸ err k⟩).val := by subst d; rfl
    rw [move i _ same, move j _ rfl] at eq
    exact ai (congrArg (fun x : miss (c (a j)) ↦ x.val) ((e _).injective (Subtype.ext eq)))
  refine ⟨fun i t ↦ if t then b i else a i, ?_, ?_⟩
  · rintro ⟨i,u⟩ ⟨j,w⟩ eq
    cases u <;> cases w
    · exact Prod.ext (ai eq) rfl
    · exact (dis i j eq).elim
    · exact (dis j i eq.symm).elim
    · exact Prod.ext (bi eq) rfl
  · exact fun i ↦ ⟨(paired i).1.symm, fun eq ↦ err i (eq.trans (paired i).2)⟩

end GroupOptimization.GeneralDeltaIP.Records
