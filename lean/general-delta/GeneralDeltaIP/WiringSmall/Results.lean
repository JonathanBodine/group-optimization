import GeneralDeltaChallenges.WiringGap

/-! # Implementing small panels by matching their common equality classes -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Function Relations Anchors Signal
open scoped Classical

private theorem signatureTest (matchAll : Matching) (checks : LocalChecks)
    {n k : ℕ} (U : Kit (n+1)) (room : k < n+1) (route : arbitrary U k)
    (S : Set (Fin (n+1))) (size : S.ncard ≤ k) {C : Type} [Finite C]
    (sig : Label n → C) :
    U.allows (fun a b ↦ ∀ i : Label n, i.1 ∈ S → ∀ j : Label n, j.1 ∈ S →
      sig i = sig j → together a b i = together a b j) := by
  let l := fun i ↦ sig (i,false)
  let r := fun i ↦ sig (i,true)
  let I := (l '' S) ∩ (r '' S)
  let _ := Fintype.ofFinite I
  have small : Fintype.card I ≤ k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (show I ⊆ l '' S from Set.inter_subset_left)).trans
      (le_trans Set.ncard_image_le size)
  choose p hp ep using (fun t : I ↦ show ∃ i ∈ S, l i = t.val from t.property.1)
  choose q hq eq using (fun t : I ↦ show ∃ i ∈ S, r i = t.val from t.property.2)
  have ip : Injective p := fun i j h ↦ Subtype.ext ((ep i).symm.trans ((congrArg l h).trans (ep j)))
  have iq : Injective q := fun i j h ↦ Subtype.ext ((eq i).symm.trans ((congrArg r h).trans (eq j)))
  let pairs (v : Fin (n+1) → C) := {t : Fin (n+1) × Fin (n+1) |
    t.1 ∈ S ∧ t.2 ∈ S ∧ v t.1 = v t.2}
  have sub (v) : pairs v ⊆ S ×ˢ S := fun _ h ↦ ⟨h.1,h.2.1⟩
  have sr : readsOnly S (reflThrough p q) := by
    intro a b c same
    exact forall_congr' fun i ↦ by rw [same _ (hp i)]
  have left := checks U room route S _ size sr (matchAll U room route p q small ip iq)
    (pairs l) (sub l)
  have right := checks U room route S _ size (by
    intro a b c same
    apply and_congr Iff.rfl
    exact forall_congr' fun i ↦ by rw [same _ (hq i)])
    (U.mirror left) (pairs r) (sub r)
  apply U.pull U.same (U.mirror right)
  intro a a' b same
  subst a'
  constructor
  · rintro ⟨hr,hl,matched⟩
    have cross (i j) (hi : i ∈ S) (hj : j ∈ S) (h : l i = r j) : a i = b j := by
      let t : I := ⟨l i,⟨i,hi,rfl⟩,⟨j,hj,h.symm⟩⟩
      have first : a i = a (p t) := hl (i,p t) ⟨hi,hp t,(ep t).symm⟩
      have last : b (q t) = b j := hr (q t,j) ⟨hq t,hj,(eq t).trans h⟩
      exact first.trans ((matched t).trans last)
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj h
    cases x <;> cases y
    · exact hl (i,j) ⟨hi,hj,h⟩
    · exact cross i j hi hj h
    · exact (cross j i hj hi h.symm).symm
    · exact hr (i,j) ⟨hi,hj,h⟩
  · intro h
    refine ⟨fun t ht ↦ h (t.1,true) ht.1 (t.2,true) ht.2.1 ht.2.2,
      fun t ht ↦ h (t.1,false) ht.1 (t.2,false) ht.2.1 ht.2.2, ?_⟩
    exact fun t ↦ h (p t,false) (hp t) (q t,true) (hq t) ((ep t).trans (eq t).symm)

theorem smallPanelOf (matchAll : Matching) (checks : LocalChecks) : SmallPanel := by
  intro n k U room route D size
  let S := Prod.fst '' (D.bulk ∪ D.pins)
  let sig (i : Label n) := fun v : {v // agrees D v} ↦ v.val i
  have allow := signatureTest matchAll checks U room route S (le_trans Set.ncard_image_le size) sig
  apply U.pull U.same allow
  intro a a' b same
  subst a'
  constructor
  · intro h
    constructor
    · intro i hi j hj
      apply h i ⟨i,.inl hi,rfl⟩ j ⟨j,.inl hj,rfl⟩
      exact funext fun v ↦ v.property.1 i hi j hj
    · intro i j tie
      obtain ⟨hi,hj⟩ := D.uses _ _ tie
      apply h i ⟨i,.inr hi,rfl⟩ j ⟨j,.inr hj,rfl⟩
      exact funext fun v ↦ v.property.2 i j tie
  · intro h i _ j _ eq
    exact congrFun eq ⟨together a b,h⟩

end GroupOptimization.GeneralDeltaIP.Wiring
