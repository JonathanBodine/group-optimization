import GeneralDeltaChallenges.CliqueFlat
import GroupOptimization.Elementary.Ramsey

/-! # A constant rational pattern inside a sufficiently large odd star

The color of an increasing pair records the first leaf's three entries
and both off-diagonal entries. We reserve the last selected leaf so
that every retained leaf occurs first in a selected pair.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix

namespace Extraction

variable {m n : ℕ} {P : Finset ℚ} {α β : Type} {A : Matrix α β ℚ}

theorem entry (h : InPalette P A) (a : α) (x : β) : A a x ∈ P := by
  simpa [det_fin_one] using h (fun _ : Fin 1 ↦ a) (fun _ ↦ x)

theorem select {C : Type} [Fintype C] [Nonempty C] (color : Fin m → Fin m → C)
    (size : Elementary.pairs (Fintype.card C) (n+1) ≤ m) :
    ∃ (e : Fin (n+1) ↪o Fin m) (c : C), ∀ i j, i < j → color (e i) (e j) = c := by
  let f := Fintype.equivFin C
  obtain ⟨S,card,k,same⟩ := Elementary.pair _ _ Fintype.card_pos m size
    (fun i j _ ↦ f (color i j))
  let e := S.orderEmbOfFin card
  refine ⟨e,f.symm k,fun i j lt ↦ f.eq_symm_apply.mpr ?_⟩
  exact same _ (S.orderEmbOfFin_mem card i) _ (S.orderEmbOfFin_mem card j) (e.strictMono lt)

theorem uniform {a : α} {x : β} {r : Fin m → α} {q : Fin m → β}
    (pal : InPalette P A) (star : OddStar A a x r q)
    (e : Fin (n+1) ↪o Fin m) (u v w d f : ℚ)
    (eq : ∀ i j, i < j → A a (q (e i)) = u ∧ A (r (e i)) x = v ∧
      A (r (e i)) (q (e i)) = w ∧ A (r (e i)) (q (e j)) = d ∧
      A (r (e j)) (q (e i)) = f)
    (hn : 2 ≤ n) : Uniform P n := by
  let z : Fin (n+1) := ⟨0,by omega⟩
  let t := Fin.last n
  have lt : z < t := show 0 < n by omega
  have ne := (e.strictMono lt).ne
  obtain ⟨hu,hv,hw,hd,hf⟩ := eq z t lt
  refine ⟨A a x,u,v,w,d,f,star.1,hu ▸ (star.2.1 _).1,hv ▸ (star.2.1 _).2,?_,?_,?_,?_⟩
  · rw [← hw]
    simpa using star.2.2 (e z) (e z)
  · rw [← hd]
    simpa [ne] using star.2.2 (e z) (e t)
  · rw [← hf]
    simpa [ne.symm] using star.2.2 (e t) (e z)
  let row : Axis n → α := Sum.elim (fun _ ↦ a) (fun i ↦ r (e i.castSucc))
  let col : Axis n → β := Sum.elim (fun _ ↦ x) (fun i ↦ q (e i.castSucc))
  have leaf (i : Fin n) := eq i.castSucc t (Fin.castSucc_lt_last i)
  have sub : A.submatrix row col = pattern n (A a x) u v w d f := by
    ext (i|i) (j|j)
    · rfl
    · exact (leaf j).1
    · exact (leaf i).2.1
    change A (r (e i.castSucc)) (q (e j.castSucc)) =
      if i = j then w else if i < j then d else f
    rcases lt_trichotomy i j with h|rfl|h
    · rw [ite_eq_right h.ne,ite_eq_left h]
      exact (eq _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)).2.2.2.1
    · rw [ite_eq_left rfl]
      exact (leaf i).2.2.1
    rw [ite_eq_right h.ne',ite_eq_right h.not_gt]
    exact (eq _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)).2.2.2.2
  rw [← sub]
  intro γ _ _ i j
  exact pal (row ∘ i) (col ∘ j)

end Extraction

theorem extract : Extract := by
  intro P n hn
  let C := ↥P × ↥P × ↥P × ↥P × ↥P
  refine ⟨Elementary.pairs (Fintype.card C) (n+1),?_⟩
  intro α β m A a x r q pal star large
  let val (i : α) (j : β) : P := ⟨A i j,Extraction.entry pal i j⟩
  let color (i j : Fin m) : C :=
    (val a (q i),val (r i) x,val (r i) (q i),val (r i) (q j),val (r j) (q i))
  have : Nonempty ↥P := ⟨val a x⟩
  obtain ⟨e,⟨u,v,w,d,f⟩,same⟩ := Extraction.select color large.le
  refine Extraction.uniform pal star e u v w d f ?_ hn
  intro i j lt
  have h := same i j lt
  exact ⟨congrArg (fun c ↦ c.1.val) h,congrArg (fun c ↦ c.2.1.val) h,
    congrArg (fun c ↦ c.2.2.1.val) h,congrArg (fun c ↦ c.2.2.2.1.val) h,
    congrArg (fun c ↦ c.2.2.2.2.val) h⟩

end GroupOptimization.GeneralDeltaIP.Clique
