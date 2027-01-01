import GeneralDeltaIP.AstraWalks.Resize
import GeneralDeltaIP.RemovalSum.Results

/-! # Appendix P.8. Simultaneous shrinkage under the exact joint budget. -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5

open private cut_insert from GeneralDeltaIP.RemovalSum.Results

variable {V J : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℝ}
  {M b : ℝ} {B S : Finset V}

private theorem cut_estimate (A : Finset J) (R : J → Finset V)
    (reward : RealReward L F) (base : B ∈ L) (keep : S ∈ L)
    (disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i) (R j))
    (cuts : ∀ i ∈ A, B \ R i ∈ L ∧ M - F (B \ R i) ≤ b) :
    (∀ i ∈ A, B \ (R i \ S) ∈ L) ∧
    (B ∩ S) \ A.biUnion R ∈ L ∧
    (∑ i ∈ A, (M - F (B \ (R i \ S)))) ≤
      (A.card : ℝ) * b + (F ((B ∩ S) \ A.biUnion R) - F (B ∩ S)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using reward.inter base keep
  | @insert i A fresh ih =>
    obtain ⟨legal, prev, estimate⟩ := ih
      (fun j hj k hk ↦ disj j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj ↦ cuts j (mem_insert_of_mem hj))
    obtain ⟨one, price⟩ := cuts i (mem_insert_self ..)
    let C := (B ∩ S) \ A.biUnion R
    have union : C ∪ (B \ R i) = B \ (R i \ S) := by
      ext x
      have apart : x ∈ R i → x ∉ A.biUnion R := by
        intro hx hu
        obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hu
        exact disjoint_left.mp (disj i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj fresh).symm) hx hy
      simp only [C, mem_union, mem_sdiff, mem_inter]
      tauto
    have inter : C ∩ (B \ R i) = (B ∩ S) \ (insert i A).biUnion R := by
      rw [cut_insert]
      ext x
      simp only [C, mem_inter, mem_sdiff]
      tauto
    refine ⟨?_, inter ▸ reward.inter prev one, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact union ▸ reward.union prev one
      · exact legal j hj
    · rw [sum_insert fresh, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, ← inter, ← union]
      linarith only [reward.sup prev one, estimate, price]

theorem shrinking : Shrinking := by
  intro V K _ _ m d L F M b f B t r bound hb hf stock
  have deg : Degree (Fintype.card (Fin d)) f := by simpa using hf
  have empty : M - b ≤ F B := by
    have e : univ.biUnion (fun _ : Fin m ↦ (∅ : Finset V)) = ∅ := by ext; simp
    simpa [e] using (stock.remove (fun _ ↦ ∅) (fun _ ↦ .inl rfl)).2
  have offers (i : Fin m) (A) : B \ (t i).cut A ∈ L ∧ M - b ≤ F (B \ (t i).cut A) := by
    let Y := fun j ↦ if i = j then (t i).cut A else ∅
    have id : univ.biUnion Y = (t i).cut A := by
      ext x
      simp only [Y,mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨j,hx⟩
        split at hx
        · exact hx
        · contradiction
      exact fun h ↦ ⟨i,by simpa using h⟩
    rw [← id]
    apply stock.remove
    intro j
    by_cases a : i = j
    · subst j
      exact .inr ⟨A,by simp [Y]⟩
    exact .inl (by simp [Y,a])
  choose mark slot keep using fun i ↦ shrinkOne r bound stock.mem hb deg
    (stock.good i) (offers i)
  have whole (i j) : mark i j ∈ (t i).whole :=
    mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,slot i j⟩)
  refine ⟨mark,slot,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change mark i j = mark k l at eq
    have ik : i = k := by
      by_contra ne
      exact disjoint_left.mp (stock.split i k ne) (whole i j) (eq.symm ▸ whole k l)
    subst k
    have jl : j = l := by
      by_contra ne
      exact disjoint_left.mp ((stock.good i).apart j (mem_univ _) l (mem_univ _) ne)
        (slot i j) (eq.symm ▸ slot i l)
    rw [jl]
  intro S hs avoid h
  have cuts (i : Fin m) : B \ (t i).whole ∈ L ∧ M - F (B \ (t i).whole) ≤ b := by
    obtain ⟨mem, val⟩ := offers i univ
    exact ⟨mem, by unfold Tile.whole; linarith only [val]⟩
  obtain ⟨legal,rest,total⟩ := cut_estimate univ (fun i ↦ (t i).whole) r stock.mem hs
    (fun i _ j _ ↦ stock.split i j) (fun i _ ↦ cuts i)
  have pos (i) : 0 ≤ h i :=
    sub_nonneg.mpr (bound _ (legal i (mem_univ i)) sdiff_subset)
  refine ⟨fun i ↦ ⟨legal i (mem_univ i),pos i⟩,?_,
    sub_nonneg.mpr (bound _ (r.inter stock.mem hs) inter_subset_left),?_⟩
  · simp only [card_univ,Fintype.card_fin] at total
    exact total.trans (add_le_add le_rfl
      (sub_le_sub (bound _ rest (sdiff_subset.trans inter_subset_left)) le_rfl))
  intro i
  obtain ⟨Z,sub,nz,price⟩ := keep i S hs (avoid i)
  refine ⟨Z,sub,nz,?_⟩
  rintro Y (rfl | ⟨J,rfl⟩)
  · rw [sdiff_empty]
    refine ⟨stock.mem,?_⟩
    have h0 := pos i
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg h0 hb)]
  simpa [Paid,h] using price J

end GroupOptimization.GeneralDeltaIP.AstraWalks
