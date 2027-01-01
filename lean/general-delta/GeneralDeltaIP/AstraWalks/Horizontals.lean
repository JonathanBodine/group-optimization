import GeneralDeltaChallenges.AstraWalksContacts

/-! # Selecting common horizontal contacts by successive averaging -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

private theorem double_count (F : Fin r → Finset (Fin n)) (J : Finset (Fin r)) :
    ∑ j ∈ J, ((F j).card : ℝ) = ∑ i : Fin n, ((J.filter fun j ↦ i ∈ F j).card : ℝ) := by
  calc
    _ = ∑ j ∈ J, ∑ i : Fin n, if i ∈ F j then (1 : ℝ) else 0 := by
      simp
    _ = _ := by rw [sum_comm]; simp [sum_boole]

theorem average {η : ℝ} (pos : 0 < η) {n : ℕ} (hn : 0 < n) (m t : ℕ)
    (F : Fin r → Finset (Fin n)) (J : Finset (Fin r))
    (large : (m : ℝ)*(8/η)^(t+1) < J.card)
    (many : ∀ j ∈ J, η*n/8 ≤ (F j).card) :
    ∃ i, (m : ℝ)*(8/η)^t < ((J.filter fun j ↦ i ∈ F j).card : ℝ) := by
  by_contra! none
  have ub := sum_le_sum (s := univ) (fun i _ ↦ none i)
  rw [← double_count] at ub
  have h := (sum_le_sum many).trans ub
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have p : 0 < η*n/8 := by positivity
  apply (mul_lt_mul_of_pos_right large p).not_ge
  apply h.trans
  rw [pow_succ]
  field_simp
  exact le_rfl

private theorem take_rows {η : ℝ} (pos : 0 < η) (hn : 0 < n) (m : ℕ)
    (F : Fin r → Finset (Fin n)) (t : ℕ)
    (J : Finset (Fin r)) (I : Finset (Fin n))
    (large : (m : ℝ)*(8/η)^t < J.card)
    (many : ∀ j ∈ J, η*n/8 ≤ ((F j \ I).card : ℝ) - t)
    (ok : ∀ j ∈ J, I ⊆ F j) :
    ∃ I' : Finset (Fin n), ∃ J' ⊆ J, I'.card = I.card+t ∧ m < J'.card ∧
      ∀ j ∈ J', I' ⊆ F j := by
  induction t generalizing J I with
  | zero =>
    rw [pow_zero,mul_one] at large
    exact ⟨I,J,Subset.rfl,rfl,by exact_mod_cast large,ok⟩
  | succ t ih =>
    obtain ⟨i,hi⟩ := average pos hn m t (fun j ↦ F j \ I) J large
      (fun j hj ↦ by linarith [many j hj,Nat.cast_nonneg (α := ℝ) t])
    let K := J.filter fun j ↦ i ∈ F j \ I
    have non : 0 < (K.card : ℝ) := lt_of_le_of_lt (by positivity) hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < K.card by exact_mod_cast non)
    have fresh := (mem_sdiff.mp (mem_filter.mp hj).2).2
    have enough (j) (h : j ∈ K) : η*n/8 ≤ ((F j \ insert i I).card : ℝ) - t := by
      have inc : F j \ I ⊆ insert i (F j \ insert i I) := by
        intro a ha
        simp only [mem_sdiff,mem_insert] at ha ⊢
        tauto
      have h' := (card_le_card inc).trans (card_insert_le _ _)
      have le : ((F j \ I).card : ℝ) ≤ ((F j \ insert i I).card : ℝ) + 1 := by exact_mod_cast h'
      have prev := many j (mem_filter.mp h).1
      push_cast at prev
      linarith
    obtain ⟨U,Z,sub,card,big,hit⟩ := ih K (insert i I) hi enough (fun j h ↦
      insert_subset (mem_sdiff.mp (mem_filter.mp h).2).1 (ok _ (mem_filter.mp h).1))
    rw [card_insert_of_notMem fresh] at card
    exact ⟨U,Z,sub.trans (filter_subset _ _),by omega,big,hit⟩

theorem pick_rows {η : ℝ} (pos : 0 < η) (hn : 0 < n) (m t : ℕ) (bound : 8*(t : ℝ) ≤ η*n)
    (F : Fin r → Finset (Fin n)) (J : Finset (Fin r))
    (large : ⌈(m : ℝ)*(8/η)^t⌉₊ < J.card)
    (many : ∀ j ∈ J, η*n/4 ≤ (F j).card) :
    ∃ I : Finset (Fin n), ∃ J' ⊆ J, I.card = t ∧ m < J'.card ∧
      ∀ j ∈ J', I ⊆ F j := by
  have a : (m : ℝ)*(8/η)^t < J.card := (Nat.le_ceil _).trans_lt (by exact_mod_cast large)
  simpa only [card_empty,zero_add] using take_rows pos hn m F t J ∅ a
    (fun j h ↦ by rw [sdiff_empty]; linarith [many j h]) (fun _ _ ↦ empty_subset _)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
