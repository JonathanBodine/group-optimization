import GeneralDeltaIP.AstraTree.Step

/-! # Polynomial storage of each table and bit lengths throughout the counted loop -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {P : ∀ i, Plan (U i).N}
  {s : ∀ i, (P i).State (J := U i)} {j : ∀ i, (P i).Slot}
  {D k g : ℕ} {W B r : Ω → ℕ}

open RationalTape

theorem words_table {J : Box} (T : J.Table) (h : J.I.L.m ≤ g) :
    T.code.words ≤ T.len * (J.N + J.N + g + 3) + T.len + 1 := by
  have row (i) (_ : i ∈ (univ : Finset (Fin T.len))) :
      (T.row i).code.words ≤ J.N + J.N + g + 3 := by
    simp only [Entry.code, Value.words,Value.integerVector,Value.rats_words,Value.element]
    have e := (J.I.L.e.symm (T.row i).label).isLt
    omega
  have t := Finset.sum_le_sum row
  simpa [Table.code,Value.words] using Nat.add_le_add_left (Nat.add_le_add_left t T.len) 1

theorem words_state {J : Box} {Q : Plan J.N} {s : Q.State (J := J)} {W B r : ℕ}
    (v : Q.Valid (J := J) D k g W B) (u : s.Inv D k g W B r) :
    let b := bound J.N D k g W B
    s.code.words ≤ (Q.t + Q.t + 1) + (Q.t * (b * (J.N + J.N + g + 3) + b + 1) + Q.t + 1) + 1 := by
  let b := bound J.N D k g W B
  have per (i : Q.Slot) (_ : i ∈ univ) :
      (s.table i).code.words ≤ b * (J.N + J.N + g + 3) + b + 1 :=
    (words_table _ v.size).trans (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_right _ (u.rooms i)) (u.rooms i)) _)
  have t := Finset.sum_le_sum per
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  simp only [State.code, Value.mask, Value.words,Finset.sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul, mul_one]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_right t _) _) _) _

theorem smaller {a b : ℤ} (h : |a| ≤ |b|) : ratSize (a : ℚ) ≤ ratSize (b : ℚ) := by
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at h
  have s : a.natAbs ≤ b.natAbs := by exact_mod_cast h
  simp only [ratSize,Rat.num_intCast,Rat.den_intCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size s) _) _

theorem bits_state {J : Box} {Q : Plan J.N} {s : Q.State (J := J)} {W B r : ℕ}
    (u : s.Inv D k g W B r) : s.code.width ≤ J.src.width := by
  refine max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _) (Finset.sup_le fun i _ ↦ ?_)
  refine Finset.sup_le fun j _ ↦ max_le (Value.rats_width fun v ↦ ?_) (Nat.zero_le _)
  have h : i ∈ s.active := by
    by_contra e
    exact Nat.not_lt_zero _ (j.isLt.trans_eq (u.wait i e))
  have f := (u.good i h).valid j
  have b := within_pad f
  have l := b.1 v
  have p := b.2 v
  have c : |((s.table i).row j).x v| ≤ |J.l v| ∨ |((s.table i).row j).x v| ≤ |J.u v| := by
    by_cases e : v ∈ Q.set i
    · rw [pad_on e] at l p
      rcases le_total 0 (((s.table i).row j).x v) with pos|neg
      · exact Or.inr (by rw [abs_of_nonneg pos]; exact p.trans (le_abs_self _))
      exact Or.inl (by rw [abs_of_nonpos neg]; exact (neg_le_neg l).trans (neg_le_abs _))
    rw [pad_off e] at l p
    rw [le_antisymm p l,abs_zero]
    exact Or.inl (abs_nonneg _)
  refine le_trans ?_ (le_max_right J.I.input.width _)
  rcases c with a|a
  · exact ((smaller a).trans (Value.rats_entry (intVec ℚ J.l) v)).trans (le_max_left ..)
  exact ((smaller a).trans (Value.rats_entry (intVec ℚ J.u) v)).trans (le_max_right ..)

theorem loop (hs : ∀ i, E.oracle i = silent) (a : SP E (fun i ↦ (P i).code)) (z : SP E (fun i ↦ (U i).src))
    (b : SP E (fun i ↦ (s i).code))
    (v : ∀ i, (P i).Valid (J := U i) D k g (W i) (B i))
    (u : ∀ i, (s i).Inv D k g (W i) (B i) 0)
    (w : Time E.N W) (f : Time E.N B) :
    SP E (fun i ↦ ((s i).state (P i).t).code) := by
  refine a.snd.len.fold (s := fun i j ↦ ((s i).state j).code) b ⟨?_,?_⟩ ?_
  · have n := z.snd.fst.len.idx_time
    have t := a.snd.len.idx_time
    have l : Time E.N (fun i ↦ limit (U i).N D k g (W i) (B i)) :=
      (Small.const g).mul ((((Small.const 1).add ((n.mul (.const D)).mul w)).pow k).add f)
    have k : Time E.N (fun i ↦ bound (U i).N D k g (W i) (B i)) :=
      (((Small.const 3).mul l).add (.const 1)).pow 3
    have cells := ((k.mul (((n.add n).add (.const g)).add (.const 3))).add k).add (.const 1)
    have time := (((t.add t).add (.const 1)).add (((t.mul cells).add t).add (.const 1))).add (.const 1)
    exact (time.pull Sigma.fst).mono fun i ↦ words_state (v i.1) (State.always (v i.1) (u i.1) _)
  · obtain ⟨_,_,he,fit,_⟩ := z
    obtain ⟨d,h⟩ := fit.bits
    have hz (i) := he i
    simp_rw [hs] at hz
    exact ⟨d,fun i B e ↦ (bits_state (State.always (v i.1) (u i.1) i.2.val)).trans
      ((he i.1).sized.2.2.2.2.trans (h i.1 B ⟨e.1,by rw [(hz i.1).silent.2]; exact Nat.zero_le _⟩))⟩
  intro V l _ t
  exact stepCode (E := V) (U := fun i ↦ U i.1) (P := fun i ↦ P i.1)
    (s := fun i ↦ (s i.1).state i.2.val) (z.fst.pull l) (a.pull l) t
    (fun i ↦ State.always (v i.1) (u i.1) i.2.val)

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan
