import GroupOptimization.Minimization.Replies

/-!
# Enumerating the pin pairs and computing their least minimizers

The height h of the enumeration is a computed input. Iteration h times builds the
padded lists, with storage polynomial in the final list length. Slot values remain
available after the ordinary calls, so the group tests need no further queries.
-/

namespace GroupOptimization.GroupSFM.Machine

universe w

variable {Ω : Type w} {E : Env Ω} {n h : Ω → ℕ}

def Value.pins {m : ℕ} (a : Pins (Fin m)) : Value := pair (.mask a.1) (.mask a.2)

namespace Run

theorem choicesList (hn : SP E (fun u ↦ .idx (n u)))
    (hh : SP E (fun u ↦ .idx (h u))) (size : Time E.N (fun u ↦ (n u + 1) ^ h u)) :
    SP E (fun u ↦ .list Value.mask (choices (List.finRange (n u)) (h u))) := by
  let s := fun u j ↦ Value.list Value.mask (choices (List.finRange (n u)) j)
  have store : Storage E h s (fun _ _ _ ↦ True) := by
    constructor
    · have w := (hn.idx_time.add hn.idx_time).add (.const 1)
      refine ((((size.mul w).add size).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
      let xs := choices (List.finRange (n i.1)) i.2.val
      have hl : xs.length ≤ (n i.1 + 1) ^ h i.1 := by
        unfold xs
        rw [choices_length, List.length_finRange]
        exact Nat.pow_le_pow_right (by omega) i.2.isLt.le
      exact (Value.list_words (xs := xs) (enc := Value.mask)
        (w := n i.1 + n i.1 + 1) (fun _ _ ↦ (Value.mask_words _).le)).trans
        (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hl) hl) 1)
    · exact (Small.const 0).mono fun i ↦ Value.list_width fun _ _ ↦ (Value.mask_width _).le
  refine hh.fold (s := s) ?_ store ?_
  · exact hn.empty.singleton (e := fun _ ↦ Value.mask) (a := fun u ↦ (∅ : Finset (Fin (n u))))
  · intro D l _ hs
    unfold s at hs ⊢
    have hp := (hn.finRange.pull l).product hs
    have hm := hp.listMap (B := fun i ↦ Finset (Fin (n i.1)))
      (d := fun _ ↦ Value.mask)
      (f := fun _ a ↦ Insert.insert a.1 a.2) fun _ _ ha ↦ ha.snd.insert ha.fst
    exact (hs.append hm).congr fun i ↦ by rw [choices]

theorem pairsList (hn : SP E (fun u ↦ .idx (n u))) (hh : SP E (fun u ↦ .idx (h u)))
    (size : Time E.N (fun u ↦ (n u + 1) ^ h u)) :
    SP E (fun u ↦ .list Value.pins (pairs (List.finRange (n u)) (h u))) := by
  have hx := hn.choicesList hh size
  exact hx.product hx

variable {a : ∀ u, Reply (Fin (n u)) ℚ} {c : Ω → ℚ}
variable {test : ∀ u, Fin (n u) → Reply (Fin (n u)) ℚ}

theorem raisedTest (hc : SP E (fun u ↦ .rat (c u)))
    (ha : SP E (fun u ↦ .reply (a u))) :
    SP E (fun u ↦ .bit (raised (c u) (a u))) := by
  refine (ha.fst.not.or (hc.ltQ ha.snd.snd)).congr fun u ↦ ?_
  cases a u <;> simp [raised]

theorem recoverSet (ha : SP E (fun u ↦ .reply (a u)))
    (ht : SP E (fun u ↦ .vec (n u) fun v ↦ .reply (test u v))) :
    SP E (fun u ↦ .reply (recover (a u) (test u))) := by
  have hm := ht.len.mask
    (X := fun u ↦ Finset.univ.filter fun v ↦ raised ((a u).getD (∅, 0)).2 (test u v)) ?_
  · refine (ha.fst.holds.ite (hm.someReply ha.snd.snd) ht.len.noReply).congr fun u ↦ ?_
    cases a u <;> simp [recover]
  · intro D l hi
    have hr := (ha.snd.snd.pull l).raisedTest ((ht.pull l).get (i := fun i ↦ i.2) hi)
    exact hr.congr fun i ↦ by simp

variable {d : ∀ u, Presentation (Fin (n u))} {P Q : ∀ u, Finset (Fin (n u))}
variable {f : ∀ u, Finset (Fin (n u)) → ℚ}
variable {solve : ∀ n, Cube (Fin n) ℚ}

theorem makeSlot (program : CubeProgram.{w} solve)
    (hf : ∀ u, SubmodularOn (d u).family (f u))
    (access : Access E (fun u ↦ (d u).family) f)
    (hd : SP E (fun u ↦ .presentation (d u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .reply (slot (explicit (List.finRange (n u)) (d u) (f u) (solve (n u)))
      (P u, Q u))) := by
  let call := fun u ↦ explicit (List.finRange (n u)) (d u) (f u) (solve (n u))
  have hb := ordinary program hf access hd hp hq
  have ht := hp.len.vec (x := fun u v ↦ .reply (call u (P u, Insert.insert v (Q u))))
    fun _ l hi ↦ ordinary program (fun i ↦ hf i.1) (access.pull l) (hd.pull l) (hp.pull l)
      ((hq.pull l).insert hi)
  refine (hb.both ht).share fun D _ h _ ↦ ?_
  exact h.fst.recoverSet (test := fun u v ↦ call u (P u, Insert.insert v (Q u))) h.snd

/-- Compute the entire array once, before selecting winners for individual labels. -/
theorem makeSlots (program : CubeProgram.{w} solve)
    (hf : ∀ u, SubmodularOn (d u).family (f u))
    (access : Access E (fun u ↦ (d u).family) f)
    (hd : SP E (fun u ↦ .presentation (d u)))
    (hh : SP E (fun u ↦ .idx (h u))) (size : Time E.N (fun u ↦ (n u + 1) ^ h u)) :
    SP E (fun u ↦ .list Value.reply
      ((pairs (List.finRange (n u)) (h u)).map
        (slot (explicit (List.finRange (n u)) (d u) (f u) (solve (n u)))))) := by
  have hp := hd.snd.fst.fst.len.pairsList hh size
  refine hp.listMap (B := fun u ↦ Reply (Fin (n u)) ℚ)
    (f := fun u ↦ slot (explicit (List.finRange (n u)) (d u) (f u) (solve (n u))))
    fun D l ha ↦ ?_
  exact makeSlot program (fun i ↦ hf i.1) (access.pull l) (hd.pull l) ha.fst ha.snd

end Run

end GroupOptimization.GroupSFM.Machine
