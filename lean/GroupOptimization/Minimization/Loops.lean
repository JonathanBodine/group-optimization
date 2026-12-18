import GroupOptimization.Minimization.Control

/-!
# Tabulation and bounded iteration

Invariants can accumulate information about the answers so far. Bounds on loop-state
width are required uniformly over all iterations to avoid iterating a polynomial growth
factor a polynomial number of times.
-/

namespace GroupOptimization.GroupSFM.Machine

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {P : Ω → ℕ → Prop}

private theorem index_small (h : Time E.N n) :
    Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
  (h.pull Sigma.fst).mono fun i ↦ i.2.isLt

private theorem seen_each {u : Ω} {B : ℕ} {a : Ω → Cost} {b : Steps n → Cost}
    (h : E.after (fun u ↦ (a u).join (.many fun i ↦ b ⟨u, i⟩)) u B)
    (i : Fin (n u)) : (b ⟨u, i⟩).seen ≤ B :=
  (Cost.many_le (a := fun j ↦ b ⟨u, j⟩) i).2.1.trans ((le_max_right _ _).trans h.2)

private theorem block {D : Env (Steps n)} {a : Ω → Cost} {b : Steps n → Cost}
    (hn : Time E.N n) (ha : Fit E a) (hb : Fit D b)
    (dim : D.N = fun i ↦ E.N i.1)
    (pre : ∀ u B, E.after (fun u ↦ (a u).join (.many fun i ↦ b ⟨u, i⟩)) u B →
      ∀ i : Fin (n u), D.pre ⟨u, i⟩ B) :
    Fit E (fun u ↦ (a u).join (.many fun i ↦ b ⟨u, i⟩)) := by
  have ht := hb.time
  have hw := hb.bits
  rw [dim] at ht hw
  constructor
  · have hs := Small.sum (f := fun u i ↦ (b ⟨u, i⟩).time) ht hn
    exact (ha.time.add (hs.add ((hn.add (.const 1)).pow 2))).add (.const 1)
  · refine Small.max (ha.bits.restrict fun _ _ h ↦ ⟨h.1, (le_max_left _ _).trans h.2⟩) ?_
    refine Small.sup (f := fun u i ↦ (b ⟨u, i⟩).bits) ?_
    exact hw.restrict fun i B t ↦ ⟨pre _ _ t i.2, seen_each t i.2⟩

variable {x : ∀ u, Fin (n u) → Value} {post : ∀ u, Fin (n u) → ℕ → Prop}

/-- Uniform tabulation from a computed length and one fixed body. -/
theorem Run.tab (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) →
      Run D (fun i ↦ x i.1 i.2) (fun i ↦ post i.1 i.2)) :
    Run E (fun u ↦ .vec (n u) (x u)) (fun u B ↦ ∀ i, post u i B) := by
  have hn := count.idx_time
  let D : Env (Steps n) :=
    ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1, fun i ↦ .pair (E.src i.1) (.idx i.2.val),
      fun i ↦ E.pre i.1, ((E.words.pull Sigma.fst).add (index_small hn)).add (.const 1),
      (E.width.pull Sigma.fst).max (.const 0)⟩
  have hi : SP D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Run.arg D
  have hl : Lift D E Sigma.fst := ⟨fun _ ↦ rfl, rfl, fun _ _ t ↦ t, hi.fst⟩
  obtain ⟨p, a, he, ha, _⟩ := count
  obtain ⟨q, b, hf, hb, hq⟩ := body D hl hi.snd
  exact ⟨.tab p q, _, fun u ↦ .tab (he u) fun i ↦ hf ⟨u, i⟩,
    block hn ha hb rfl fun _ _ t _ ↦ t.1, fun u B t i ↦
      hq ⟨u, i⟩ B ⟨t.1, seen_each t i⟩⟩

theorem Run.vec (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) → SP D (fun i ↦ x i.1 i.2)) :
    SP E (fun u ↦ .vec (n u) (x u)) :=
  (count.tab (post := fun _ _ _ ↦ True) body).forget

variable {s : Ω → ℕ → Value} {I : Ω → ℕ → ℕ → Prop}

/-- Storage obligations for the *input* state of each iteration. The final output bounds
are furnished by the execution of the last iteration or by initialization. -/
structure Storage (E : Env Ω) (n : Ω → ℕ) (s : Ω → ℕ → Value) (I : Ω → ℕ → ℕ → Prop) : Prop where
  words : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (s i.1 i.2.val).words)
  width : Small (fun i : Steps n ↦ E.N i.1) (fun i B ↦ E.pre i.1 B ∧ I i.1 i.2.val B)
    (fun i ↦ (s i.1 i.2.val).width)

/-- A counted loop. I(u,i,B) is the invariant after i iterations, valid for every B at
least as large as the largest oracle reply read so far. -/
theorem Run.loop (count : Run E (fun u ↦ .idx (n u)) P)
    (init : Run E (fun u ↦ s u 0) (fun u ↦ I u 0)) (store : Storage E n s I)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) → SP D (fun i ↦ s i.1 i.2.val) →
      (∀ i B, D.pre i B → I i.1 i.2.val B) →
      Run D (fun i ↦ s i.1 (i.2.val + 1)) (fun i ↦ I i.1 (i.2.val + 1))) :
    Run E (fun u ↦ s u (n u)) (fun u ↦ I u (n u)) := by
  have hn := count.idx_time
  let D : Env (Steps n) :=
    ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1,
      fun i ↦ .pair (E.src i.1) (.pair (.idx i.2.val) (s i.1 i.2.val)),
      fun i B ↦ E.pre i.1 B ∧ I i.1 i.2.val B,
      ((E.words.pull Sigma.fst).add (((index_small hn).add store.words).add (.const 1))).add
        (.const 1),
      ((E.width.pull Sigma.fst).restrict (fun _ _ h ↦ h.1)).max
        ((Small.const 0).max store.width)⟩
  have hi : SP D (fun i ↦ .pair (E.src i.1) (.pair (.idx i.2.val) (s i.1 i.2.val))) :=
    Run.arg D
  have hl : Lift D E Sigma.fst := ⟨fun _ ↦ rfl, rfl, fun _ _ t ↦ t.1, hi.fst⟩
  obtain ⟨p, a, he, ha, _⟩ := count
  obtain ⟨q, b, hf, hb, hq⟩ := init
  obtain ⟨r, c, hg, hc, hr⟩ := body D hl hi.snd.fst hi.snd.snd fun _ _ t ↦ t.2
  let t := fun u ↦ (b u).join (.many fun i ↦ c ⟨u, i⟩)
  have inv : ∀ u B, E.after t u B → ∀ j ≤ n u, I u j B := by
    intro u B ht j hj
    induction j with
    | zero => exact hq u B ⟨ht.1, (le_max_left _ _).trans ht.2⟩
    | succ j ih =>
      exact hr ⟨u, j, hj⟩ B ⟨⟨ht.1, ih (by omega)⟩, seen_each (a := b) (b := c) ht ⟨j, hj⟩⟩
  have fit : Fit E t :=
    block hn hb hc rfl fun u B h i ↦ ⟨h.1, inv u B h i i.isLt.le⟩
  exact ⟨.loop p q r, _, fun u ↦ .loop (y := s u) (he u) (hf u) fun i ↦ hg ⟨u, i⟩,
    ha.join fit, fun u B h ↦ inv u B ⟨h.1, (le_max_right _ _).trans h.2⟩ _ le_rfl⟩

/-- Common special case with no use of query history in the invariant. -/
theorem Run.fold (count : Run E (fun u ↦ .idx (n u)) P)
    (init : SP E (fun u ↦ s u 0)) (store : Storage E n s (fun _ _ _ ↦ True))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) → SP D (fun i ↦ s i.1 i.2.val) →
      SP D (fun i ↦ s i.1 (i.2.val + 1))) :
    SP E (fun u ↦ s u (n u)) :=
  count.loop init store fun D hl hi hs _ ↦ body D hl hi hs

end GroupOptimization.GroupSFM.Machine
