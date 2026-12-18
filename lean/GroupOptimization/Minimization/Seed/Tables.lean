import GroupOptimization.Minimization.Seed.Programs

namespace GroupOptimization.GroupSFM.Machine.Seed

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
  exact ⟨.tab p (.comp move q), _, fun u ↦ .tab (he u) fun i ↦ hf ⟨u, i⟩,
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
  exact ⟨.loop p q (.comp move r), _, fun u ↦ .loop (y := s u) (he u) (hf u) fun i ↦ hg ⟨u, i⟩,
    ha.join fit, fun u B h ↦ inv u B ⟨h.1, (le_max_right _ _).trans h.2⟩ _ le_rfl⟩

/-- Common special case with no use of query history in the invariant. -/
theorem Run.fold (count : Run E (fun u ↦ .idx (n u)) P)
    (init : SP E (fun u ↦ s u 0)) (store : Storage E n s (fun _ _ _ ↦ True))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ .idx i.2.val) → SP D (fun i ↦ s i.1 i.2.val) →
      SP D (fun i ↦ s i.1 (i.2.val + 1))) :
    SP E (fun u ↦ s u (n u)) :=
  count.loop init store fun D hl hi hs _ ↦ body D hl hi hs

namespace Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {P Q : Ω → ℕ → Prop}

variable {A B : Ω → Prop} [DecidablePred A] [DecidablePred B]

theorem iff (h : Run E (fun u ↦ Value.bit (decide (A u))) P)
    (he : ∀ u, A u ↔ B u) : Run E (fun u ↦ .bit (decide (B u))) P :=
  h.congr fun u ↦ by simp [he u]

theorem neg (h : Run E (fun u ↦ .bit (decide (A u))) P) :
    Run E (fun u ↦ .bit (decide (¬ A u))) P :=
  h.not.congr fun _ ↦ by simp

theorem conj (h : Run E (fun u ↦ .bit (decide (A u))) P)
    (k : Run E (fun u ↦ .bit (decide (B u))) Q) :
    SP E (fun u ↦ .bit (decide (A u ∧ B u))) :=
  (h.and k).congr fun _ ↦ by simp

theorem disj (h : Run E (fun u ↦ .bit (decide (A u))) P)
    (k : Run E (fun u ↦ .bit (decide (B u))) Q) :
    SP E (fun u ↦ .bit (decide (A u ∨ B u))) :=
  (h.or k).congr fun _ ↦ by simp

theorem imp (h : Run E (fun u ↦ .bit (decide (A u))) P)
    (k : Run E (fun u ↦ .bit (decide (B u))) Q) :
    SP E (fun u ↦ .bit (decide (A u → B u))) :=
  (h.neg.disj k).iff fun _ ↦ (imp_iff_not_or).symm

theorem holds {v : Ω → Bool} (h : Run E (fun u ↦ .bit (v u)) P) :
    Run E (fun u ↦ .bit (decide (v u = true))) P :=
  h.congr fun _ ↦ by simp

theorem falsity {v : Ω → Bool} (h : Run E (fun u ↦ .bit (v u)) P) :
    Run E (fun u ↦ .bit (decide (v u = false))) P :=
  h.not.congr fun _ ↦ by simp

theorem eqQ {a b : Ω → ℚ} (h : Run E (fun u ↦ .rat (a u)) P)
    (k : Run E (fun u ↦ .rat (b u)) Q) :
    SP E (fun u ↦ .bit (decide (a u = b u))) :=
  ((h.leQ k).conj (k.leQ h)).iff fun _ ↦ le_antisymm_iff.symm

theorem ltQ {a b : Ω → ℚ} (h : Run E (fun u ↦ .rat (a u)) P)
    (k : Run E (fun u ↦ .rat (b u)) Q) :
    SP E (fun u ↦ .bit (decide (a u < b u))) :=
  (k.leQ h).neg.iff fun _ ↦ not_le

theorem le {m : Ω → ℕ} (h : Run E (fun u ↦ .idx (n u)) P)
    (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .bit (decide (n u ≤ m u))) :=
  (k.lt h).neg.iff fun _ ↦ not_lt

theorem eqFin {i j : ∀ u, Fin (n u)} (h : Run E (fun u ↦ .idx (i u).val) P)
    (k : Run E (fun u ↦ .idx (j u).val) Q) :
    SP E (fun u ↦ .bit (decide (i u = j u))) :=
  (h.eq k).iff fun _ ↦ Fin.ext_iff.symm

variable {R : ∀ u, Fin (n u) → Prop} [∀ u, DecidablePred (R u)]

omit [∀ u, DecidablePred (R u)] in
private theorem exists_step (u : Ω) (i : Fin (n u)) :
    (∃ j, j.val < i.val + 1 ∧ R u j) ↔ (∃ j, j.val < i.val ∧ R u j) ∨ R u i := by
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hji : j = i
    · exact .inr (hji ▸ h)
    · have := mt Fin.ext hji
      exact .inl ⟨j, by omega, h⟩
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

theorem any (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .bit (decide (R i.1 i.2)))) :
    SP E (fun u ↦ .bit (decide (∃ i, R u i))) := by
  let s := fun (u : Ω) (k : ℕ) ↦ Value.bit (decide (∃ i : Fin (n u), i.val < k ∧ R u i))
  have init : SP E (fun u ↦ s u 0) := (no E).congr fun _ ↦ by simp [s]
  have store : Storage E n s (fun _ _ _ ↦ True) := ⟨.const 1, .const 0⟩
  refine (count.fold init store ?_).congr fun u ↦ ?_
  · intro D l hi hs
    unfold s at hs ⊢
    exact (hs.disj (body D l hi)).iff fun i ↦ (exists_step i.1 i.2).symm
  · simp [s]

theorem all (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .bit (decide (R i.1 i.2)))) :
    SP E (fun u ↦ .bit (decide (∀ i, R u i))) := by
  have h := count.any (R := fun u i ↦ ¬ R u i) fun D l hi ↦ (body D l hi).neg
  exact h.neg.iff fun _ ↦ by simp

end Run

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ} {P Q : Ω → ℕ → Prop}
variable {X Y : ∀ u, Finset (Fin (n u))} {i : ∀ u, Fin (n u)}

theorem Storage.masks {s : ∀ u, ℕ → Finset (Fin (n u))} (hn : Time E.N n)
    {I : Ω → ℕ → ℕ → Prop} :
    Storage E k (fun u j ↦ .mask (s u j)) I := by
  constructor <;> simp only [Value.mask_words, Value.mask_width]
  · exact (((hn.add hn).add (.const 1)).pull Sigma.fst)
  · exact .const 0

namespace Run

theorem mask (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun j ↦ .idx j.2.val) →
      SP D (fun j ↦ .bit (decide (j.2 ∈ X j.1)))) :
    SP E (fun u ↦ .mask (X u)) :=
  count.vec body

theorem mem (hx : Run E (fun u ↦ .mask (X u)) P)
    (hi : Run E (fun u ↦ .idx (i u).val) Q) :
    SP E (fun u ↦ .bit (decide (i u ∈ X u))) :=
  hx.get (i := i) hi

theorem empty (count : Run E (fun u ↦ .idx (n u)) P) :
    SP E (fun u ↦ .mask (∅ : Finset (Fin (n u)))) := by
  refine count.mask fun D _ _ ↦ (no D).congr ?_
  intro j; simp

theorem univ (count : Run E (fun u ↦ .idx (n u)) P) :
    SP E (fun u ↦ .mask (Finset.univ : Finset (Fin (n u)))) := by
  refine count.mask fun D _ _ ↦ (yes D).congr ?_
  intro j; simp

theorem union (hx : Run E (fun u ↦ .mask (X u)) P)
    (hy : Run E (fun u ↦ .mask (Y u)) Q) :
    SP E (fun u ↦ .mask (X u ∪ Y u)) := by
  refine hx.len.mask fun D l hj ↦ ?_
  exact (((hx.pull l).mem hj).disj ((hy.pull l).mem hj)).iff fun _ ↦ Finset.mem_union.symm

theorem insert (hx : Run E (fun u ↦ .mask (X u)) P)
    (hi : Run E (fun u ↦ .idx (i u).val) Q) :
    SP E (fun u ↦ .mask (insert (i u) (X u))) := by
  refine hx.len.mask fun D l hj ↦ ?_
  exact ((hj.eqFin (hi.pull l)).disj ((hx.pull l).mem hj)).iff fun _ ↦ Finset.mem_insert.symm

theorem erase (hx : Run E (fun u ↦ .mask (X u)) P)
    (hi : Run E (fun u ↦ .idx (i u).val) Q) :
    SP E (fun u ↦ .mask ((X u).erase (i u))) := by
  refine hx.len.mask fun D l hj ↦ ?_
  exact ((hj.eqFin (hi.pull l)).neg.conj ((hx.pull l).mem hj)).iff fun _ ↦
    Finset.mem_erase.symm

theorem subset (hx : Run E (fun u ↦ .mask (X u)) P)
    (hy : Run E (fun u ↦ .mask (Y u)) Q) :
    SP E (fun u ↦ .bit (decide (X u ⊆ Y u))) := by
  have h := hx.len.all (R := fun u i ↦ i ∈ X u → i ∈ Y u)
    fun D l hj ↦ ((hx.pull l).mem hj).imp ((hy.pull l).mem hj)
  exact h.iff fun _ ↦ ⟨fun f _ ↦ f _, fun f _ h ↦ f h⟩

theorem disjoint (hx : Run E (fun u ↦ .mask (X u)) P)
    (hy : Run E (fun u ↦ .mask (Y u)) Q) :
    SP E (fun u ↦ .bit (decide (Disjoint (X u) (Y u)))) := by
  have h := hx.len.all (R := fun u i ↦ i ∈ X u → i ∉ Y u)
    fun D l hj ↦ ((hx.pull l).mem hj).imp ((hy.pull l).mem hj).neg
  exact h.iff fun _ ↦ Finset.disjoint_left.symm

end Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
variable {d : ∀ u, Presentation (Fin (n u))} {X P Q : ∀ u, Finset (Fin (n u))}
variable {T : ∀ u, Table (Fin (n u))}

namespace Run

theorem expand (hd : SP E (fun u ↦ .presentation (d u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask ((d u).expand (X u))) := by
  have ha : SP E (fun u ↦ .list Value.arc (d u).arcs) := hd.snd.snd
  refine hx.len.mask fun D l hi ↦ ?_
  have h := (ha.len.pull l).any
    (R := fun i j ↦ ((d i.1).arcs.get j).1 ∈ X i.1 ∧ ((d i.1).arcs.get j).2 = i.2) ?_
  · refine (((hx.pull l).mem hi).disj h).iff fun i ↦ ?_
    rw [Presentation.mem_expand]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, h1, h2⟩
      exact ⟨_, List.get_mem _ j, h1, h2⟩
    · rintro ⟨a, hm, h1, h2⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
      exact ⟨j, h1, h2⟩
  · intro F r hj
    have hg := (ha.pull (r.trans l)).get (i := fun j ↦ j.2) hj
    exact ((hx.pull (r.trans l)).mem hg.fst).conj (hg.snd.eqFin (hi.pull r))

theorem closure (hd : SP E (fun u ↦ .presentation (d u)))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask ((d u).closure (X u))) := by
  have store : Storage E n (fun u k ↦ .mask ((d u).grow (X u) k)) (fun _ _ _ ↦ True) :=
    .masks hx.len.idx_time
  refine (hx.len.fold hx store ?_).congr fun u ↦ by simp [Presentation.closure]
  intro D l _ hs
  exact (hd.pull l).expand hs

theorem rowTable (hd : SP E (fun u ↦ .presentation (d u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .table ((d u).rows (P u) (Q u))) := by
  have hr := hd.snd.fst.fst.union hp
  have he := hd.snd.fst.snd.union hq
  have hb := hd.closure hr
  refine hb.both (hp.len.vec ?_)
  intro D l hi
  have hv := (hd.pull l).closure ((hr.pull l).insert hi)
  refine ((hv.disjoint (he.pull l)).ite hv (hb.pull l)).congr fun i ↦ ?_
  simp only [Presentation.rows]
  split <;> rfl

/-- Emptiness is decided before any value query is issued. -/
theorem inhabited (hd : SP E (fun u ↦ .presentation (d u)))
    (hp : SP E (fun u ↦ .mask (P u))) (hq : SP E (fun u ↦ .mask (Q u))) :
    SP E (fun u ↦ .bit (decide ((d u).empty = false ∧
      Disjoint ((d u).closure ((d u).required ∪ P u)) ((d u).excluded ∪ Q u)))) :=
  hd.fst.falsity.conj ((hd.closure (hd.snd.fst.fst.union hp)).disjoint
    (hd.snd.fst.snd.union hq))

theorem row (ht : SP E (fun u ↦ .table (T u))) {i : ∀ u, Fin (n u)}
    (hi : SP E (fun u ↦ .idx (i u).val)) : SP E (fun u ↦ .mask ((T u).row (i u))) :=
  ht.snd.get (i := i) hi

theorem inside (ht : SP E (fun u ↦ .table (T u))) (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask ((T u).inside (X u))) := by
  refine ht.fst.len.mask fun D l hi ↦ ?_
  have h := (hx.len.pull l).any
    (R := fun i j ↦ (T i.1).row j ⊆ X i.1 ∪ (T i.1).base ∧ i.2 ∈ (T i.1).row j) ?_
  · exact (((ht.fst.pull l).mem hi).disj h).iff fun i ↦ by
      simp [Table.inside, Finset.mem_biUnion]
  · intro F r hj
    have hr := (ht.pull (r.trans l)).row hj
    exact (hr.subset ((hx.union ht.fst).pull (r.trans l))).conj (hr.mem (hi.pull r))

end Run

end GroupOptimization.GroupSFM.Machine.Seed
