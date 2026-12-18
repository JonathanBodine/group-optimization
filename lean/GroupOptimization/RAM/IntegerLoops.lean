import GroupOptimization.RAM.IntegerProgram
import GroupOptimization.Minimization.Loops

/-!
# Integer tabulation and counted loops

A single fixed body implements every iteration. In addition to a
polynomial count, a loop needs simultaneous bounds for its stored
registers over the full range.
-/

namespace GroupOptimization.GroupSFM.Machine.ISP

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {x : ∀ u, Fin (n u) → Value}

theorem idx_time (h : ISP E (fun u ↦ .idx (n u))) : Time E.N n :=
  h.words.mono fun _ ↦ Nat.le_succ _

private theorem indexWords (h : Time E.N n) :
    Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (Value.idx i.2.val).words) :=
  (h.pull Sigma.fst).mono fun i ↦ i.2.isLt

private theorem iterations {a : Steps n → Cost} (hn : Time E.N n)
    (ht : Time (fun i : Steps n ↦ E.N i.1) (fun i ↦ (a i).time))
    (hw : Small (fun i : Steps n ↦ E.N i.1) (fun i ↦ E.pre i.1) (fun i ↦ (a i).bits)) :
    Time E.N (fun u ↦ (Cost.many fun i ↦ a ⟨u,i⟩).time) ∧
    Small E.N E.pre (fun u ↦ (Cost.many fun i ↦ a ⟨u,i⟩).bits) := by
  have hs := Small.sum (f := fun u i ↦ (a ⟨u,i⟩).time) ht hn
  exact ⟨hs.add ((hn.add (.const 1)).pow 2), Small.sup (f := fun u i ↦ (a ⟨u,i⟩).bits) hw⟩

theorem vec (count : ISP E (fun u ↦ .idx (n u)))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      ISP D (fun i ↦ x i.1 i.2)) :
    ISP E (fun u ↦ .vec (n u) (x u)) := by
  have hn := count.idx_time
  let D : Env (Steps n) :=
    ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1, fun i ↦ .pair (E.src i.1) (.idx i.2.val),
      fun i ↦ E.pre i.1, ((E.words.pull Sigma.fst).add (indexWords hn)).add (.const 1),
      (E.width.pull Sigma.fst).max (.const 0)⟩
  have hi : SP D (fun i ↦ .pair (E.src i.1) (.idx i.2.val)) := Run.arg D
  have hl : Lift D E Sigma.fst := ⟨fun _ ↦ rfl, rfl, fun _ _ t ↦ t, hi.fst⟩
  obtain ⟨p, a, he, ht, hw⟩ := count
  obtain ⟨q, b, hf, ht', hw'⟩ := body D hl hi.snd
  obtain ⟨t, w⟩ := iterations (E := E) (a := b) hn ht' hw'
  exact ⟨.tab p q, fun u ↦ (a u).join (.many fun i ↦ b ⟨u,i⟩),
    fun u ↦ .tab (he u) (fun i ↦ hf ⟨u,i⟩), (ht.add t).add (.const 1), hw.max w⟩

theorem fold {s : Ω → ℕ → Value}
    (count : ISP E (fun u ↦ .idx (n u))) (init : ISP E (fun u ↦ s u 0))
    (store : Storage E n s (fun _ _ _ ↦ True))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ s i.1 i.2.val) → ISP D (fun i ↦ s i.1 (i.2.val+1))) :
    ISP E (fun u ↦ s u (n u)) := by
  have hn := count.idx_time
  let D : Env (Steps n) :=
    ⟨fun i ↦ E.oracle i.1, fun i ↦ E.N i.1,
      fun i ↦ .pair (E.src i.1) (.pair (.idx i.2.val) (s i.1 i.2.val)),
      fun i ↦ E.pre i.1,
      ((E.words.pull Sigma.fst).add (((indexWords hn).add store.words).add (.const 1))).add
        (.const 1),
      (E.width.pull Sigma.fst).max ((Small.const 0).max
        (store.width.restrict fun _ _ ht ↦ ⟨ht, trivial⟩))⟩
  have hi : SP D (fun i ↦ .pair (E.src i.1) (.pair (.idx i.2.val) (s i.1 i.2.val))) := Run.arg D
  have hl : Lift D E Sigma.fst := ⟨fun _ ↦ rfl, rfl, fun _ _ t ↦ t, hi.fst⟩
  obtain ⟨p, a, hp, ht, hw⟩ := count
  obtain ⟨q, b, hq, t₀, w₀⟩ := init
  obtain ⟨r, c, hr, ht', hw'⟩ := body D hl hi.snd.fst hi.snd.snd
  obtain ⟨t, w⟩ := iterations (E := E) (a := c) hn ht' hw'
  exact ⟨.loop p q r, fun u ↦ (a u).join ((b u).join (.many fun i ↦ c ⟨u,i⟩)),
    fun u ↦ .loop (y := s u) (hp u) (hq u) fun i ↦ hr ⟨u,i⟩,
    (ht.add ((t₀.add t).add (.const 1))).add (.const 1), hw.max (w₀.max w)⟩

end GroupOptimization.GroupSFM.Machine.ISP
