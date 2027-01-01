import GeneralDeltaIP.Paper1.Storage

/-! # Persistence of all queries, bounds and answers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

variable {D g K R B d j : ℕ}

def History.next (h : I.History d j) (q : I.Query) : Value :=
  if q.bad then .pair (.bit true) (I.pending h.m (q.word :: h.xs) (q :: h.qs))
  else if I.endTest q.p then
    .pair (.bit false) (.pair (I.result q.m q.p (I.choice q.p)) (I.transcript (q :: h.qs)))
  else .pair (.bit true) (I.pending (h.m + 1) h.xs (q :: h.qs))

theorem update (a : I.Admissible D g K R B) (hB : 0 < B) (h : I.History d j)
    {q : I.Query} (ok : q.sound h.m h.xs) (le : size q.encode ≤ I.entry d) :
    I.Frame (ceiling R g B) d (j+1) (h.next q) := by
  have len : (q :: h.qs).length = j + 1 := by simp [h.len]
  have b : ∀ x ∈ q :: h.qs, size x.encode ≤ I.entry d :=
    List.forall_mem_cons.mpr ⟨le,h.bound⟩
  rw [History.next]
  split
  next bad =>
    obtain ⟨he,hv⟩ := Query.violates bad
    exact .inr ⟨⟨_,_,_,len,.add q q.word h.pre ok he hv,b⟩,rfl⟩
  next hn =>
    have hs := Query.clean ok hn
    split
    next ht =>
      have t := stop a.pos hs ht
      refine .inl ⟨⟨_,?_,len ▸ done_size a t b⟩,rfl⟩
      have e : (⟨h.m,q.p,q.y⟩ : I.Query) = q := by rw [← ok.1]
      refine ⟨h.m,q.p,I.choice q.p,h.xs,h.qs,q.y,?_⟩
      dsimp only
      rw [e,ok.1]
      exact ⟨rfl,h.pre,ok,hs,t,(good h.pre).pos,a.least hB h.pre,(good h.pre).least,
        queries_le h.pre⟩
    next fail =>
      exact .inr ⟨⟨_,_,_,len,.next q h.pre ok hs
        (advance a.pos a.decode h.pre ok.2.1 hs fail),b⟩,rfl⟩

theorem complete (a : I.Admissible D g K R B) {v : Value}
    (h : I.Frame M d (fuel K R I.J.n) v) :
    ∃ z : I.Done M d (fuel K R I.J.n), v = .pair (.bit false) z.val := by
  rcases h with h|⟨s,_⟩
  · exact h
  exact (s.len.not_lt (room a.range a.rank s.pre)).elim

def start (I : Slice) (d : ℕ) : I.History d 0 :=
  ⟨1,[],[],rfl,.start,by simp⟩

variable {src : Ω → Value} {v : ∀ i, (A i).History d (k i)}
    {Q : ∀ i, (A i).Query}

theorem next_code (a : Binary src fun i ↦ (A i).input)
    (h : Binary src fun i ↦ (v i).val)
    (r : Binary src fun i ↦ (Q i).encode) (pos : ∀ i, 0 < (A i).J.S) :
    Binary src fun i ↦ (v i).next (Q i) := by
  have seed := a.fst.fst
  obtain ⟨endBit,candidate⟩ := finish_act (A := A) (ps := fun i ↦ (Q i).p) a r.snd.fst pos
  refine Binary.map seed (a.pair (h.pair (r.pair (endBit.pair candidate)))) fun F u ↦ ?_
  have pre := u.snd.fst
  have q := u.snd.snd.fst
  have trace := Run.cons (e := fun _ ↦ Query.encode) (a := Q) (xs := fun i ↦ (v i).qs)
    pre.snd q
  have word := (Query.data_code (A := A) (Q := Q) u.fst q).2
  have push := Run.cons (e := fun _ ↦ Value.integerVector) (a := fun i ↦ (Q i).word)
    (xs := fun i ↦ (v i).xs) pre.fst.snd word
  have yes := Run.yes F
  have more := yes.both ((pre.fst.fst.both push).both trace)
  have retry := yes.both (((pre.fst.fst.add (.one F)).both pre.fst.snd).both trace)
  have answer := (Run.no F).both
    ((q.fst.both (q.snd.fst.both u.snd.snd.snd.snd)).both trace)
  exact (Query.bad_code (A := A) (Q := Q) u.fst q).ite more
    (u.snd.snd.snd.fst.ite answer retry)

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
