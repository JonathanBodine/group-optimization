import GroupOptimization.Balls.Piece

/-!
# Alternate stops consume disjoint members of the forbidden family

After two stops, restrict the forbidden family to members disjoint from the
first stopping set. Every pair used in the suffix has this disjointness,
because otherwise we could return across the second stopping interval.
-/

namespace GroupOptimization.Balls

open GainGraphs WallAccess
open scoped Classical

variable {V E A G U : Type*} {m b : ℕ} {B : Set (Finset V)}

theorem PackingBound.pos (h : PackingBound B m) : 0 < m :=
  h 0 Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0)

theorem PackingBound.shrink (h : PackingBound B (m+1)) {S : Finset V}
    (hn : S.Nonempty) (hs : S ∈ B) :
    PackingBound {T | T ∈ B ∧ Disjoint S T} m := by
  intro t f hf hp
  let a : Fin (t+1) → Finset V := Fin.cons S f
  have mem : ∀ i, (a i).Nonempty ∧ a i ∈ B := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨hn,hs⟩
    | succ j => simpa [a] using And.intro (hf j).1 (hf j).2.1
  have dis : Pairwise (fun i j ↦ Disjoint (a i) (a j)) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      simpa [a] using (hf j).2.2
    · rename_i i
      simpa [a] using (hf i).2.2.symm
    · rename_i i j
      simpa [a] using hp (show i ≠ j from fun he ↦ hij (congrArg _ he))
  exact Nat.lt_of_succ_lt_succ (h _ a mem dis)

variable [Fintype V] [AddCommGroup G] {D : GainMultidigraph V E G} {d : E → ℚ}
    {W : GainMultidigraph V A U} {w : A → ℚ} {L : AddSubgroup G}
    {u v : V} {xs ys : List A} {ps : List (V × V)}

def Lost (D : GainMultidigraph V E G) (d : E → ℚ) (W : GainMultidigraph V A U)
    (w : A → ℚ) (ps : List (V × V)) (a : A) :=
  ¬ (w a ≤ δ ∧ ∃ p ∈ ps, Inside D d p (W.tail a) ∧ Inside D d p (W.head a))

omit [Fintype V] in
theorem Lost.sub {qs : List (V × V)} (hp : ps ⊆ qs) {a : A} (h : Lost D d W w qs a) :
    Lost D d W w ps a := by
  rintro ⟨ha,p,hp',i,j⟩
  exact h ⟨ha,p,hp hp',i,j⟩

omit [Fintype V] in
theorem Piece.found (h : Piece D d W w u xs v) (hp : (u,v) ∈ ps) :
    num xs (Lost D d W w ps) = 0 := by
  refine num_zero fun a ha miss ↦ ?_
  obtain ⟨hw,i,j⟩ := h.inside a ha
  exact miss ⟨hw,_,hp,i,j⟩

/-- The geometric test at a pair only asks for a short return. -/
def Returns (D : GainMultidigraph V E G) (d : E → ℚ) (u v : V) :=
  Reach D d v u (5*δ)

/-- Any acceptance rule containing the geometric test suffices. -/
def AcceptsReturns (D : GainMultidigraph V E G) (d : E → ℚ) (R : V → V → Prop) :=
  ∀ u v, Returns D d u v → R u v

variable {R : V → V → Prop}

omit [Fintype V] in
theorem AcceptsReturns.refl (good : AcceptsReturns D d R) (u : V) : R u u :=
  good u u ((Reach.nil _).mono (by norm_num [δ]))

theorem AcceptsReturns.apart {i j x : V} (good : AcceptsReturns D d R) (h : ¬ R v x)
    (p : Reach D d x i δ) : Disjoint (area D d u v) (area D d i j) := by
  refine Finset.disjoint_left.mpr fun _ hx hy ↦ h (good _ _ ?_)
  exact (((p.add (mem_area.mp hy).1).add (mem_area.mp hx).2)).mono (by linarith)

def Usable (D : GainMultidigraph V E G) (d : E → ℚ)
    (R : V → V → Prop) (B : Set (Finset V)) (u v : V) :=
  R u v ∨ area D d u v ∉ B

structure PlanFor (D : GainMultidigraph V E G) (d : E → ℚ) (W : GainMultidigraph V A U)
    (w : A → ℚ) (R : V → V → Prop) (B : Set (Finset V)) (u : V) (xs : List A)
    (b : ℕ) (ps : List (V × V)) : Prop where
  size : ps.length ≤ b
  loss : num xs (Lost D d W w ps) ≤ b
  starts : ∀ p ∈ ps, Reach D d u p.1 (xs.map w).sum
  good : ∀ p ∈ ps, Reach D d p.1 p.2 δ ∧ Usable D d R B p.1 p.2

theorem Piece.wholeFor (h : Piece D d W w u xs v) (ok : Usable D d R B u v)
    (hb : 0 < b) : PlanFor D d W w R B u xs b [(u,v)] := by
  refine ⟨hb, (h.found List.mem_cons_self).le.trans b.zero_le, ?_, ?_⟩
  · simp only [List.mem_singleton,forall_eq]
    exact (Reach.nil u).mono h.fit.nonneg
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨h.near,ok⟩

theorem PlanFor.prepend {a : A} (h : PlanFor D d W w R B (W.head a) ys b ps)
    (pre : Piece D d W w u xs (W.tail a)) (through : Piece D d W w u (xs ++ [a]) (W.head a))
    (suffix : Fitted D d W w ys) (ok : Usable D d R B u (W.tail a)) :
    PlanFor D d W w R B u (xs ++ a :: ys) (b+1) ((u,W.tail a) :: ps) := by
  have val : ((xs ++ a :: ys).map w).sum = ((xs ++ [a]).map w).sum + (ys.map w).sum := by
    simp [add_assoc]
  refine ⟨Nat.succ_le_succ h.size,?_,?_,?_⟩
  · rw [num_append,pre.found List.mem_cons_self,num_cons]
    have le : num ys (Lost D d W w ((u,W.tail a) :: ps)) ≤ b :=
      (num_mono fun _ _ h ↦ h.sub (List.subset_cons_of_subset _ (List.Subset.refl _))).trans h.loss
    split <;> omega
  · intro p hp
    rw [val]
    rcases List.mem_cons.mp hp with rfl | hm
    · exact (Reach.nil _).mono (add_nonneg through.fit.nonneg suffix.nonneg)
    · exact through.route.add (h.starts _ hm)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨pre.near,ok⟩
    · exact h.good _ hm

theorem Piece.firstFor (h : Piece D d W w u xs v) (test : AcceptsReturns D d R)
    (bad : ¬ Usable D d R B u v) :
    ∃ l a r, xs = l ++ a :: r ∧ Piece D d W w u l (W.tail a) ∧
      Piece D d W w u (l ++ [a]) (W.head a) ∧ Piece D d W w (W.head a) r v ∧
      Usable D d R B u (W.tail a) ∧ ¬ R u (W.head a) ∧ area D d u (W.head a) ∈ B := by
  obtain ⟨l,a,r,rfl,hl,hr,ok,no⟩ :=
    stop (ok := Usable D d R B u) h.follows (Or.inl (test.refl u)) bad
  have hall : Piece D d W w u ((l ++ [a]) ++ r) v := by simpa using h
  exact ⟨l,a,r,rfl,⟨h.fit.left,hl,h.fit.mono.1.trans h.cheap⟩,
    ⟨hall.fit.left,(follows_append ..).mpr ⟨_,hl,rfl,rfl⟩,hall.fit.mono.1.trans hall.cheap⟩,
    ⟨hall.fit.right,hr,hall.fit.mono.2.trans hall.cheap⟩,ok,
    fun hc ↦ no (Or.inl hc), by_contra fun hn ↦ no (Or.inr hn)⟩

/-- Paper II, Appendix F.2, covering one short piece. This induction
removes two stops at a time. Only a bound on packing in B is needed,
not any monotonicity assumption on that family. -/
theorem Piece.planFor (test : AcceptsReturns D d R) (bound : PackingBound B m) (h : Piece D d W w u xs v) :
    ∃ ps, PlanFor D d W w R B u xs (2*m) ps := by
  induction m generalizing B u xs with
  | zero => exact (Nat.lt_irrefl 0 bound.pos).elim
  | succ m ih =>
    by_cases ok : Usable D d R B u v
    · exact ⟨_, h.wholeFor ok (by omega)⟩
    obtain ⟨l,a,r,rfl,hl,hla,hr,ol,_,first⟩ := h.firstFor test ok
    rw [Nat.mul_succ, ← Nat.add_assoc _ 1 1]
    by_cases next : Usable D d R B (W.head a) v
    · exact ⟨_, (hr.wholeFor next (by omega)).prepend hl hla hr.fit ol⟩
    obtain ⟨s,b,t,rfl,hs,hsb,ht,os,second,_⟩ := hr.firstFor test next
    obtain ⟨ps,tail⟩ := ih (bound.shrink hla.near.nonempty first) ht
    have rest : PlanFor D d W w R B (W.head b) t (2*m) ps := by
      refine ⟨tail.size,tail.loss,tail.starts,fun p hp ↦ ?_⟩
      obtain ⟨near,ok⟩ := tail.good p hp
      refine ⟨near,ok.imp_right fun fail hmem ↦ fail ⟨hmem,?_⟩⟩
      exact test.apart second ((tail.starts p hp).mono ht.cheap)
    exact ⟨_, (rest.prepend hs hsb ht.fit os).prepend hl hla hr.fit ol⟩

/-- Short returns alone suffice, without a gain promise. -/
theorem Piece.byReturns (bound : PackingBound B m) (h : Piece D d W w u xs v) :
    ∃ ps, PlanFor D d W w (Returns D d) B u xs (2*m) ps :=
  h.planFor (fun _ _ r ↦ r) bound

end GroupOptimization.Balls
