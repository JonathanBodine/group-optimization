import GeneralDeltaIP.MarkArms.Barrier

/-! # Reading an arm from a directed path

Stop at the last real vertex, recording a visit to the artificial sink
when the arm ends in H. Prepending a vertex preserves connectivity even
after removing the terminal, with a singleton left at the last step.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Routing

open DirectedPaths

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {B T H A : Set V} {x y z : V}

theorem reverse (h : Near G E x y) : Near G E y x := by
  obtain ⟨i,hi,xy|yx⟩ := h
  · exact ⟨i,hi,.inr xy⟩
  exact ⟨i,hi,.inl yx⟩

theorem prepend (old : Joined G E A) (hy : y ∈ A) (edge : Near G E x y) :
    Joined G E (insert x A) := by
  intro P step u hu pu v hv
  have spread := old P (fun a ha b hb ↦ step a (.inr ha) b (.inr hb))
  have py : P y := by
    rcases hu with rfl | hu
    · exact step _ (.inl rfl) _ (.inr hy) edge pu
    exact spread _ hu pu _ hy
  rcases hv with rfl | hv
  · exact step _ (.inr hy) _ (.inl rfl) (reverse edge) py
  exact spread _ hy py _ hv

theorem single (single : A.Subsingleton) : Joined G E A :=
  fun _ _ _ hu pu _ hv ↦ single hu hv ▸ pu

theorem extend (old : Arm G E y z A) (stop : y = z → A = {z})
    (ne : x ≠ z) (edge : Near G E x y) : Arm G E x z (insert x A) := by
  refine ⟨.inl rfl,.inr old.finish,prepend old.full old.start edge,?_,?_⟩
  · have eq : insert x A \ {z} = insert x (A \ {z}) := by
      ext i
      by_cases h : i = x <;> simp [h,ne]
    rw [eq]
    by_cases h : y = z
    · rw [stop h,Set.sdiff_self,show insert x (∅ : Set V) = {x} by ext; simp]
      exact single Set.subsingleton_singleton
    exact prepend old.short ⟨old.start,h⟩ edge
  intro _
  by_cases h : y = z
  · exact ⟨x,⟨.inl rfl,ne⟩,h ▸ edge⟩
  obtain ⟨v,hv,last⟩ := old.last h
  exact ⟨v,⟨.inr hv.1,hv.2⟩,last⟩

structure Realized (G : Ends ι V) (E : Set ι) (B T H : Set V)
    (l : List (Option V)) (x y : V) (A : Set V) : Prop where
  arm : Arm G E x y A
  safe : Disjoint A B
  end_mem : y ∈ T ∪ H
  only : ∀ v ∈ A, v ∈ T ∪ H → v = y
  stop : x = y → A = {y}
  used : ∀ v ∈ A, some v ∈ l
  hub : y ∈ H → none ∈ l

theorem immediate {l : List (Option V)} (safe : x ∉ B) (dest : x ∈ T ∪ H)
    (hub : x ∈ H → none ∈ l) :
    Realized G E B T H (some x :: l) x x {x} := by
  refine ⟨⟨rfl,rfl,single Set.subsingleton_singleton,
    single (fun _ hu _ hv ↦ Set.subsingleton_singleton hu.1 hv.1),fun h ↦ (h rfl).elim⟩,
    Set.disjoint_left.mpr ?_,dest,fun _ h _ ↦ h,fun _ ↦ rfl,?_,?_⟩
  · rintro _ rfl
    exact safe
  · rintro _ rfl
    exact List.mem_cons_self
  exact fun h ↦ List.mem_cons_of_mem _ (hub h)

theorem realize (dis : Disjoint T H) (l : List (Option V)) (safe : x ∉ B)
    (chain : (some x :: l).IsChain (graph G E B T H).Adj)
    (dest : sink T ((some x :: l).getLast (by simp))) :
    ∃ y A, Realized G E B T H (some x :: l) x y A := by
  induction l generalizing x with
  | nil =>
    exact ⟨_,_,immediate safe (.inl dest) fun h ↦ (Set.disjoint_left.mp dis dest h).elim⟩
  | cons u l ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp chain
    cases u with
    | none => exact ⟨_,_,immediate safe (.inr step) (fun _ ↦ List.mem_cons_self)⟩
    | some u =>
      change x ∉ T ∪ H ∧ Near G E x u ∧ u ∉ B at step
      obtain ⟨y,A,old⟩ := ih step.2.2 tail dest
      have ne : x ≠ y := fun eq ↦ step.1 (eq.symm ▸ old.end_mem)
      refine ⟨y,insert x A,extend old.arm old.stop ne step.2.1,?_,old.end_mem,?_,
        fun eq ↦ (ne eq).elim,?_,fun h ↦ List.mem_cons_of_mem _ (old.hub h)⟩
      · apply Set.disjoint_left.mpr
        rintro v (rfl|hv)
        · exact safe
        exact Set.disjoint_left.mp old.safe hv
      · rintro v (rfl|hv) h
        · exact (step.1 h).elim
        exact old.only v hv h
      rintro v (rfl|hv)
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (old.used _ hv)

theorem path (dis : Disjoint T H) (P : DirPath (graph G E B T H)) (safe : x ∉ B)
    (start : P.start = some x) (dest : sink T P.finish) :
    ∃ y A, Realized G E B T H P.verts x y A := by
  rcases P with ⟨⟨_|⟨u,l⟩,ne,chain⟩,_⟩
  · exact (ne rfl).elim
  change u = some x at start
  subst u
  exact realize dis l safe chain dest

end GroupOptimization.GeneralDeltaIP.Mark.Routing
