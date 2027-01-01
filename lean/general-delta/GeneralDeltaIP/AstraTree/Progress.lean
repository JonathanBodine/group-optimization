import GeneralDeltaIP.AstraTree.Partition

/-! # The minimum root witnesses progress, without being part of the input -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Finset

variable {n : ℕ} {A : Tree n} {v w o : A.Vertex} {i j : A.Edge}
  {p q r : Option A.Edge} {D g k W B c : ℕ} {L : Space n}


theorem tip (A : Tree n) (w : Option A.Vertex) : A.number (.inl w) ∈ A.tips := by
  simp [tips]

@[simp] theorem task_region (A : Tree n) (x : A.Task) :
    A.region (A.number x) = A.mask x := by simp [region]

@[simp] theorem task_dep (A : Tree n) (d : ℕ) (x : A.Task) :
    A.dep d (A.number x) = A.number (A.port d x) := by simp [dep]

theorem empty_leaf (J : Box) (pos : 1 ≤ D) : J.Leaf ∅ D k := by
  unfold Box.Leaf
  refine ⟨?_, (cutOrder_le_card _ _).trans (by simp)⟩
  let S := ((∅ : J.Side) : Set (Fin J.N))
  have : IsEmpty S := ⟨fun x ↦ notMem_empty _ x.2⟩
  rw [show sectionSpace J.I.space S = ⊥ from Subsingleton.elim _ _]
  exact Cap.atMost_bot_iff.mpr pos

section

variable {J : Box} {T : Tree J.N} (h : T.promise J.I.space D k)

theorem leaves_ok (pos : 1 ≤ D) : ∀ i ∈ (plan h).tip, J.Leaf ((plan h).set i) D k := by
  intro i hi
  change i ∈ T.tips at hi
  change J.Leaf (T.mask (T.number.symm i)) D k
  cases e : T.number.symm i with
  | inr _ => have z : (T.number.symm i).isLeft := (mem_filter.mp hi).2
             rw [e] at z; contradiction
  | inl q =>
    cases q with
    | none => exact empty_leaf J pos
    | some v =>
      by_cases g : T.leaf v
      · exact h.2.2 v g
      have z : T.part v = ∅ := eq_empty_of_forall_notMem fun a ha ↦
        g ((mem_filter.mp ha).2 ▸ h.2.1 a)
      change J.Leaf (T.part v) D k
      rw [z]
      exact empty_leaf J pos

theorem progress (W : ℕ) :
    (plan h).Progress (J := J) W (T.budget J.I.space J.I.a.val W) := by
  intro F all no
  let b := T.budget J.I.space J.I.a.val W
  obtain ⟨o,_,ho⟩ := exists_mem_eq_inf' (s := univ) ⟨T.T.root,mem_univ _⟩ (T.cost J.I.space J.I.a.val W)
  have bound (i) : Count J.I.space J.I.a.val (T.side o i) W b := by
    apply (count_omega _ _ _ _).mono
    change _ ≤ univ.inf' _ _
    rw [ho]
    exact (le_sup (f := fun e ↦ omega J.I.space J.I.a.val (T.side o e) W)
      (mem_univ i)).trans (le_max_right _ _)
  by_contra stop
  let cheap := (plan h).cheap (J := J) W b
  have base (x) : T.number (.inl x) ∈ F ∧ cheap (T.number (.inl x)) :=
    ⟨all (tip T x),Or.inl (tip T x)⟩
  have force (s : ℕ) (v : T.Vertex) (p : Option T.Edge)
      (hs : (T.nodes v p).card ≤ s) (atRoot : o = v ∨ o ∉ T.nodes v p) :
      T.number (.inr (v,p)) ∈ F := by
    induction s using Nat.strong_induction_on generalizing v p with
    | ind s ih =>
      have good (d) : T.dep d (T.number (.inr (v,p))) ∈ F ∧
          cheap (T.dep d (T.number (.inr (v,p)))) := by
        rw [task_dep]
        suffices ∀ q ∈ T.inputs v p, T.number (T.child v q) ∈ F ∧
            cheap (T.number (T.child v q)) by
          simp only [port]
          split
          · rename_i hd
            exact this _ ((T.inputs v p).equivFin.symm ⟨d,hd⟩).property
          exact base _
        rintro (_|i) hi
        · exact base _
        have inc := (edge_input.mp hi).1
        have exc : o ∉ T.away v i := by
          rcases atRoot with rfl|ex
          · exact self_away
          exact fun a ↦ ex ((nesting hi).1 a)
        constructor
        · refine ih _ ((card_lt_card (nesting hi)).trans_le hs) _ _ ?_ (Or.inr ?_)
          · rw [child_nodes inc]
          rw [child_nodes inc]
          exact exc
        apply Or.inr
        change Count _ _ (T.region _) _ _
        rw [task_region,edge_mask inc]
        simpa only [side,same_side exc] using bound i
      by_contra ha
      exact stop ⟨_,⟨ha,(good 0).1,(good 1).1,(good 2).1⟩,
        (good 0).2,(good 1).2,(good 2).2⟩
  refine no ⟨_,force _ o none le_rfl (.inl rfl),?_⟩
  change T.region _ = _
  simp [mask,nodes,onNodes]

theorem valid (pos : 1 ≤ D) (size : J.I.L.m ≤ g) (width : Width univ J.l J.u W) :
    (plan h).Valid (J := J) D k g W (T.budget J.I.space J.I.a.val W) :=
  ⟨pos,size,width,leaves_ok h pos,progress h W⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree
