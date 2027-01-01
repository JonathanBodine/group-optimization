import GeneralDeltaIP.AstraStars.Classify

/-! # Realization and restoration at the terminal nodes

Refinement of GroupConstrainedIP.SignedDecomposition retaining the
certificate of the exceptional case through the same computation. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP GroupSFM.Machine Polyhedra StarRefinement Assembly Signed Circuits Matrix
open scoped Classical

open private
  signedDecomposition_aux_terminalNode.tu
  signedDecomposition_aux_cographic.A
  signedDecomposition_aux_cographic.G
  signedDecomposition_aux_cographic.f
  signedDecomposition_aux_cographic.T
  signedDecomposition_aux_cographic.p
  signedDecomposition_aux_cographic.a
  signedDecomposition_aux_cographic.v
  signedDecomposition_aux_cographic.t
  signedDecomposition_aux_piece.tree
  signedDecomposition_aux_cographic.graph
  signedDecomposition_aux_cographic.marked
  signedDecomposition_aux_piece.mk
  signedDecomposition_aux_cographic.same
  signedDecomposition_aux_cographic.covers
  signedDecomposition_aux_cographic.count
  signedDecomposition_aux_terminalNode.A
  signedDecomposition_aux_terminalNode.S
  signedDecomposition_aux_terminalNode.u
  signedDecomposition_aux_terminalNode.p
  signedDecomposition_aux_terminalNode.k
  signedDecomposition_aux_terminalNode.mk
  signedDecomposition_aux_cographic
  signedDecomposition_aux_run
  signedDecomposition_aux_piece
  signedDecomposition_aux_call
  signedDecomposition_aux_added
  signedDecomposition_aux_graphForms
  signedDecomposition_aux_batch
  signedDecomposition_aux_terminal
  signedDecomposition_aux_step
  signedDecomposition_aux_terminalNode
  signedDecomposition_aux_data
  signedDecomposition_aux_simple
  signedDecomposition_aux_circuits
  signedDecomposition_aux_bounded
  signedDecomposition_aux_compute
  signedDecomposition_aux_pull
  signedDecomposition_aux_pair
  signedDecomposition_aux_circuitsRun
  signedDecomposition_aux_oneNode
  signedDecomposition_aux_oneRun
  signedDecomposition_aux_requestB
  signedDecomposition_aux_simpleRun
  signedDecomposition_aux_classRun
  signedDecomposition_aux_triplesRun
  signedDecomposition_aux_fits
  signedDecomposition_aux_reps
  signedDecomposition_aux_marks
  signedDecomposition_aux_keep
  signedDecomposition_aux_rep
  signedDecomposition_aux_complete
  signedDecomposition_aux_unique
  signedDecomposition_aux_nonzeroCols
  from GroupOptimization.GroupConstrainedIP.SignedDecomposition

variable {n b k p e : ℕ} {S : SignedTree n b k}

section

variable {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N B K : Ω → ℕ}
  {S : ∀ i, SignedTree (N i) (B i) (K i)} {u : ∀ i, Fin (B i)}
theorem restore (R : ∀ i, signedDecomposition_aux_cographic (S i) (u i))
    (h : signedDecomposition_aux_run D src (fun i ↦ restorationInput (signedDecomposition_aux_cographic.A (R i)) (signedDecomposition_aux_cographic.G (R i)) (signedDecomposition_aux_cographic.f (R i)) (signedDecomposition_aux_cographic.T (R i))))
    (hs : Time D (fun i ↦ (signedDecomposition_aux_cographic.p (R i)) + (signedDecomposition_aux_cographic.a (R i)) + (signedDecomposition_aux_cographic.v (R i)) + (S i).cols (u i) + (signedDecomposition_aux_cographic.t (R i)))) :
    ∃ P : ∀ i, signedDecomposition_aux_piece (S i) (u i), signedDecomposition_aux_run D src (fun i ↦ (signedDecomposition_aux_piece.tree (P i)).encode) ∧ (∀ i, precisePiece (P i)) := by
  obtain ⟨q,d,e,alg⟩ := restoringParallelCopies
  obtain ⟨out,ho,spec⟩ := signedDecomposition_aux_call h hs
    (fun i ↦ alg (signedDecomposition_aux_cographic.A (R i)) (signedDecomposition_aux_cographic.G (R i)) _ (signedDecomposition_aux_cographic.f (R i)) (signedDecomposition_aux_cographic.T (R i)) (signedDecomposition_aux_cographic.graph (R i)) (signedDecomposition_aux_cographic.marked (R i)))
  choose b l U eq sz tree form markers proj more using spec
  have count (i) := signedDecomposition_aux_added (more i) (signedDecomposition_aux_cographic.A (R i)) (signedDecomposition_aux_cographic.marked (R i))
  refine ⟨fun i ↦ signedDecomposition_aux_piece.mk (b i) (l i) (U i) (tree i) (signedDecomposition_aux_graphForms (form i)) ?_ (
    fun x ↦ (proj i x).trans ((signedDecomposition_aux_cographic.same (R i)) x)) ?_ ?_,?_⟩
  · intro j g he
    obtain ⟨w,rfl⟩ := (signedDecomposition_aux_cographic.covers (R i)) j g he
    exact markers i w
  · exact (count i).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (signedDecomposition_aux_cographic.count (R i))) _)
  · rw [(sz i).1]
    have := (count i).2
    omega
  rw [funext eq] at ho
  refine ⟨ho,?_⟩
  intro i
  refine ⟨?_,(sz i).1⟩
  intro u
  change precise ((U i).display u)
  by_cases hu : u = (U i).tree.root
  · obtain ⟨w,G,he,_⟩ := (form i).1
    rw [hu,he]
    trivial
  obtain ⟨w,G,he,_⟩ := (form i).2.1 u hu
  rw [he]
  trivial

end
section

variable {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N B K : Ω → ℕ}
  {S : ∀ i, SignedTree (N i) (B i) (K i)} {u : ∀ i, Fin (B i)}

def classified (D : Ω → ℕ) (src : Ω → Value)
    (S : ∀ i, SignedTree (N i) (B i) (K i)) (u : ∀ i, Fin (B i)) :=
  ∃ C : Ω → Prop, signedDecomposition_aux_run D src (fun i ↦ .bit (decide (C i))) ∧
    (∃ R : ∀ i : {i // C i}, signedDecomposition_aux_cographic (S i.1) (u i.1),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1)
        (fun i ↦ restorationInput (signedDecomposition_aux_cographic.A (R i)) (signedDecomposition_aux_cographic.G (R i)) (signedDecomposition_aux_cographic.f (R i)) (signedDecomposition_aux_cographic.T (R i))) ∧
      Time (fun i ↦ D i.1) (fun i ↦ (signedDecomposition_aux_cographic.p (R i)) + (signedDecomposition_aux_cographic.a (R i)) + (signedDecomposition_aux_cographic.v (R i)) + (S i.1).cols (u i.1) + (signedDecomposition_aux_cographic.t (R i)))) ∧
    ∃ P : ∀ i : {i // ¬C i}, signedDecomposition_aux_piece (S i.1) (u i.1),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ (signedDecomposition_aux_piece.tree (P i)).encode) ∧ (∀ i, precisePiece (P i))

/-- Construct the cographic refinements on just the branch where they
are required. On the other branch use the direct realizations. -/
theorem branch (h : classified D src S u) :
    ∃ P : ∀ i, signedDecomposition_aux_piece (S i) (u i), signedDecomposition_aux_run D src (fun i ↦ (signedDecomposition_aux_piece.tree (P i)).encode) ∧ (∀ i, precisePiece (P i)) := by
  obtain ⟨C,⟨_,test⟩,⟨R,hr,hs⟩,Q,hq,goodQ⟩ := h
  obtain ⟨P,hp,goodP⟩ := restore (S := fun i : {i // C i} ↦ S i.1)
    (u := fun i ↦ u i.1) R hr hs
  let L (i) : signedDecomposition_aux_piece (S i) (u i) := if h : C i then P ⟨i,h⟩ else Q ⟨i,h⟩
  let E : Env Ω := ⟨fun _ ↦ silent,D,fun i ↦ .bit (decide (C i)),fun _ _ ↦ True,
    test.out.1,test.out.2⟩
  have good (i) : precisePiece (L i) := by
    dsimp only [L]
    split
    · exact goodP _
    exact goodQ _
  refine ⟨L,Seed.Integral.split (E := E) (C := C) (a := fun i ↦ (signedDecomposition_aux_piece.tree (L i)).encode) test ?_ ?_,good⟩
  · have eq : (fun i : {i // C i} ↦ (signedDecomposition_aux_piece.tree (L i.1)).encode) = (fun i ↦ (signedDecomposition_aux_piece.tree (P i)).encode) := by
      funext i
      dsimp only [L]
      rw [dite_eq_left i.2]
    rw [eq]
    exact hp
  have eq : (fun i : {i // ¬C i} ↦ (signedDecomposition_aux_piece.tree (L i.1)).encode) = (fun i ↦ (signedDecomposition_aux_piece.tree (Q i)).encode) := by
    funext i
    dsimp only [L]
    rw [dite_eq_right i.2]
  rw [eq]
  exact hq

def classify :=
  ∀ {Ω : Type} {D N B K : Ω → ℕ} (S : ∀ i, SignedTree (N i) (B i) (K i)),
    Seed.Integral.Fits D (fun _ _ ↦ True) (signedDecomposition_aux_batch S) →
    (∀ i, BinaryTree (S i)) → (∀ i, signedDecomposition_aux_terminal (S i)) →
    let size := fun j : Steps B ↦ D j.1
    classified size (signedDecomposition_aux_step S) (fun i ↦ S i.1) (fun i ↦ i.2)

end
section

variable {Ω : Type} {D : Ω → ℕ} {src x : Ω → Value}
theorem directCasesRun (I : Ω → signedDecomposition_aux_terminalNode)
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (data : signedDecomposition_aux_run D src (fun i ↦ signedDecomposition_aux_data (I i)))
    (h : directCases D src (fun i ↦ signedDecomposition_aux_simple (signedDecomposition_aux_terminalNode.A (I i)))) :
    ∃ P : ∀ i, signedDecomposition_aux_piece (signedDecomposition_aux_terminalNode.S (I i)) (signedDecomposition_aux_terminalNode.u (I i)), signedDecomposition_aux_run D src (fun i ↦ (signedDecomposition_aux_piece.tree (P i)).encode) ∧ (∀ i, precisePiece (P i)) := by
  obtain ⟨H,⟨_,test⟩,⟨v,G,hg,ok⟩,small⟩ := h
  let P (i) := if hi : H i then signedDecomposition_aux_circuits (I i) (G ⟨i,hi⟩) (ok ⟨i,hi⟩)
    else signedDecomposition_aux_bounded (I i) (small i hi).1
  let E : Env Ω := ⟨fun _ ↦ silent,D,fun i ↦ .bit (decide (H i)),fun _ _ ↦ True,
    test.out.1,test.out.2⟩
  have good (i) : precisePiece (P i) := by
    dsimp only [P]
    split
    · refine ⟨fun _ ↦ True.intro,?_⟩
      change (∑ _ : Fin 1, (signedDecomposition_aux_terminalNode.S (I i)).cols (signedDecomposition_aux_terminalNode.u (I i))) = (signedDecomposition_aux_terminalNode.S (I i)).cols (signedDecomposition_aux_terminalNode.u (I i)) + 6*0
      simp
    next hi =>
      refine ⟨?_,?_⟩
      · intro u
        exact ⟨(signedDecomposition_aux_terminalNode.A (I i)),rfl,(small i hi).2⟩
      change (∑ _ : Fin 1, (signedDecomposition_aux_terminalNode.S (I i)).cols (signedDecomposition_aux_terminalNode.u (I i))) = (signedDecomposition_aux_terminalNode.S (I i)).cols (signedDecomposition_aux_terminalNode.u (I i)) + 6*0
      simp
  refine ⟨P,Seed.Integral.split (E := E) (C := H) (a := fun i ↦ (signedDecomposition_aux_piece.tree (P i)).encode) test ?_ ?_,good⟩
  · have eq : (fun i : {i // H i} ↦ (signedDecomposition_aux_piece.tree (P i.1)).encode) =
        (fun i ↦ (signedDecomposition_aux_piece.tree (signedDecomposition_aux_circuits (I i.1) (G i) (ok i))).encode) := by
      funext i
      dsimp only [P]
      rw [dite_eq_left i.2]
    rw [eq]
    exact signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pair (signedDecomposition_aux_pull Subtype.val data) hg)
      (fun _ h ↦ signedDecomposition_aux_circuitsRun (v := v) (H := G) (I := fun i ↦ I i.1) h.fst h.snd ok)
  have eq : (fun i : {i // ¬H i} ↦ (signedDecomposition_aux_piece.tree (P i.1)).encode) =
      (fun i ↦ (signedDecomposition_aux_oneNode (.matrix (signedDecomposition_aux_terminalNode.p (I i.1)) (signedDecomposition_aux_terminalNode.A (I i.1)))).encode) := by
    funext i
    dsimp only [P]
    rw [dite_eq_right i.2]
    rfl
  rw [eq]
  exact signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val data)
    fun E h ↦ signedDecomposition_aux_oneRun (d := fun i ↦ .matrix (signedDecomposition_aux_terminalNode.p (I i.1)) (signedDecomposition_aux_terminalNode.A (I i.1))) h.fst
      ((Run.const E 2).both h.snd.fst)

theorem outcomeRun (I : Ω → signedDecomposition_aux_terminalNode)
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (data : signedDecomposition_aux_run D src (fun i ↦ signedDecomposition_aux_data (I i)))
    (h : outcome D src (fun i ↦ signedDecomposition_aux_simple (signedDecomposition_aux_terminalNode.A (I i)))) :
    classified D src (fun i ↦ (signedDecomposition_aux_terminalNode.S (I i))) (fun i ↦ (signedDecomposition_aux_terminalNode.u (I i))) := by
  obtain ⟨C,test,⟨v,G,hg,hv,ok⟩,direct⟩ := h
  let J (i : {i // C i}) := I i.1
  let R (i) := signedDecomposition_aux_requestB (J i) (G i) (ok i)
  have input := signedDecomposition_aux_pull (Subtype.val (p := C)) data
  refine ⟨C,test,⟨R,?_,?_⟩,directCasesRun (fun i ↦ I i.1) (signedDecomposition_aux_pull Subtype.val seed)
    (signedDecomposition_aux_pull Subtype.val data) direct⟩
  · refine signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pair input hg) fun E a ↦ ?_
    have mat := signedDecomposition_aux_simpleRun a.fst.snd.fst a.fst.fst (fun i ↦ signedDecomposition_aux_terminalNode.tu (J i))
    have f := signedDecomposition_aux_classRun a.fst.snd.fst a.fst.fst (fun i ↦ signedDecomposition_aux_terminalNode.tu (J i))
    exact mat.both (a.snd.both (f.both (signedDecomposition_aux_triplesRun (I := J) a.fst)))
  have w := (signedDecomposition_aux_fits input).1
  have p : Time (fun i : {i // C i} ↦ D i.1) (fun i ↦ (signedDecomposition_aux_terminalNode.p (J i))) :=
    w.mono fun i ↦ by simp only [J,signedDecomposition_aux_data,Value.integerMatrix,Value.words]; omega
  have m : Time (fun i : {i // C i} ↦ D i.1) (fun i ↦ (signedDecomposition_aux_terminalNode.S (J i)).cols (signedDecomposition_aux_terminalNode.u (J i))) :=
    w.mono fun i ↦ by simp only [J,signedDecomposition_aux_data,Value.words]; omega
  have a := m.mono (x := fun i ↦ (signedDecomposition_aux_reps (signedDecomposition_aux_terminalNode.A (J i))).card)
    fun i ↦ by simpa using Finset.card_le_univ (signedDecomposition_aux_reps (signedDecomposition_aux_terminalNode.A (J i)))
  have t : Time (fun i : {i // C i} ↦ D i.1) (fun i ↦ (signedDecomposition_aux_marks (J i)).card) :=
    w.mono fun i ↦ by
      have le : (signedDecomposition_aux_marks (J i)).card ≤ (signedDecomposition_aux_terminalNode.k (J i)) := by simpa using Finset.card_le_univ (signedDecomposition_aux_marks (J i))
      simp only [J,signedDecomposition_aux_data,Value.words] at le ⊢
      omega
  exact (((p.add a).add hv).add m).add t

end

theorem classifyProof (test : simpleTest) : classify := by
  intro Ω D N B K S fit bin term
  let size := fun j : Steps B ↦ D j.1
  let src := signedDecomposition_aux_step S
  have hb : Time D B := fit.1.mono fun i ↦ by
    simp only [signedDecomposition_aux_batch,SignedTree.encode,Value.words]; omega
  have hw : Time size (fun j ↦ (Value.idx j.2.val).words) :=
    (hb.pull Sigma.fst).mono fun i ↦ i.2.isLt
  have input : Seed.Integral.Fits size (fun _ _ ↦ True) src :=
    ⟨((fit.1.pull Sigma.fst).add hw).add (.const 1),(fit.2.pull Sigma.fst).max (.const 0)⟩
  have seed : signedDecomposition_aux_run size src (fun _ ↦ Seed.seed true) :=
    ⟨_,input.first.comp input.first.out.first⟩
  choose p A eq tu complete tri using fun j : Steps B ↦ term j.1 j.2
  let I (j : Steps B) : signedDecomposition_aux_terminalNode :=
    signedDecomposition_aux_terminalNode.mk _ _ _ (S j.1) j.2 (p j) (A j) (bin j.1) (eq j) (tu j) (complete j) (tri j)
  have data : signedDecomposition_aux_run size src (fun j ↦ signedDecomposition_aux_data (I j)) := by
    refine signedDecomposition_aux_compute seed (signedDecomposition_aux_pair ⟨_,input.first.comp input.first.out.second⟩
      ⟨_,input.second⟩) fun E h ↦ ?_
    have node := h.fst.snd.snd.get (i := Sigma.snd) h.snd
    have disp : SP E (fun j ↦ .signedDisplay (.matrix (p j) (A j))) :=
      node.fst.congr fun i ↦ by rw [eq]
    exact node.snd.fst.len.both (disp.snd.both node.snd.snd.snd)
  have simple : signedDecomposition_aux_run size src (fun j ↦ .integerMatrix (signedDecomposition_aux_simple (A j))) :=
    signedDecomposition_aux_compute seed data fun _ h ↦ signedDecomposition_aux_simpleRun (A := A) h.snd.fst h.fst tu
  have count : signedDecomposition_aux_run size src (fun j ↦ .idx (signedDecomposition_aux_reps (A j)).card) :=
    signedDecomposition_aux_compute seed data fun _ h ↦ (signedDecomposition_aux_keep (A := A) h.snd.fst h.fst tu).len
  have unit := fun j ↦ (tu j).submatrix id (signedDecomposition_aux_rep (A j))
  refine outcomeRun I seed data ?_
  refine test (fun i ↦ signedDecomposition_aux_simple (A i)) seed count simple unit
    (fun i ↦ signedDecomposition_aux_complete _ (complete i)) (fun i ↦ signedDecomposition_aux_unique _) ?_
  intro i h j
  have hn : 1 < (S i.1).cols i.2 :=
    h.trans_le (by simpa using Finset.card_le_univ (signedDecomposition_aux_reps (A i)))
  exact signedDecomposition_aux_nonzeroCols _ (complete i) hn (signedDecomposition_aux_rep (A i) j)

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
