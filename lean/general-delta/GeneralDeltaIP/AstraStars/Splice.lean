import GeneralDeltaIP.AstraStars.Live

/-! # Propagating the certificate through splicing and orientation

Refinement of GroupConstrainedIP.SignedDecomposition retaining the
certificate of the exceptional case through the same computation. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP GroupSFM.Machine Polyhedra StarRefinement Assembly Signed Circuits Matrix
open scoped Classical

open private
  signedDecomposition_aux_piece.tree
  signedDecomposition_aux_wiring.forms
  signedDecomposition_aux_run
  signedDecomposition_aux_terminal
  signedDecomposition_aux_piece
  signedDecomposition_aux_pair
  signedDecomposition_aux_batch
  signedDecomposition_aux_fits
  signedDecomposition_aux_layout
  signedDecomposition_aux_joined
  signedDecomposition_aux_order
  signedDecomposition_aux_switch
  signedDecomposition_aux_display
  signedDecomposition_aux_columns
  signedDecomposition_aux_flip
  signedDecomposition_aux_forms
  signedDecomposition_aux_layoutOf
  signedDecomposition_aux_compute
  signedDecomposition_aux_joinRun
  signedDecomposition_aux_wire
  signedDecomposition_aux_wiringSize
  signedDecomposition_aux_wiring
  signedDecomposition_aux_wiringBinary
  signedDecomposition_aux_glue
  from GroupOptimization.GroupConstrainedIP.SignedDecomposition

variable {n b k p e : ℕ} {S : SignedTree n b k}

section

variable {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N B K : Ω → ℕ}
  {S : ∀ i, SignedTree (N i) (B i) (K i)} {u : ∀ i, Fin (B i)}
theorem allPieces (classify : classify)
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true)) (hn : signedDecomposition_aux_run D src (fun i ↦ .idx (N i)))
    (ht : signedDecomposition_aux_run D src (fun i ↦ (S i).encode)) (bin : ∀ i, BinaryTree (S i))
    (term : ∀ i, signedDecomposition_aux_terminal (S i)) :
    ∃ P : ∀ i u, signedDecomposition_aux_piece (S i) u,
      signedDecomposition_aux_run D src (fun i ↦ .vec (B i) fun u ↦ (signedDecomposition_aux_piece.tree (P i u)).encode) ∧ (∀ i u, precisePiece (P i u)) := by
  obtain ⟨_,input⟩ := signedDecomposition_aux_pair seed (signedDecomposition_aux_pair hn ht)
  obtain ⟨P,⟨q,b,hb,bt,bw⟩,good⟩ := branch (classify S input.out bin term)
  let E : Env Ω := ⟨fun _ ↦ silent,D,fun i ↦ .pair (.idx (N i)) (S i).encode,
    fun _ _ ↦ True,input.out.second.out.1,input.out.second.out.2⟩
  have count : signedDecomposition_aux_run D (signedDecomposition_aux_batch S) (fun i ↦ .idx (B i)) :=
    Seed.Integral.simulated ((Run.arg E).snd.snd.len.integer fun _ ↦ rfl)
  obtain ⟨r,a,ha,atime,aw⟩ := count
  have hsize : Time D B :=
    (signedDecomposition_aux_fits (x := fun i ↦ .idx (B i)) (D := D) (src := signedDecomposition_aux_batch S)
      ⟨r,a,ha,atime,aw⟩).1.mono fun i ↦ Nat.le_succ _
  have hs := Small.sum (f := fun i j ↦ (b ⟨i,j⟩).time) bt hsize
  have hw : Time D (fun i ↦ (Cost.many fun j ↦ b ⟨i,j⟩).bits) :=
    Small.sup (f := fun i j ↦ (b ⟨i,j⟩).bits) bw
  exact ⟨fun i j ↦ P ⟨i,j⟩,⟨_,input.comp (q := .tab r q)
    ⟨fun i ↦ (a i).join (.many fun j ↦ b ⟨i,j⟩),
      fun i ↦ .tab (ha i) (fun j ↦ hb ⟨i,j⟩),
      (atime.add (hs.add ((hsize.add (.const 1)).pow 2))).add (.const 1),aw.max hw⟩⟩,fun i j ↦ good ⟨i,j⟩⟩

end

theorem assembled {c l : ℕ} {P : ∀ u, signedDecomposition_aux_piece S u}
    {hs : S.Placement} (L : signedDecomposition_aux_layout (c := c) (l := l) P hs)
    (ok : ∀ u, precisePiece (P u)) :
    preciseTree (signedDecomposition_aux_joined L) := by
  intro j
  exact (ok _).1 _

theorem ordered (ok : preciseTree S) : preciseTree (signedDecomposition_aux_order S) := by
  intro u
  let a := signedDecomposition_aux_switch (S.slot u) (S.display u)
  change precise (signedDecomposition_aux_display a (S.display u))
  have h := ok u
  cases eq : S.display u with
  | graphic | cographic => trivial
  | matrix p A =>
    rw [eq] at h
    obtain ⟨B,e,c⟩ := h
    refine ⟨B,Eq.trans ?_ e,c⟩
    ext i j
    cases ha : a j <;> simp [Resign.modTwo,signedDecomposition_aux_columns,
      signedDecomposition_aux_flip,ha,show ∀ z : ZMod 2, -z = z by decide]

def realization :=
  ∃ C : ℕ, ∀ {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {N b k : Ω → ℕ}
    (S : ∀ i, SignedTree (N i) (b i) (k i)),
    signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true) →
    signedDecomposition_aux_run D src (fun i ↦ .idx (N i)) →
    signedDecomposition_aux_run D src (fun i ↦ (S i).encode) →
    (∀ i, BinaryTree (S i)) → (∀ i, signedDecomposition_aux_terminal (S i)) →
    ∃ (c l : Ω → ℕ) (T : ∀ i, SignedTree (N i) (c i) (l i)),
      signedDecomposition_aux_run D src (fun i ↦ (T i).encode) ∧
      ∀ i, c i ≤ C * b i ∧ (∑ u, (T i).cols u) ≤ C * (∑ u, (S i).cols u) ∧
        (preciseTree (T i) ∧ (live (S i) → singletonLive (T i))) ∧ signedDecomposition_aux_forms (T i) ∧ BinaryTree (T i) ∧
        ∀ z, BinaryProjection (T i) z ↔ BinaryProjection (S i) z


theorem realize (h : classify) : realization := by
  refine ⟨5,?_⟩
  intro Ω D src N b k S seed hn ht bin term
  obtain ⟨P,hp,good⟩ := allPieces h seed hn ht bin term
  let L (i) := signedDecomposition_aux_layoutOf (P i) (bin i).toPlacement
  refine ⟨_,_,fun i ↦ signedDecomposition_aux_joined (L i),?_,fun i ↦ ?_⟩
  · exact signedDecomposition_aux_compute seed (signedDecomposition_aux_pair ht hp) fun _ z ↦
      signedDecomposition_aux_joinRun (P := P) (fun i ↦ (bin i).toPlacement) z.fst z.snd
  obtain ⟨W⟩ := signedDecomposition_aux_wire (L i)
  exact ⟨(signedDecomposition_aux_wiringSize W).1,(signedDecomposition_aux_wiringSize W).2,⟨assembled (L i) (good i),live_joined (L i) (good i)⟩, signedDecomposition_aux_wiring.forms W,signedDecomposition_aux_wiringBinary W (bin i),signedDecomposition_aux_glue W⟩

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
