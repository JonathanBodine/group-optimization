import GeneralDeltaIP.DisplayTree.Results

/-! # Keeping the exception certificate in the two network tests

Refinement of GroupConstrainedIP.SignedDecomposition retaining the
certificate of the exceptional case through the same computation. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP GroupSFM.Machine Polyhedra StarRefinement Assembly Signed Circuits Matrix
open scoped Classical

open private
  signedDecomposition_aux_tiny
  signedDecomposition_aux_simple
  signedDecomposition_aux_piece signedDecomposition_aux_piece.tree signedDecomposition_aux_piece.edges
  signedDecomposition_aux_run
  signedDecomposition_aux_graphic
  signedDecomposition_aux_block
  signedDecomposition_aux_read
  signedDecomposition_aux_chartAnswer
  signedDecomposition_aux_compute
  signedDecomposition_aux_pair
  signedDecomposition_aux_accepted
  signedDecomposition_aux_relabel
  signedDecomposition_aux_labels
  signedDecomposition_aux_graphicOfTree
  signedDecomposition_aux_pull
  signedDecomposition_aux_basisRun
  signedDecomposition_aux_freeRun
  signedDecomposition_aux_arrays
  signedDecomposition_aux_mergeGraph
  signedDecomposition_aux_rejected
  signedDecomposition_aux_few
  signedDecomposition_aux_blockRun
  signedDecomposition_aux_free
  signedDecomposition_aux_readRun
  signedDecomposition_aux_blockTU
  signedDecomposition_aux_dualLabels
  signedDecomposition_aux_fits
  signedDecomposition_aux_graphConnected
  signedDecomposition_aux_cographicOfTree
  signedDecomposition_aux_structureTheorem
  signedDecomposition_aux_standardRep
  signedDecomposition_aux_graphicMatroid
  signedDecomposition_aux_excludeR12
  signedDecomposition_aux_three
  signedDecomposition_aux_exception
  from GroupOptimization.GroupConstrainedIP.SignedDecomposition

variable {n b k p e : ℕ} {S : SignedTree n b k}

/-- The simple exceptional matrix retains the actual R10 witness. -/
def certificate (A : Mat ℤ p n) : Prop :=
  n ≤ 1 ∨ ∃ M : Matroid (Fin n), M.E = Set.univ ∧
    BinaryMatroids.Represents (Resign.modTwo A) M ∧ Decomposition.IsR10Copy M

def detailed (A : Mat ℤ p n) : Prop :=
  signedDecomposition_aux_tiny A ∧ certificate A

def precise : Display e → Prop
  | .graphic .. | .cographic .. => True
  | .matrix _ A => ∃ B, Resign.modTwo A = Resign.modTwo B ∧
      certificate (signedDecomposition_aux_simple B)

def preciseTree (S : SignedTree n b k) := ∀ u, precise (S.display u)

def precisePiece {u : Fin b} (P : signedDecomposition_aux_piece S u) :=
  let T := signedDecomposition_aux_piece.tree P
  preciseTree T ∧ (∑ v, T.cols v) = S.cols u + 6 * signedDecomposition_aux_piece.edges P

section

variable {Ω : Type} {D : Ω → ℕ} {src x : Ω → Value}
def directCases {n p : Ω → ℕ} (D : Ω → ℕ) (src : Ω → Value)
    (A : ∀ i, Mat ℤ (p i) (n i)) :=
  ∃ H : Ω → Prop, signedDecomposition_aux_run D src (fun i ↦ .bit (decide (H i))) ∧
    (∃ (v : {i // H i} → ℕ) (G : ∀ i, Graph (v i) (n i.1)),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ .signedGraph (G i)) ∧
      ∀ i, signedDecomposition_aux_graphic (A i.1) (G i)) ∧
    ∀ i, ¬H i → detailed (A i)

def outcome {n p : Ω → ℕ} (D : Ω → ℕ) (src : Ω → Value)
    (A : ∀ i, Mat ℤ (p i) (n i)) :=
  ∃ C : Ω → Prop, signedDecomposition_aux_run D src (fun i ↦ .bit (decide (C i))) ∧
    (∃ (v : {i // C i} → ℕ) (G : ∀ i, Graph (v i) (n i.1)),
      signedDecomposition_aux_run (fun i ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ .signedGraph (G i)) ∧
      Time (fun i ↦ D i.1) v ∧ ∀ i, CographicPiece (A i.1) (G i)) ∧
    directCases (fun i : {i // ¬C i} ↦ D i.1) (fun i ↦ src i.1) (fun i ↦ A i.1)

/-- The simple, irreducible case of the graph tests. The graph queries
use the fundamental all-zero and nonzero patterns of a column basis. -/
def simpleTest :=
  ∀ {Ω : Type} {D : Ω → ℕ} {src : Ω → Value} {n p : Ω → ℕ}
    (A : ∀ i, Mat ℤ (p i) (n i)),
    signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true) → signedDecomposition_aux_run D src (fun i ↦ .idx (n i)) →
    signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (A i)) →
    (∀ i, TotallyUnimodular (A i)) → (∀ i, CompleteBelow (A i) 3) →
    (∀ i, Function.Injective (Resign.modTwo (A i)).col) →
    (∀ i, 1 < n i → ∀ j, (Resign.modTwo (A i)).col j ≠ 0) →
    outcome D src A
end
section

open Resign
open TreePaths (TreeEdges ColumnPairs)

/-- Consequences of the regular-matroid classification on a simplified
terminal piece, with the basis fixed by the column order. -/
def criteria :=
  ∀ {p n} (A : Mat ℤ p n), TotallyUnimodular A → CompleteBelow A 3 →
    Function.Injective (modTwo A).col → 1 < n → (∀ j, (modTwo A).col j ≠ 0) →
    ¬TreePaths.Realizable (signedDecomposition_aux_block A) →
    (¬∃ (w : ℕ) (H : Graph w n), ∀ x, modTwo A *ᵥ x = 0 ↔ Kernel (.graphic w H) x) ∧
    (¬TreePaths.Realizable (signedDecomposition_aux_block A)ᵀ → detailed A)

variable {Ω : Type} {E : Env Ω} {N M : Ω → ℕ}
  {A : ∀ i, Mat ℤ (M i) (N i)}
set_option maxHeartbeats 800000 in
theorem directTest {D : Ω → ℕ} {src : Ω → Value} {o : Ω → TreePaths.Output}
    (seed : signedDecomposition_aux_run D src (fun _ ↦ Seed.seed true))
    (hn : signedDecomposition_aux_run D src (fun i ↦ .idx (N i))) (ha : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (A i)))
    (tu : ∀ i, TotallyUnimodular (A i)) (nz : ∀ i, 1 < N i → ∀ j, (modTwo (A i)).col j ≠ 0)
    (ho : signedDecomposition_aux_run D src (fun i ↦ signedDecomposition_aux_read (o i))) (ans : ∀ i, signedDecomposition_aux_chartAnswer (signedDecomposition_aux_block (A i)) (o i))
    (tiny : ∀ i, 1 < N i → ¬TreePaths.Realizable (signedDecomposition_aux_block (A i)) → (o i).1.headD false ≠ true → detailed (A i)) :
    directCases D src A := by
  let H i := 1 < N i ∧ (o i).1.headD false = true
  refine ⟨H,signedDecomposition_aux_compute seed (signedDecomposition_aux_pair hn ho) (fun E a ↦ (((Run.one E).lt a.fst).conj a.snd.fst.holds).congr fun i ↦ by simp [H]),?_,?_⟩
  · choose T P tree eq data using fun i : {i // H i} ↦ signedDecomposition_aux_accepted (ans i.1) i.2.2
    refine ⟨_,fun i ↦ signedDecomposition_aux_relabel (signedDecomposition_aux_labels (A i.1)) (T i) (P i),?_,
      fun i ↦ signedDecomposition_aux_graphicOfTree (tu i.1) (nz i.1 i.2.1) (tree i) (eq i)⟩
    refine signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val (signedDecomposition_aux_pair hn (signedDecomposition_aux_pair ha ho))) fun E a ↦ ?_
    have b := signedDecomposition_aux_basisRun a.fst a.snd.fst
    have f := signedDecomposition_aux_freeRun a.snd.fst a.fst
    have fields := signedDecomposition_aux_arrays (T := T) (P := P) b.len f.len (a.snd.snd.snd.congr fun i ↦ by rw [data])
    exact signedDecomposition_aux_mergeGraph (Ω := {i // H i}) (T := T) (P := P) (l := fun i ↦ signedDecomposition_aux_labels (A i.1)) a.fst
      (b.congr fun i ↦ rfl) (f.congr fun i ↦ rfl) fields.1 fields.2
  intro i h
  by_cases hi : 1 < N i
  · have hf : (o i).1.headD false ≠ true := fun e ↦ h ⟨hi,e⟩
    exact tiny i hi (signedDecomposition_aux_rejected (ans i) hf) hf
  exact ⟨signedDecomposition_aux_few (A i) hi, .inl (by omega)⟩

set_option maxHeartbeats 1200000 in
theorem simpleTestProof (cr : criteria) : simpleTest := by
  intro Ω D src n p A seed hn ha tu done inj nz
  have hr := signedDecomposition_aux_pair hn ha
  have block : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (signedDecomposition_aux_block (A i))) :=
    signedDecomposition_aux_compute seed hr fun _ h ↦ signedDecomposition_aux_blockRun h.snd h.fst tu
  have size : signedDecomposition_aux_run D src (fun i ↦ .idx (signedDecomposition_aux_free (A i)).card) :=
    signedDecomposition_aux_compute seed hr fun _ h ↦ (signedDecomposition_aux_freeRun h.snd h.fst).len
  have rank : signedDecomposition_aux_run D src (fun i ↦ .idx (overQ (A i)).rank) :=
    signedDecomposition_aux_compute seed block fun _ h ↦ h.len
  have trans : signedDecomposition_aux_run D src (fun i ↦ .integerMatrix (signedDecomposition_aux_block (A i))ᵀ) :=
    signedDecomposition_aux_compute seed (signedDecomposition_aux_pair block size) fun _ a ↦ a.fst.transposed a.snd
  obtain ⟨o,ho,ans⟩ := signedDecomposition_aux_readRun seed size block (fun i ↦ signedDecomposition_aux_blockTU (tu i))
  obtain ⟨u,hu,aux⟩ := signedDecomposition_aux_readRun seed rank trans (fun i ↦ (signedDecomposition_aux_blockTU (tu i)).transpose)
  let C i := 1 < n i ∧ (o i).1.headD false ≠ true ∧ (u i).1.headD false = true
  refine ⟨C,?_,?_,?_⟩
  · refine signedDecomposition_aux_compute seed (signedDecomposition_aux_pair hn (signedDecomposition_aux_pair ho hu)) fun E a ↦ ?_
    exact (((Run.one E).lt a.fst).conj (a.snd.fst.fst.holds.neg.conj a.snd.snd.fst.holds)).congr fun i ↦ by simp [C]
  · choose T P tree eq data using fun i : {i // C i} ↦ signedDecomposition_aux_accepted (aux i.1) i.2.2.2
    refine ⟨_,fun i ↦ signedDecomposition_aux_relabel (signedDecomposition_aux_dualLabels (A i.1)) (T i) (P i),?_,?_,fun i ↦ ?_⟩
    · refine signedDecomposition_aux_compute (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val (signedDecomposition_aux_pair hn (signedDecomposition_aux_pair ha hu))) fun E a ↦ ?_
      have b := signedDecomposition_aux_basisRun a.fst a.snd.fst
      have f := signedDecomposition_aux_freeRun a.snd.fst a.fst
      have fields := signedDecomposition_aux_arrays (T := T) (P := P) f.len b.len (a.snd.snd.snd.congr fun i ↦ by rw [data])
      exact signedDecomposition_aux_mergeGraph (Ω := {i // C i}) (T := T) (P := P) (l := fun i ↦ signedDecomposition_aux_dualLabels (A i.1)) a.fst
        (f.congr fun i ↦ rfl) (b.congr fun i ↦ rfl) fields.1 fields.2
    · exact (signedDecomposition_aux_fits (signedDecomposition_aux_pull (fun i : {i // C i} ↦ i.1) size)).1
    exact ⟨tu i.1,done i.1,inj i.1,nz i.1 i.2.1,signedDecomposition_aux_graphConnected (P := P i) (signedDecomposition_aux_dualLabels (A i.1)) (tree i),
      (cr _ (tu i.1) (done i.1) (inj i.1) i.2.1 (nz i.1 i.2.1) (signedDecomposition_aux_rejected (ans i.1) i.2.2.1)).1,
      signedDecomposition_aux_cographicOfTree (tu i.1) (tree i) (eq i)⟩
  refine directTest (signedDecomposition_aux_pull Subtype.val seed) (signedDecomposition_aux_pull Subtype.val hn) (signedDecomposition_aux_pull Subtype.val ha)
    (fun i ↦ tu i.1) (fun i ↦ nz i.1) (signedDecomposition_aux_pull Subtype.val ho) (fun i ↦ ans i.1) ?_
  intro i h he hf
  exact (cr _ (tu i.1) (done i.1) (inj i.1) h (nz i.1 h) he).2
    (signedDecomposition_aux_rejected (aux i.1) fun hu ↦ i.2 ⟨h,hf,hu⟩)

end
section

open Set Resign
open BinaryMatroids (Represents Regular)
open GraphicMatroids (Graphic Cographic)
theorem criteriaProof (dec : signedDecomposition_aux_structureTheorem) : criteria := by
  intro p n A ht hd hi _ hz hn
  obtain ⟨M,⟨hg,hr⟩,_⟩ := BinaryMatroids.exists_column_matroid (modTwo A) univ
  obtain ⟨hE,hB⟩ := signedDecomposition_aux_standardRep ht hg hr
  obtain ⟨graphic,cographic⟩ := dec.2 _ M (signedDecomposition_aux_labels A) (signedDecomposition_aux_blockTU ht) hE hB
  have hng : ¬ Graphic M := fun h ↦ hn (graphic h)
  constructor
  · rintro ⟨_,H,hH⟩
    exact hng (signedDecomposition_aux_graphicMatroid (H := H) hg hr hH)
  intro hnc
  have reg : Regular M := ⟨p,A,ht,(BinaryMatroids.tuReduction _ A ht M).mpr hr⟩
  have h := signedDecomposition_aux_excludeR12 dec.1 hd hg hr reg (signedDecomposition_aux_three hd hg hr hi hz) hng
    (fun h ↦ hnc (cographic h))
  exact ⟨signedDecomposition_aux_exception ht hg hr h,.inr ⟨M,hg,hr,h⟩⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
