import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.PatchesAndGrids
import GroupOptimization.DeltaModularIP.MarkedClusters
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.Instance
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors

/-!
# From a wall to a deep disk and graphic amalgams across a disk

Sections 8 and 9. Graphs have named edges, including parallel edges and loops.
The order of the two ends records an orientation. A sum of index types denotes
disjoint sets of elements, and coordinates on either summand retain their names.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

/-- Lemma 8.2. Nonsingularity of a square block, independent of its indexing. -/
def nonsingular [Fintype I] [Fintype J] (A : Matrix I J K) (X : Set I) (Y : Set J) :=
  X.ncard = Y.ncard ∧ (A.submatrix (Subtype.val : X → I) (Subtype.val : Y → J)).rank = X.ncard

/-- Lemma 8.2. Largest simultaneous witness for q disjoint blocks. -/
def witnessSize [Fintype I] [Fintype J] (A : Matrix I J K) (q : ℕ) :=
  sSup {t | ∃ (X : Set I) (Y : Fin q → Set J), X.ncard = t ∧
    Pairwise (Disjoint on Y) ∧ ∀ i, nonsingular A X (Y i)}

/-- Lemma 8.2. Least rank of a change to fewer than q nonzeros per row. -/
def sparseRank [Fintype J] (A : Matrix I J K) (q : ℕ) :=
  sInf {ρ | ∃ B : Matrix I J K, (∀ i, (support (B i)).ncard < q) ∧ (A-B).rank = ρ}

/-- Lemma 8.4. Complete graph on p vertices. -/
def clique (p : ℕ) : Graph (Fin p) (CliqueEdge p) :=
  ⟨fun e ↦ e.val.1, fun e ↦ e.val.2⟩

/-- Lemma 8.4. Exclusion of the gradient space in every orientation and labelling. -/
def excludes (V : Submodule K (E → K)) (p : ℕ) :=
  ∀ rev, ¬ CoordinateMinor V (LinearMap.range (((clique p).orient rev).gradient K))

/-- Lemma 8.4. The space X_A has its grid gradient followed by the readings Aa. -/
def gridReadings (A : Matrix I (GridPoint n) K) (rev : GridEdge n → Bool) :=
  let D := ((grid n).orient rev).gradient K
  LinearMap.range (LinearMap.pi (Sum.elim
    (fun e ↦ (LinearMap.proj e).comp D) (fun i ↦ (LinearMap.proj i).comp A.mulVecLin)))

/-- Lemma 8.4. Separation is measured in the maximum norm. -/
def separated (c : ℕ) («Π» : Set (GridPoint n)) :=
  «Π».Pairwise fun x y ↦ c ≤ max (Nat.dist x.1.val y.1.val) (Nat.dist x.2.val y.2.val)

/-- Lemma 8.4. On deep vertices a bounded rank change suffices. In characteristic
zero it also suffices to zero a bounded number of columns. -/
def sparseOn (A : Matrix I (GridPoint n) K) («Π» : Set (GridPoint n)) (k : ℕ) :=
  let B := A.submatrix id (Subtype.val : «Π» → GridPoint n)
  (∃ M : Matrix I «Π» K, M.rank ≤ k ∧ ∀ i, (support ((B+M) i)).ncard ≤ 1) ∧
  (CharZero K → ∃ D ⊆ «Π», D.ncard ≤ k ∧ ∀ i, (support (A i) ∩ («Π» \ D)).ncard ≤ 1)

/-- Lemma 8.4. The changed rows meet at most one shore of the partition. -/
def splitOn (A : Matrix I (GridPoint n) K) («Π» S : Set (GridPoint n)) (k : ℕ) :=
  let B := A.submatrix id (Subtype.val : «Π» → GridPoint n)
  ∃ M : Matrix I «Π» K, M.rank ≤ k ∧ ∀ i, ∀ u v : «Π», u.val ∈ S → v.val ∉ S →
    (B+M) i u = 0 ∨ (B+M) i v = 0

/-- Lemma 8.5. A batching partitions its batched marks and designates flexible batches. -/
structure Batching (O : Type) where
  batches : Set (Set O)
  nonempty : ∀ B ∈ batches, B.Nonempty
  disjoint : batches.Pairwise Disjoint
  flexible : Set (Set O)
  sub : flexible ⊆ batches

/-- Lemma 8.5. Two lists from distinct batches complete the same positions to bases.
Full row rank and the cardinality condition express that the columns form a basis. -/
def Batching.witness [Fintype I] [Fintype F] [Fintype O] (D : Batching O)
    (A : Matrix I (F ⊕ O) K) (m : ℕ) :=
  ∃ (Y : Set F) (marks : Bool → Fin m → O) (B : Bool × Fin m ↪ Set O),
    Y.ncard + m = Fintype.card I ∧
    (∀ b i, B (b,i) ∈ D.batches ∧ marks b i ∈ B (b,i)) ∧
    (∀ i, B (false,i) ∈ D.flexible) ∧ ∀ b,
      let cols : Set (F ⊕ O) := Sum.inl '' Y ∪ Sum.inr '' Set.range (marks b)
      (A.submatrix id (Subtype.val : cols → F ⊕ O)).rank = Fintype.card I

/-- Lemma 8.5. Each surviving flexible batch names its block. The value none
names the residual block. Rows follow their identity positions. -/
def Batching.blocks (D : Batching O) (A : Matrix I (F ⊕ O) K) (ι : I → F) (k : ℕ) :=
  ∃ X ⊆ D.batches, X.ncard ≤ 2*k ∧
    ∃ block : F → Option (Set O),
      (∀ f B, block f = some B → B ∈ D.flexible \ X) ∧
      (∀ i f, block (ι i) ≠ block f → A i (.inl f) = 0) ∧
      ∀ B ∈ D.batches \ X, ∀ u ∈ B, ∀ i,
        block (ι i) ≠ (if B ∈ D.flexible then some B else none) → A i (.inr u) = 0

/-- Lemma 8.5. The recurrence for hⱼ, with qⱼ computed at each step. -/
def blockBound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => let h := blockBound k j
           let q := 2*k+h
           h+q+4*q^2

/-- Lemma 8.6. Common assumptions on the oriented wall, L and the binary readings. -/
def patchData [Fintype U] [Fintype E] [Fintype F] (D p b : ℕ) (H : Wall G r)
    (L : RationalSpace (E ⊕ F)) (A : Readings (ZMod 2) U F) (V : BinarySpace (E ⊕ F)) :=
  H.whole ∧ H.omitted = ∅ ∧ H.forward ∧ μ L ≤ D ∧
    L.map (read ℚ Sum.inl) = LinearMap.range (G.gradient ℚ) ∧ excludes (bin L) p ∧
    Attached G A V ∧ dist (bin L) V ≤ b

open PlaneWall (Sphere)

/-- Theorem 8.9 (Flat dividing subwalls). Record the steps and one pair per vertex.
Original vertices have one-based coordinates. The pair (0, 0) marks all others. -/
def wallCode {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ r) : Value :=
  .pair (setCode H.steps) (.vec u fun v ↦
    if hv : ∃ p, H.vertex p = v then
      .pair (.idx hv.choose.val.1) (.idx hv.choose.val.2)
    else .pair (.idx 0) (.idx 0))

/-- Theorem 8.9. A labelled clique model or the deleted vertices and t subwalls. -/
def flatAnswer {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} (H : Wall Γ r) (p t h : ℕ)
    (out : Value) :=
  (∃ B, Model Γ (clique p) B ∧ out = .pair (.bit true) (.vec p fun i ↦ setCode (B i))) ∨
  ∃ X W, flatFamily H p t h X W ∧ out = .pair (.bit false)
    (.pair (setCode X) (.vec t fun i ↦ wallCode (W i)))

/-! ## From a wall to a deep disk -/

theorem disjointNonsingularBlocks_aux_card (X : Set I) [Fintype X] :
    Fintype.card X = X.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end GroupOptimization.DeltaModularIP.Disk
end
