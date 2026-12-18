import GroupOptimization.Statements.Decomposition
import GroupOptimization.Matroid.TutteGraphic
import GroupOptimization.Matroid.R10R12
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Set.Card.Arithmetic

/-! # The exceptional minor and the matrix alternatives

The minor proof passes to a minimal 3-connected matroid that is neither
graphic nor cographic. After the low-rank and dual cases, a graphic deletion
supplies a subdivision of K₃,₃ and four marked vertices. Rerouting the
subdivision and contracting connected sets gives a regularity obstruction
or a labelled exceptional minor.

The row and column labels of a standard representation are kept distinct. A cut
in these labels partitions the input matrix without changing its basis.
-/

namespace GroupOptimization.Decomposition

open Matrix Set Submodule GroupOptimization.BinaryMatroids GroupOptimization.GraphicMatroids
open GroupOptimization.Polyhedra (Mat TotallyUnimodular)

variable {α : Type} [Fintype α] {M : Matroid α}

private abbrev F := ZMod 2

/-- The splitter implication retains the given labelling of the minor. -/
theorem eq_of_r10_minor {R : Matroid (Fin 10)} (l : Fin 10 ↪ α)
    (hR : IsR10 R) (hr : Regular M) (hc : KConnected 3 M)
    (hm : (R.mapEmbedding l).IsMinor M) : R.mapEmbedding l = M := by
  by_contra hn
  have hp := Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨hm, hn⟩
  have he : (R.mapEmbedding l).mapEquiv (Equiv.refl α) = R.mapEmbedding l := by
    apply Matroid.ext_indep <;> simp
  exact (SporadicMatroids.main.1 α R l hR).2.2.2.2 M hr ⟨Equiv.refl α, he.symm ▸ hp⟩ hc

/-- Once the two exceptional minors are detected, the R10 alternative is terminal. -/
theorem r12_of_exceptional_minors
    (h : ∀ (α : Type) [Fintype α] (M : Matroid α), Regular M → KConnected 3 M →
      ¬ Graphic M → ¬ Cographic M →
      (∃ R : Matroid (Fin 10), ∃ l : Fin 10 ↪ α, IsR10 R ∧ (R.mapEmbedding l).IsMinor M) ∨
      (∃ R : Matroid (Fin 12), ∃ l : Fin 12 ↪ α, IsR12 R ∧ (R.mapEmbedding l).IsMinor M)) :
    R12MinorTheorem := by
  intro α _ M hr hc hg hcg hten
  rcases h α M hr hc hg hcg with ⟨R, l, hR, hm⟩ | ht
  · exact (hten ⟨R, l, hR, eq_of_r10_minor l hR hr hc hm⟩).elim
  · exact ht

section SplitterModels

open GroupOptimization.Splitter
open private stdCols from GroupOptimization.Matroid.SplitterTheorem
open private standardize basisLabels otherLabels display_base coordinates_agree indexed_indep
  Lift Lift.sub small_indep conn_dual appendCol from GroupOptimization.Matroid.R10R12

/-- Read a regular extension in the basis of its specified deletion. The last
column is the new label. Three-connectivity makes that column nonzero and
different from every old column, including the basis columns. -/
private theorem extension_display {m n : ℕ} {B : Mat (ZMod 2) m n}
    {l : Fin m ⊕ Fin n ↪ α} {x : α} (h : Displays B l (M.delete {x}))
    (hr : Regular M) (hc : KConnected 3 M) (hx : x ∈ M.E) (hs : 4 ≤ M.E.ncard) :
    ∃ (v : Fin m → ZMod 2) (l' : Fin m ⊕ Fin (n+1) ↪ α),
      Displays (appendCol B v) l' M ∧ Lift (appendCol B v) ∧
      v ≠ 0 ∧ (∀ i : Fin m, v ≠ Pi.single i 1) ∧ (∀ j : Fin n, v ≠ B.col j) := by
  classical
  have old (j : Fin m ⊕ Fin n) : l j ∈ M.E \ {x} := by
    change l j ∈ (M.delete {x}).E
    rw [h.1]
    exact mem_range_self j
  have co : M.Coindep {x} := small_indep (conn_dual.mpr hc) hs (singleton_subset_iff.mpr hx) (by simp)
  obtain ⟨P,ht,hid,hrep⟩ := standardize hr (basisLabels l) ((co.delete_isBase_iff.mp (display_base h)).1)
  have he := coordinates_agree (B := B) (l := l) P (fun i ↦ (hid i).trans (by
    ext k; by_cases hh : k = i <;> simp [hh])) (fun S ↦ by
    have hS : l '' S ⊆ M.E := by rintro _ ⟨j,_,rfl⟩; exact (old j).1
    have hd : Disjoint (l '' S) {x} := disjoint_left.mpr (by rintro _ ⟨j,_,rfl⟩; exact (old j).2)
    rw [← indexed_indep,← hrep _ hS,← h.2 S,Matroid.delete_indep_iff,and_iff_left hd])
  let pick : Fin (n+1) → α := Fin.lastCases x (otherLabels l)
  let f : Fin m ⊕ Fin (n+1) → α := Sum.elim (basisLabels l) pick
  have fnew : f (.inr (Fin.last n)) = x := by simp [f,pick]
  have fold (j : Fin m ⊕ Fin n) : f (j.map id Fin.castSucc) = l j := by
    cases j <;> simp [f,pick,otherLabels,basisLabels]
  have cases' (j : Fin m ⊕ Fin (n+1)) : j = .inr (Fin.last n) ∨
      ∃ i : Fin m ⊕ Fin n, i.map id Fin.castSucc = j := by
    cases j with
    | inl i => exact Or.inr ⟨.inl i,rfl⟩
    | inr j => exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨.inr i,rfl⟩) j
  let l' : Fin m ⊕ Fin (n+1) ↪ α := ⟨f,by
    intro i j hij
    rcases cases' i with rfl | ⟨i,rfl⟩ <;> rcases cases' j with rfl | ⟨j,rfl⟩
    · rfl
    · exact ((old j).2 ((fold j).symm.trans (hij.symm.trans fnew))).elim
    · exact ((old i).2 ((fold i).symm.trans (hij.trans fnew))).elim
    · exact congrArg _ (l.injective ((fold i).symm.trans (hij.trans (fold j))))⟩
  have hgr : M.E = range l' := by
    change M.E = range f
    apply Set.Subset.antisymm
    · intro y hy
      by_cases hyx : y = x
      · exact ⟨.inr (Fin.last n),fnew.trans hyx.symm⟩
      obtain ⟨j,hj⟩ := (h.1 ▸ (show y ∈ (M.delete {x}).E from ⟨hy,hyx⟩) : y ∈ range l)
      exact ⟨j.map id Fin.castSucc,(fold j).trans hj⟩
    · rintro _ ⟨j,rfl⟩
      rcases cases' j with rfl | ⟨i,rfl⟩
      · exact fnew.symm ▸ hx
      · exact (fold i).symm ▸ (old i).1
  have hp : P.submatrix id pick = appendCol B (P.col x) := by
    ext i j
    induction j using Fin.lastCases with
    | last => simp [pick,appendCol,col_apply]
    | cast j => simpa only [submatrix_apply,id_eq,pick,appendCol,Fin.lastCases_castSucc] using congrFun (congrFun he i) j
  have hcols : P.col ∘ l' = stdCols (appendCol B (P.col x)) := by
    funext j
    cases j with
    | inl i => exact (hid i).trans (by ext k; by_cases hh : k = i <;> simp [stdCols,hh])
    | inr j => exact congrArg (fun C : Mat (ZMod 2) m (n+1) ↦ C.col j) hp
  have hdiff (j : Fin m ⊕ Fin n) : P.col x ≠ P.col (l j) := by
    let S : Set α := {x,l j}
    have hS : S ⊆ M.E := pair_subset hx (old j).1
    have hi := (hrep S hS).mp (small_indep hc hs hS (ncard_pair (fun hh ↦ (old j).2 hh.symm)).le)
    exact fun hh ↦ (old j).2 (hi.injOn (mem_insert ..) (by simp [S]) hh).symm
  refine ⟨P.col x,l',⟨hgr,fun S ↦ ?_⟩,hp ▸ Lift.sub ht id pick,?_,?_,?_⟩
  · rw [hrep _ (hgr ▸ image_subset_range ..), indexed_indep, hcols]
    rfl
  · exact ((hrep _ (singleton_subset_iff.mpr hx)).mp (small_indep hc hs (singleton_subset_iff.mpr hx)
      (by simp))).ne_zero (mem_singleton x)
  · intro i hvi
    apply hdiff (.inl i)
    exact hvi.trans ((hid i).trans (by ext k; by_cases hh : k = i <;> simp [hh])).symm
  · intro j hvj
    exact hdiff (.inr j) (hvj.trans (congrArg (fun C : Mat (ZMod 2) m n ↦ C.col j) he).symm)

local notation "𝔽" => ZMod 2

/-- A bit at position i is the i-th coordinate of a binary column. -/
private def bitColumns {r n : ℕ} (v : Fin n → ℕ) : Mat 𝔽 r n :=
  fun i j ↦ bif (v j).testBit i then 1 else 0

private abbrev fiveBlock : Mat 𝔽 4 6 := bitColumns ![3,5,9,6,10,12]
private abbrev threeBlock : Mat 𝔽 5 4 := bitColumns ![11,13,19,21]
private abbrev fiveColumns : Mat 𝔽 4 10 := bitColumns ![1,2,4,8,3,5,9,6,10,12]
private abbrev threeColumns : Mat 𝔽 5 9 := bitColumns ![1,2,4,8,11,13,16,19,21]

private theorem inj_of_left_inverse_matrix {r s : ℕ} {U : Mat 𝔽 s r} {V : Mat 𝔽 r s}
    (h : V * U = 1) : Function.Injective U.mulVecLin := by
  intro a b he
  have hh := congrArg V.mulVec he
  simpa only [mulVecLin_apply,mulVec_mulVec,h,one_mulVec] using hh

private theorem represents_from_coordinates {r v n : ℕ} {N : Matroid (Fin n)}
    {D : Mat 𝔽 r n} {A : Mat 𝔽 v n} (h : Represents A N) (U : Mat 𝔽 v r) (V : Mat 𝔽 r v)
    (hinv : V * U = 1) (he : U * D = A) : Represents D N := by
  have hh : U.mulVecLin ∘ D.col = A.col := funext (fun j ↦ congrArg (fun C : Mat 𝔽 v n ↦ C.col j) he)
  intro S hS
  rw [h _ hS,← hh,U.mulVecLin.linearIndepOn_iff_of_injOn (inj_of_left_inverse_matrix hinv).injOn]

private theorem five_rep {N : Matroid (Fin 10)} (h : IsCycleMatroid k5 N) : Represents fiveColumns N :=
  represents_from_coordinates h.2 (bitColumns ![3,5,9,17]) (bitColumns ![0,1,2,4,8]) (by decide) (by decide)

private theorem three_rep {N : Matroid (Fin 9)} (h : IsCycleMatroid k33 N) : Represents threeColumns N :=
  represents_from_coordinates h.2 (bitColumns ![9,17,33,10,12]) (bitColumns ![0,9,17,1,2,4]) (by decide) (by decide)

open private connected_of_masks rank_of_identity from GroupOptimization.Matroid.Sums
open private model_display cols units from GroupOptimization.Matroid.R10R12

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem five_connected {K : Matroid (Fin 10)} (h : IsCycleMatroid k5 K) : KConnected 3 K :=
  connected_of_masks h.1 (five_rep h) ![113,402,676,840] [15,113,402,676,840,58,153,202,92,594,263,801]
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide) (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem three_connected {K : Matroid (Fin 9)} (h : IsCycleMatroid k33 K) : KConnected 3 K :=
  connected_of_masks h.1 (three_rep h) ![433,146,292,56,448] [79,179,316,457,244,370,121,186,309,143,206,87,103]
    (by intro i j; fin_cases i <;> fin_cases j <;> rfl) (by decide) (by decide)

private def threeOrder : Equiv.Perm (Fin 9) where
  toFun := ![0,1,2,3,6,4,5,7,8]
  invFun := ![0,1,2,3,5,6,4,7,8]
  left_inv := by decide
  right_inv := by decide

private theorem five_display {K : Matroid (Fin 10)} (h : IsCycleMatroid k5 K) (l : Fin 10 ↪ α) :
    Displays fiveBlock (finSumFinEquiv.toEmbedding.trans l) (K.mapEmbedding l) := by
  apply model_display h.1 (five_rep h) l (@finSumFinEquiv 4 6) (Equiv.refl _) fiveBlock
  rintro (j|j)
  · intro i
    have hh : ∀ i j, fiveColumns i ((@finSumFinEquiv 4 6) (.inl j)) = if i = j then 1 else 0 := by decide
    by_cases e : i = j <;> simpa [cols,units,Pi.single_apply,e] using hh i j
  · decide +revert

private theorem three_display {K : Matroid (Fin 9)} (h : IsCycleMatroid k33 K) (l : Fin 9 ↪ α) :
    Displays threeBlock ((finSumFinEquiv.trans threeOrder).toEmbedding.trans l) (K.mapEmbedding l) := by
  apply model_display h.1 (three_rep h) l ((@finSumFinEquiv 5 4).trans threeOrder) (Equiv.refl _) threeBlock
  rintro (j|j)
  · intro i
    have hh : ∀ i j, threeColumns i (((@finSumFinEquiv 5 4).trans threeOrder) (.inl j)) = if i = j then 1 else 0 := by decide
    by_cases e : i = j <;> simpa [cols,units,Pi.single_apply,e] using hh i j
  · decide +revert

open private Cert Cert.direct Cert.dual Cert.test no_hit bits encode from GroupOptimization.Matroid.R10R12

private def Repeated {m n : ℕ} (B : Mat 𝔽 m n) (v : Fin m → 𝔽) : Prop :=
  v = 0 ∨ (∃ i, v = Pi.single i 1) ∨ ∃ j, v = B.col j

private instance {m n : ℕ} (B : Mat 𝔽 m n) (v : Fin m → 𝔽) : Decidable (Repeated B v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem not_repeated {m n : ℕ} {B : Mat 𝔽 m n} {v : Fin m → 𝔽}
    (hz : v ≠ 0) (hi : ∀ i, v ≠ Pi.single i 1) (hj : ∀ j, v ≠ B.col j) : ¬ Repeated B v := by
  rintro (h|⟨i,h⟩|⟨j,h⟩)
  · exact hz h
  · exact hi i h
  · exact hj j h

private def fiveTests : List (Cert 4 7) :=
  [Cert.direct [] ![0,1,2] ![0,3,1,6],
    Cert.direct [] ![0,1,3] ![0,4,2,6],
    Cert.direct [] ![0,2,3] ![1,5,2,6],
    Cert.direct [] ![1,2,3] ![3,5,4,6]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem five_maximal (v : Fin 4 → 𝔽) (ht : Lift (appendCol fiveBlock v)) :
    Repeated fiveBlock v := by
  have h : ∀ k : Fin (2^4), let w := bits (n := 4) k
      Repeated fiveBlock w ∨ fiveTests.any (Cert.test (appendCol fiveBlock w)) = true := by decide
  obtain ⟨k,rfl⟩ := encode v
  exact (h k).resolve_right (by rw [no_hit ht]; decide)

private def fiveDualTests : List (Cert 6 5) :=
  [Cert.direct [] ![0,1,3] ![0,2,1,4],
    Cert.direct [(0,0)] ![1,2,3] ![0,4,2,1],
    Cert.dual [(2,0)] ![2,3,4] ![5,2,3,1],
    Cert.dual [(2,0)] ![1,3,4] ![4,2,3,0],
    Cert.direct [(0,0)] ![1,2,4] ![0,3,4,1],
    Cert.dual [(1,0)] ![2,3,4] ![5,4,1,2],
    Cert.direct [] ![0,2,4] ![0,3,1,4],
    Cert.dual [(1,0)] ![1,2,4] ![3,1,4,0],
    Cert.direct [(0,0)] ![1,2,5] ![0,3,2,4],
    Cert.dual [(0,0)] ![1,3,4] ![4,5,0,2],
    Cert.dual [(0,0)] ![1,2,4] ![3,5,0,1],
    Cert.direct [] ![1,2,5] ![0,3,2,4],
    Cert.direct [] ![3,4,5] ![1,3,2,4]]

private def threeDualTests : List (Cert 4 6) :=
  [Cert.direct [] ![0,1,2] ![3,5,1,0],
    Cert.direct [] ![1,2,3] ![5,4,2,0],
    Cert.direct [] ![0,1,3] ![3,2,5,0],
    Cert.direct [] ![0,2,3] ![1,4,5,0]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem threeDual_maximal (v : Fin 4 → 𝔽) (ht : Lift (appendCol threeBlock.transpose v)) :
    Repeated threeBlock.transpose v := by
  have h : ∀ k : Fin (2^4), let w := bits (n := 4) k
      Repeated threeBlock.transpose w ∨ threeDualTests.any (Cert.test (appendCol threeBlock.transpose w)) = true := by decide
  obtain ⟨k,rfl⟩ := encode v
  exact (h k).resolve_right (by rw [no_hit ht]; decide)

private def threeTests : List (Cert 5 5) :=
  [Cert.dual [] ![0,1,4] ![3,2,1,0],
    Cert.direct [] ![0,1,3] ![2,4,1,0],
    Cert.direct [] ![0,2,3] ![3,4,0,1],
    Cert.dual [] ![2,3,4] ![4,2,1,0],
    Cert.direct [] ![0,1,4] ![0,4,3,2],
    Cert.direct [] ![0,2,4] ![1,4,2,3],
    Cert.dual [] ![0,2,4] ![1,4,3,0],
    Cert.dual [] ![1,3,4] ![2,4,3,0]]

/-- Witnesses for a spanning restriction in a matrix with the same row count.
The two maps on row coordinates are inverse on the model coordinates. -/
private structure RestrictionCert (r k n : ℕ) where
  forward : Fin r → ℕ
  back : Fin r → ℕ
  pick : Fin k → Fin n

private def RestrictionCert.Valid {r k n : ℕ} (c : RestrictionCert r k n) (A : Mat 𝔽 r k) (B : Mat 𝔽 r n) : Prop :=
  (∀ i j, c.pick i = c.pick j → i = j) ∧
    (bitColumns c.back : Mat 𝔽 r r) * bitColumns c.forward = 1 ∧
    bitColumns c.forward * A = B.submatrix id c.pick

private instance {r k n : ℕ} (c : RestrictionCert r k n) (A : Mat 𝔽 r k) (B : Mat 𝔽 r n) :
    Decidable (c.Valid A B) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def splitFiveCert : ℕ → RestrictionCert 5 9 11
  | 3 => ⟨![1,2,4,16,9],![1,2,4,17,8],![0,1,2,4,5,6,7,9,10]⟩
  | 5 => ⟨![1,2,8,16,5],![1,2,17,4,8],![0,1,3,4,5,7,6,8,10]⟩
  | 6 => ⟨![1,4,8,16,3],![1,17,2,4,8],![0,2,3,4,6,7,5,8,9]⟩
  | 9 => ⟨![1,2,4,19,9],![1,2,4,17,11],![0,1,2,5,4,8,7,9,10]⟩
  | 10 => ⟨![1,2,4,21,9],![1,2,4,17,13],![0,1,2,6,8,4,7,9,10]⟩
  | 17 => ⟨![1,2,8,19,5],![1,2,17,4,11],![0,1,3,5,4,9,6,8,10]⟩
  | 20 => ⟨![1,2,8,5,25],![1,2,9,4,21],![0,1,3,6,8,10,7,9,4]⟩
  | 24 => ⟨![2,4,8,16,3],![17,1,2,4,8],![1,2,3,4,8,9,5,6,7]⟩
  | 30 => ⟨![1,2,16,21,25],![1,2,13,21,4],![0,1,4,6,8,2,7,9,3]⟩
  | 34 => ⟨![1,4,8,3,21],![1,9,2,4,19],![0,2,3,5,8,9,6,4,10]⟩
  | 36 => ⟨![1,4,8,3,25],![1,9,2,4,21],![0,2,3,5,8,9,7,10,4]⟩
  | 40 => ⟨![2,4,8,3,22],![9,1,2,4,19],![1,2,3,5,6,7,8,4,10]⟩
  | 45 => ⟨![1,4,16,19,25],![1,13,2,21,4],![0,2,4,5,8,1,7,10,3]⟩
  | 48 => ⟨![2,4,8,3,26],![9,1,2,4,21],![1,2,3,5,6,7,9,10,4]⟩
  | 51 => ⟨![1,8,16,19,21],![1,13,21,2,4],![0,3,4,5,9,1,6,10,2]⟩
  | _ => ⟨0,0,0⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem five_coextension_cases (v : Fin 6 → 𝔽) (ht : Lift (appendCol fiveBlock.transpose v))
    (hs : ¬ Repeated fiveBlock.transpose v) :
    ∃ c : RestrictionCert 5 9 11, c.Valid threeColumns (tableau (appendCol fiveBlock.transpose v).transpose) := by
  have checked : ∀ k : Fin (2^6), let w := bits (n := 6) k
      Repeated fiveBlock.transpose w ∨ fiveDualTests.any (Cert.test (appendCol fiveBlock.transpose w)) = true ∨
      (splitFiveCert k.val).Valid threeColumns (tableau (appendCol fiveBlock.transpose w).transpose) := by decide
  obtain ⟨k,rfl⟩ := encode v
  exact ⟨_,((checked k).resolve_left hs).resolve_left (by rw [no_hit ht]; decide)⟩

/-- An injective change of row coordinates and a selection of host columns
give a labelled restriction. Both the model and the ambient ground may be
smaller than the ambient label type of the host. -/
private theorem restrict_of_selected_columns {k s r n : ℕ} {K : Matroid (Fin k)}
    {D : Mat 𝔽 s k} {B : Mat 𝔽 r n} {l : Fin r ⊕ Fin n ↪ α}
    (hK : K.E = univ) (hD : Represents D K) (hB : Displays B l M)
    (f : Fin k ↪ Fin r ⊕ Fin n) (T : (Fin s → 𝔽) →ₗ[𝔽] (Fin r → 𝔽))
    (hi : Function.Injective T)
    (hv : stdCols B ∘ f = T ∘ D.col) :
    (K.mapEmbedding (f.trans l)).IsMinor M := by
  classical
  let g := f.trans l
  have hg : range g ⊆ M.E := by
    rw [hB.1]
    rintro _ ⟨j,rfl⟩
    exact mem_range_self (f j)
  have he : K.mapEmbedding g = M.delete (M.E \ range g) := by
    apply Matroid.ext_indep
    · simpa only [Matroid.mapEmbedding_ground_eq,Matroid.delete_ground,hK,image_univ]
        using (sdiff_sdiff_cancel_left hg).symm
    intro X hX
    obtain ⟨S,hS,rfl⟩ := subset_image_iff.mp hX
    have hdis : Disjoint (g '' S) (M.E \ range g) := disjoint_sdiff_right.mono_left (image_subset_range ..)
    rw [Matroid.mapEmbedding,Matroid.map_image_indep_iff hS,hD S hS,Matroid.delete_indep_iff,and_iff_left hdis]
    rw [show g '' S = l '' (f '' S) from (image_image l f S).symm,hB.2]
    change LinearIndepOn 𝔽 D.col S ↔ LinearIndepOn 𝔽 (stdCols B) (f '' S)
    rw [← T.linearIndepOn_iff_of_injOn hi.injOn (v := D.col),← hv]
    exact ⟨fun hh ↦ hh.image_of_comp f _,fun hh ↦ hh.comp_of_image f.injective.injOn⟩
  rw [show f.trans l = g from rfl,he]
  exact ⟨∅,M.E \ range g,by simp⟩

private theorem tableau_col_std {r n : ℕ} (B : Mat 𝔽 r n) (z : Fin (r+n)) :
    stdCols B (finSumFinEquiv.symm z) = (tableau B).col z := by
  induction z using Fin.addCases with
  | left j => ext i; simp [stdCols,tableau,Matrix.col_apply,Matrix.one_apply,Pi.single_apply]
  | right j => ext i; simp [stdCols,tableau,Matrix.col_apply]

private theorem RestrictionCert.minor {r k n : ℕ} {K : Matroid (Fin k)} {D : Mat 𝔽 r k}
    {B : Mat 𝔽 r n} {l : Fin r ⊕ Fin n ↪ α} {c : RestrictionCert r k (r+n)}
    (hK : K.E = univ) (hD : Represents D K) (hB : Displays B l M) (hc : c.Valid D (tableau B)) :
    ∃ f : Fin k ↪ α, (K.mapEmbedding f).IsMinor M := by
  obtain ⟨hinj,hback,hfor⟩ := hc
  let f := (⟨c.pick,@hinj⟩ : Fin k ↪ Fin (r+n)).trans finSumFinEquiv.symm.toEmbedding
  refine ⟨f.trans l,restrict_of_selected_columns hK hD hB f (bitColumns c.forward).mulVecLin
    (inj_of_left_inverse_matrix hback) ?_⟩
  funext j
  exact (tableau_col_std B (c.pick j)).trans (congrArg (fun A : Mat 𝔽 r k ↦ A.col j) hfor).symm

open private display_dual from GroupOptimization.Matroid.SplitterTheorem

private theorem model_step_size {k : ℕ} {K : Matroid (Fin k)} {l : Fin k ↪ α}
    {x : α} (hx : x ∈ M.E) (hE : K.E = univ)
    (he : M.E \ {x} = (K.mapEmbedding l).E) : M.E.ncard = k+1 := by
  have h := ncard_sdiff_singleton_add_one hx
  rw [he,Matroid.mapEmbedding_ground_eq,l.injective.injOn.ncard_image,hE,ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin] at h
  omega

/-- Every 3-connected regular single-element extension or coextension of the
cycle matroid of K₅ has a labelled cycle-matroid restriction of type K₃,₃
in the coextension case. The extension case is impossible. -/
private theorem five_step {K : Matroid (Fin 10)} {L : Matroid (Fin 9)} (hK : IsCycleMatroid k5 K)
    (hL : IsCycleMatroid k33 L) (l : Fin 10 ↪ α) (hr : Regular M) (hc : KConnected 3 M)
    (step : SingleStep (K.mapEmbedding l) M) :
    ∃ e : Fin 9 ↪ α, (L.mapEmbedding e).IsMinor M := by
  obtain ⟨x,hx,he | he⟩ := step
  · have hn := model_step_size hx hK.1 (congrArg Matroid.E he)
    obtain ⟨v,_,_,ht,hz,hi,hj⟩ := extension_display (he ▸ five_display hK l) hr hc hx (by omega)
    exact (not_repeated hz hi hj (five_maximal v ht)).elim
  have hn := model_step_size hx hK.1 (congrArg Matroid.E he)
  have hd := display_dual (five_display hK l)
  rw [← he,Matroid.dual_contract] at hd
  obtain ⟨v,g,hg,ht,hz,hi,hj⟩ := extension_display hd (regular_dual hr) (conn_dual.mpr hc) hx (by
    rw [Matroid.dual_ground]; omega)
  obtain ⟨cert,hcert⟩ := five_coextension_cases v ht (not_repeated hz hi hj)
  have hg' := display_dual hg
  rw [Matroid.dual_dual] at hg'
  exact RestrictionCert.minor hL.1 (three_rep hL) hg' hcert

/-- The nine-edge bond matroid is a maximal simple regular matroid.
Dually the cycle matroid of K₃,₃ has no regular 3-connected coextension. -/
private theorem three_no_coextension {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K)
    (l : Fin 9 ↪ α) (hr : Regular M) (hc : KConnected 3 M) {x : α} (hx : x ∈ M.E)
    (he : M.contract {x} = K.mapEmbedding l) : False := by
  have hn := model_step_size hx hK.1 (congrArg Matroid.E he)
  have hd := display_dual (three_display hK l)
  rw [← he,Matroid.dual_contract] at hd
  obtain ⟨v,_,_,ht,hz,hi,hj⟩ := extension_display hd (regular_dual hr) (conn_dual.mpr hc) hx (by
    rw [Matroid.dual_ground]; omega)
  exact not_repeated hz hi hj (threeDual_maximal v ht)

private abbrev threeTree : Mat 𝔽 6 5 := bitColumns ![9,17,33,10,12]
private abbrev tenBinary : Mat 𝔽 5 10 := (tableau r10Block).map (fun z ↦ (z : 𝔽))
private def tenOnThree : RestrictionCert 5 10 10 :=
  ⟨![1,2,8,21,16],![1,2,25,4,16],![0,1,3,8,4,7,5,9,6,2]⟩

private def EndpointColumns {v n : ℕ} (A : Mat 𝔽 v n) : Prop :=
  ∀ j, ∃ a b : Fin v, A.col j = endCol a b

private instance {v n : ℕ} (A : Mat 𝔽 v n) : Decidable (EndpointColumns A) :=
  inferInstanceAs (Decidable (∀ j, ∃ a b : Fin v, A.col j = endCol a b))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem three_extension_cases (v : Fin 5 → 𝔽) (ht : Lift (appendCol threeBlock v))
    (hs : ¬ Repeated threeBlock v) :
    EndpointColumns (threeTree * tableau (appendCol threeBlock v)) ∨
      tenOnThree.Valid tenBinary (tableau (appendCol threeBlock v)) := by
  have checked : ∀ k : Fin (2^5), let w := bits (n := 5) k
      Repeated threeBlock w ∨ threeTests.any (Cert.test (appendCol threeBlock w)) = true ∨
      EndpointColumns (threeTree * tableau (appendCol threeBlock w)) ∨
      tenOnThree.Valid tenBinary (tableau (appendCol threeBlock w)) := by decide
  obtain ⟨k,rfl⟩ := encode v
  exact ((checked k).resolve_left hs).resolve_left (by rw [no_hit ht]; decide)

private theorem model_minor_self {r n : ℕ} {N : Matroid (Fin (r+n))} {B : Mat 𝔽 r n}
    {l : Fin r ⊕ Fin n ↪ α} (hN : N.E = univ) (hB : Represents (tableau B) N)
    (hd : Displays B l M) : N.mapEmbedding (finSumFinEquiv.symm.toEmbedding.trans l) = M := by
  have hm := restrict_of_selected_columns hN hB hd finSumFinEquiv.symm.toEmbedding (LinearMap.id)
    Function.injective_id (funext (tableau_col_std B))
  symm
  apply hm.eq_of_ground_subset
  rw [hd.1,Matroid.mapEmbedding_ground_eq,hN,image_univ]
  rintro _ ⟨i,rfl⟩
  exact ⟨finSumFinEquiv i,congrArg l (finSumFinEquiv.symm_apply_apply i)⟩

/-- The first regular 3-connected ascent from the K₃,₃ cycle matroid either
adds another graph edge or gives the exceptional ten-element matroid. -/
theorem graphic_or_r10_of_k33_step {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K)
    (l : Fin 9 ↪ α) (hr : Regular M) (hc : KConnected 3 M) (step : SingleStep (K.mapEmbedding l) M) :
    Graphic M ∨ IsR10Copy M := by
  obtain ⟨x,hx,he | he⟩ := step
  · have hn := model_step_size hx hK.1 (congrArg Matroid.E he)
    have hd := three_display hK l
    rw [← he] at hd
    obtain ⟨v,g,hg,ht,hz,hi,hj⟩ := extension_display hd hr hc hx (by omega)
    rcases three_extension_cases v ht (not_repeated hz hi hj) with hgraph | hten
    · obtain ⟨N,⟨hN,hA⟩,_⟩ := exists_column_matroid (tableau (appendCol threeBlock v)) univ
      rw [← model_minor_self hN hA hg,graphic_mapEmbedding_iff]
      left
      apply (graphic_iff_endpoint_rep _).mpr
      refine ⟨6,_,?_,fun j _ ↦ hgraph j⟩
      intro S hS
      rw [hA S hS]
      exact (threeTree.mulVecLin.linearIndepOn_iff_of_injOn
        (inj_of_left_inverse_matrix (V := bitColumns ![0,9,17,1,2,4]) (by decide)).injOn).symm
    · obtain ⟨R,hR,_⟩ := exists_column_matroid tenBinary univ
      obtain ⟨f,hf⟩ := RestrictionCert.minor hR.1 hR.2 hg hten
      exact Or.inr ⟨R,f,hR,eq_of_r10_minor f hR hr hc hf⟩
  · exact (three_no_coextension hK l hr hc hx he).elim

private theorem full_map {β : Type} (K : Matroid β) (hE : K.E = univ) (l : β ↪ α) :
    K.mapSetEmbedding ((Function.Embedding.subtype (· ∈ K.E)).trans l) = K.mapEmbedding l := by
  let g := (Function.Embedding.subtype (· ∈ K.E)).trans l
  have hr : range g = range l := by
    ext y
    exact ⟨fun ⟨j,h⟩ ↦ ⟨j.val,h⟩,fun ⟨j,h⟩ ↦ ⟨⟨j,hE ▸ mem_univ _⟩,h⟩⟩
  apply Matroid.ext_indep
  · exact hr.trans (show range l = l '' K.E by rw [hE,image_univ])
  intro X _
  change (K.mapSetEmbedding g).Indep X ↔ _
  rw [Matroid.mapSetEmbedding_indep_iff,Matroid.mapEmbedding_indep_iff,hr]
  have hp : Subtype.val '' (g ⁻¹' X) = l ⁻¹' X := by
    ext z
    exact ⟨fun ⟨j,hj,h⟩ ↦ h ▸ hj,fun hz ↦ ⟨⟨z,hE ▸ mem_univ _⟩,hz,rfl⟩⟩
  rw [show (↑(g ⁻¹' X) : Set β) = Subtype.val '' (g ⁻¹' X) from rfl,hp]

private theorem full_minor_iff {β : Type} {K : Matroid β} (hE : K.E = univ) :
    HasMinorCopy M K ↔ ∃ l : β ↪ α, (K.mapEmbedding l).IsMinor M := by
  constructor
  · rintro ⟨f,hf⟩
    let l : β ↪ α := ⟨fun i ↦ f ⟨i,hE ▸ mem_univ _⟩,fun _ _ h ↦ congrArg Subtype.val (f.injective h)⟩
    refine ⟨l,?_⟩
    rw [← full_map K hE l]
    exact hf
  · rintro ⟨l,hl⟩
    exact ⟨_,(full_map K hE l).symm ▸ hl⟩

open private conn_map from GroupOptimization.Matroid.R10R12
open private wheel_card map_refl map_comp from GroupOptimization.Matroid.SplitterTheorem

private theorem full_card {β : Type} [Fintype β] {K : Matroid β}
    (hE : K.E = univ) (l : β ↪ α) : (K.mapEmbedding l).E.ncard = Fintype.card β := by
  rw [Matroid.mapEmbedding_ground_eq,l.injective.injOn.ncard_image,hE,ncard_univ,Nat.card_eq_fintype_card]

private theorem full_rank {β : Type} {K : Matroid β} (l : β ↪ α) :
    rank (K.mapEmbedding l) (K.mapEmbedding l).E = rank K K.E :=
  congrArg ENat.toNat (K.eRk_map l.injective.injOn (Subset.rfl (s := K.E)))

private theorem five_nonwheel {K : Matroid (Fin 10)} (hK : IsCycleMatroid k5 K) (l : Fin 10 ↪ α) :
    ¬ MatroidMinors.IsWheel (K.mapEmbedding l) := by
  rintro ⟨r,_,hw⟩
  have hcard := wheel_card hw
  rw [full_card hK.1,Fintype.card_fin] at hcard
  obtain rfl : r = 5 := by omega
  obtain ⟨W,g,hW,he⟩ := hw
  have hh := congrArg (fun N : Matroid α ↦ rank N N.E) he
  rw [full_rank,full_rank,rank_of_identity hK.1 (five_rep hK) (Fin.castAdd 6) (by decide),
    rank_of_identity hW.1 hW.2 (Fin.castAdd 5) (by decide)] at hh
  contradiction

private theorem graphic_model_copy {k v : ℕ} {K : Matroid (Fin k)} {G : Polyhedra.Digraph v k}
    (hK : IsCycleMatroid G K) (l : Fin k ↪ α) : Graphic (K.mapEmbedding l) :=
  ⟨_,_,G,K,l,hK,rfl⟩

/-- Seymour (7.5). A proper K₅ cycle-matroid minor in a regular
3-connected matroid forces a K₃,₃ cycle-matroid minor. -/
theorem k33_of_proper_k5 {K : Matroid (Fin 10)} {L : Matroid (Fin 9)}
    (hK : IsCycleMatroid k5 K) (hL : IsCycleMatroid k33 L)
    (hr : Regular M) (hc : KConnected 3 M) (l : Fin 10 ↪ α) (hp : (K.mapEmbedding l).IsStrictMinor M) :
    ∃ f : Fin 9 ↪ α, (L.mapEmbedding f).IsMinor M := by
  have hpc : HasProperCopy M (K.mapEmbedding l) := ⟨Equiv.refl α,by rwa [map_refl]⟩
  obtain ⟨σ,H,hm,hH,hs⟩ := splitterAscent α M _ (regular_binary hr) hc ((conn_map l).mpr (five_connected hK))
    (by rw [full_card hK.1,Fintype.card_fin]; decide) hpc
  change SingleStep ((K.mapEmbedding l).mapEmbedding σ.toEmbedding) H ∨
    WheelStep ((K.mapEmbedding l).mapEmbedding σ.toEmbedding) H at hs
  rw [map_comp K l σ.toEmbedding] at hs
  rcases hs with h | ⟨_,r,hr',hw,_⟩
  · obtain ⟨f,hf⟩ := five_step hK hL _ (regular_minor hr hm) hH h
    exact ⟨f,hf.trans hm⟩
  · exact (five_nonwheel hK _ ⟨r,hr',hw⟩).elim

/-- A regular 3-connected host outside the two graph classes contains the
specified labelled cycle matroid of K₃,₃. This applies also to the dual host. -/
theorem k33_minor {L : Matroid (Fin 9)} (hL : IsCycleMatroid k33 L)
    (hr : Regular M) (hc : KConnected 3 M) (hg : ¬ Graphic M) (hcg : ¬ Cographic M) :
    ∃ f : Fin 9 ↪ α, (L.mapEmbedding f).IsMinor M := by
  obtain ⟨K,hK,_⟩ := existsUnique_cycleMatroid k5
  have h := (GraphicMatroids.main.2.2.2 K L hK hL α M hr).2.1
  by_cases ht : HasMinorCopy M L
  · exact (full_minor_iff hL.1).mp ht
  have hk : HasMinorCopy M K := by by_contra hn; exact hcg (h.mpr ⟨hn,ht⟩)
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp hk
  exact k33_of_proper_k5 hK hL hr hc l (Matroid.isStrictMinor_iff_isMinor_ne.mpr
    ⟨hl,fun he ↦ hg (he ▸ graphic_model_copy hK l)⟩)

open private restriction_of_display from GroupOptimization.Matroid.TutteGraphic

private theorem restriction_of_rank_le {N : Matroid α} (hm : N.IsMinor M)
    (hl : rank M M.E ≤ rank N N.E) (hz : ∀ j ∈ M.E, M.Indep {j}) : N.IsRestriction M := by
  obtain ⟨C,D,hC,_,_,h⟩ := hm.exists_eq_contract_delete_disjoint
  have hdel : N.E ⊆ ((M.contract C).delete D).E := h ▸ Subset.rfl
  have hrank := rank_delete (M.contract C) hdel
  change rank ((M.contract C).delete D) N.E = _ at hrank
  rw [← h] at hrank
  have hc := rank_contract M hC (hdel.trans sdiff_subset)
  have hle := BinaryMatroids.rank_mono M (union_subset hm.subset hC)
  have hzero : rank M C = 0 := by omega
  have e : C = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
    have h := BinaryMatroids.rank_mono M (singleton_subset_iff.mpr hj)
    rw [indep_iff_rank.mp (hz j (hC hj)),ncard_singleton,hzero] at h
    omega
  rw [e,Matroid.contract_empty] at h
  exact h ▸ M.delete_isRestriction D

end SplitterModels

open scoped Classical

section Standard

variable {K : Type} [Field K] {m n : ℕ}

private abbrev standard (B : Mat K m n) := (1 : Mat K m m).fromCols B

private def shore (I : Finset (Fin m)) (J : Finset (Fin n)) : Set (Fin m ⊕ Fin n) :=
  Sum.inl '' (I : Set (Fin m)) ∪ Sum.inr '' (J : Set (Fin n))

private theorem shore_card (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (shore I J).ncard = I.card + J.card := by
  have hd : Disjoint (Sum.inl '' (I : Set (Fin m))) (Sum.inr '' (J : Set (Fin n))) :=
    disjoint_left.mpr (by rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩; cases h)
  simp [shore, ncard_union_eq hd, Sum.inl_injective.injOn.ncard_image,
    Sum.inr_injective.injOn.ncard_image]

private theorem shore_compl (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (shore I J)ᶜ = shore Iᶜ Jᶜ := by
  ext (i | j) <;> simp [shore]

private theorem exists_shore (S : Set (Fin m ⊕ Fin n)) :
    ∃ I J, S = shore I J := by
  refine ⟨(Sum.inl ⁻¹' S).toFinset, (Sum.inr ⁻¹' S).toFinset, ?_⟩
  ext (i | j) <;> simp [shore]

private noncomputable abbrev blockRank (B : Mat K m n) (I : Finset (Fin m)) (J : Finset (Fin n)) :=
  (B.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank

/-- Project away the basis labels in the shore. Its surviving column span is
the column span of the opposite row block. -/
private theorem rank_shore {M : Matroid (Fin m ⊕ Fin n)} {B : Mat K m n}
    (hE : M.E = univ) (hB : Represents (standard B) M)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    rank M (shore I J) = blockRank B Iᶜ J + I.card := by
  let p := LinearMap.funLeft K K (fun i : (Iᶜ : Finset (Fin m)) ↦ i.val)
  let U := span K (B.col '' (J : Set (Fin n)))
  have hk : LinearMap.ker p = Pi.spanSubset K (I : Set (Fin m)) := by
    ext x
    rw [Pi.mem_spanSubset_iff, LinearMap.mem_ker, funext_iff]
    exact ⟨fun h i hi ↦ h ⟨i, Finset.mem_compl.mpr hi⟩,
      fun h i ↦ h i (Finset.mem_compl.mp i.2)⟩
  have hm : U.map p = span K (range (B.submatrix (fun i : (Iᶜ : Finset (Fin m)) ↦ i.val)
      (fun j : J ↦ j.val)).col) := by
    rw [show U = span K (B.col '' (J : Set (Fin n))) from rfl, Submodule.map_span, image_image,
      image_eq_range]
    rfl
  have he : span K ((standard B).col '' shore I J) = U ⊔ LinearMap.ker p := by
    rw [hk, shore, image_union, Submodule.span_union, image_image, image_image, sup_comm]
    congr 1
    change span K ((fun i : Fin m ↦ (standard B).col (.inl i)) '' (I : Set (Fin m))) = _
    congr 2
    ext i j
    simp [Pi.spanSubset, Pi.basisFun_apply, Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [rank_columns hB (hE ▸ subset_univ _), he, dim_sup_ker, hm, hk,
    ← Matrix.rank_eq_finrank_span_cols, Pi.dim_spanSubset]
  simp [blockRank]

private theorem rank_standard {M : Matroid (Fin m ⊕ Fin n)} {B : Mat K m n}
    (hE : M.E = univ) (hB : Represents (standard B) M) : rank M M.E = m := by
  have hs : shore (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin n)) = M.E := by
    rw [hE]
    ext (i | j) <;> simp [shore]
  rw [← hs, rank_shore hE hB]
  simp only [Finset.compl_univ, Finset.card_univ, Fintype.card_fin]
  have hl := (B.submatrix (fun i : (∅ : Finset (Fin m)) ↦ i.val)
    (fun j : (Finset.univ : Finset (Fin n)) ↦ j.val)).rank_le_card_height
  simpa [blockRank, Nat.eq_zero_of_le_zero (by simpa using hl :
    blockRank B ∅ Finset.univ ≤ 0)]

/-- Fundamental-tableau formula for an arbitrary cut, over its representation field. -/
theorem connectivity_standard {M : Matroid (Fin m ⊕ Fin n)} {B : Mat K m n}
    (hE : M.E = univ) (hB : Represents (standard B) M)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    connectivity M (shore I J) = blockRank B Iᶜ J + blockRank B I Jᶜ := by
  unfold connectivity
  rw [rank_standard hE hB, rank_shore hE hB, hE, ← compl_eq_univ_sdiff,
    shore_compl, rank_shore hE hB, compl_compl]
  have hc : Iᶜ.card + I.card = m := by simp
  omega

private theorem rank_dual_shore {M : Matroid (Fin m ⊕ Fin n)} {B : Mat K m n}
    (hE : M.E = univ) (hB : Represents (standard B) M)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    rank M.dual (shore I J) = blockRank B I Jᶜ + J.card := by
  have h := rank_dual M (X := shore I J) (hE ▸ subset_univ _)
  rw [rank_standard hE hB, shore_card, hE, ← compl_eq_univ_sdiff, shore_compl,
    rank_shore hE hB, compl_compl] at h
  have hc : Iᶜ.card + I.card = m := by simp
  omega

private theorem swap_shore (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (Equiv.sumComm _ _).symm '' shore J I = shore I J := by
  ext (i | j) <;> simp [shore, image_union, image_image, Function.comp_def]

/-- Exchanging row and column labels identifies the dual standard matroid with
the standard matroid of the transpose. -/
private theorem standard_dual {M : Matroid (Fin m ⊕ Fin n)} {N : Matroid (Fin n ⊕ Fin m)}
    {B : Mat K m n} (hE : M.E = univ) (hB : Represents (standard B) M)
    (hE' : N.E = univ) (hB' : Represents (standard B.transpose) N) :
    M.dual.mapEquiv (Equiv.sumComm _ _) = N := by
  apply Matroid.ext_indep
  · rw [Matroid.mapEquiv_ground_eq, Matroid.dual_ground, hE, hE', image_univ, (Equiv.sumComm _ _).surjective.range_eq]
  intro S _
  obtain ⟨J, I, rfl⟩ := exists_shore S
  rw [Matroid.mapEquiv_indep_iff, swap_shore, indep_iff_rank, indep_iff_rank,
    rank_dual_shore hE hB, rank_shore hE' hB', shore_card, shore_card]
  have hr : blockRank B.transpose Jᶜ I = blockRank B I Jᶜ := Matrix.rank_transpose _
  rw [hr, Nat.add_comm I.card]

private theorem cast_standard (A : Mat ℤ m n) :
    ((1 : Mat ℤ m m).fromCols A).map (fun z ↦ (z : K)) =
    standard (A.map (fun z ↦ (z : K))) := by
  ext i (j | j) <;> simp [Matrix.one_apply]

private def SmallIndep {β : Type} (N : Matroid β) :=
  ∀ S ⊆ N.E, S.ncard ≤ 2 → N.Indep S

private theorem smallIndep_mapEquiv {β γ : Type} {N : Matroid β} (e : β ≃ γ)
    (hs : SmallIndep (N.mapEquiv e)) : SmallIndep N := by
  intro S hS hn
  have h := hs (e '' S) (image_mono hS) (by rwa [e.injective.injOn.ncard_image])
  simpa using h

/-- Reduced columns make the standard tableau simple, including the mixed
pairs consisting of one basis label and one nonbasis label. -/
private theorem smallIndep_of_reduced {A : Mat ℤ m n} {M : Matroid (Fin m ⊕ Fin n)}
    (hA : Represents (standard (A.map (fun z ↦ (z : ℚ)))) M)
    (h : ¬ HasDegenerateRow A.transpose) : SmallIndep M := by
  let Q := A.map (fun z ↦ (z : ℚ))
  let V := (standard Q).col
  have hw (j : Fin n) : ¬ (Function.support (A.col j)).ncard ≤ 1 :=
    fun hj ↦ h (Or.inl ⟨j, hj⟩)
  have nz (j : Fin n) : Q.col j ≠ 0 := by
    intro hz
    apply hw j
    suffices he : Function.support (A.col j) = ∅ by simp [he]
    apply eq_empty_iff_forall_notMem.mpr
    intro i
    have hi := congrFun hz i
    simpa [Q, Matrix.col, Function.mem_support] using hi
  have unit (i : Fin m) : V (.inl i) = Pi.single i (1 : ℚ) := by
    ext k; simp [V, Matrix.col, Matrix.one_apply, Pi.single_apply]
  have vn (j : Fin m ⊕ Fin n) : V j ≠ 0 := by
    cases j with
    | inl i => intro hz; have hh := congrFun ((unit i).symm.trans hz) i; simpa using hh
    | inr j => exact nz j
  have mix (i : Fin m) (j : Fin n) : LinearIndepOn ℚ V {.inl i, .inr j} := by
    rw [linearIndepOn_pair_iff V Sum.inl_ne_inr (vn _)]
    intro c he
    apply hw j
    apply le_trans (ncard_le_ncard (t := {i}) ?_) (by simp)
    intro k hk
    by_contra hki
    have hh := congrFun he k
    rw [unit, Pi.smul_apply, Pi.single_eq_of_ne hki, smul_zero] at hh
    change 0 = (A k j : ℚ) at hh
    exact hk (by exact_mod_cast hh.symm : A.col j k = 0)
  have pair (a b : Fin m ⊕ Fin n) (hab : a ≠ b) : LinearIndepOn ℚ V {a,b} := by
    rcases a with i | j <;> rcases b with k | l
    · have hi : LinearIndependent ℚ (V ∘ (Sum.inl : Fin m → Fin m ⊕ Fin n)) := by
        have hv : V ∘ (Sum.inl : Fin m → Fin m ⊕ Fin n) = (Pi.basisFun ℚ (Fin m)) := by
          funext i; rw [Function.comp_apply, unit, Pi.basisFun_apply]
        rw [hv]; exact (Pi.basisFun ℚ (Fin m)).linearIndependent
      simpa using (hi.linearIndepOn {i,k}).image_of_comp Sum.inl V
    · exact mix i l
    · rw [pair_comm]; exact mix k j
    · have hi : LinearIndepOn ℚ Q.col {j,l} := by
        by_contra hn
        exact h (Or.inr ⟨j,l,fun he ↦ hab (congrArg _ he), hn⟩)
      have hv : Q.col = V ∘ Sum.inr := rfl
      rw [hv] at hi
      simpa using hi.image_of_comp Sum.inr V
  intro S hS hn
  rw [hA S hS]
  rcases Nat.lt_or_eq_of_le hn with hl | he
  · rcases (ncard_le_one_iff_eq S.toFinite).mp (by omega : S.ncard ≤ 1) with rfl | ⟨j,rfl⟩
    · exact linearIndepOn_empty ..
    · exact LinearIndepOn.singleton (vn j)
  obtain ⟨a,b,hab,rfl⟩ := ncard_eq_two.mp he
  exact pair a b hab

end Standard

/-- In a simple binary matroid a shore of rank at most two has at most
three elements, since zero is absent from the binary column configuration. -/
private theorem four_rank {S : Set α} (hb : Binary M) (hs : SmallIndep M)
    (hS : S ⊆ M.E) (hn : 4 ≤ S.ncard) : 3 ≤ rank M S := by
  obtain ⟨r,A,hA⟩ := hb
  let V := span (ZMod 2) (A.col '' S)
  let g (j : S) : V := ⟨A.col j, subset_span (mem_image_of_mem _ j.2)⟩
  have hi : Function.Injective g := by
    intro j k h
    apply Subtype.ext
    by_contra hne
    have hI := hs {j.val,k.val} (pair_subset (hS j.2) (hS k.2)) (ncard_pair hne).le
    exact hne (((hA _ hI.subset_ground).mp hI).injOn (mem_insert ..) (by simp) (congrArg Subtype.val h))
  have hlt := Fintype.card_lt_of_injective_of_notMem (f := g) hi (b := 0) (by
    rintro ⟨j,hj⟩
    have hI := hs {j.val} (singleton_subset_iff.mpr (hS j.2)) (by simp)
    exact ((hA _ hI.subset_ground).mp hI).ne_zero (mem_singleton _) (congrArg Subtype.val hj))
  rw [Fintype.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hlt
  change S.ncard < 2 ^ Module.finrank (ZMod 2) V at hlt
  rw [rank_columns hA hS]
  change 3 ≤ Module.finrank (ZMod 2) V
  by_contra! h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show Module.finrank (ZMod 2) V ≤ 2 by omega)
  omega

private theorem cut_rank_sum {S : Set α} (hS : S ⊆ M.E) :
    connectivity M S + S.ncard = rank M S + rank M.dual S := by
  have := rank_ground_le M hS
  have := rank_dual M hS
  unfold connectivity
  omega

private theorem low_cut_of_disconnected (hs : SmallIndep M) (hd : SmallIndep M.dual)
    (hn : 8 ≤ M.E.ncard) (hc : ¬ KConnected 3 M) :
    ∃ S ⊆ M.E, 4 ≤ S.ncard ∧ 4 ≤ (M.E \ S).ncard ∧ connectivity M S ≤ 2 := by
  classical
  unfold KConnected at hc
  push Not at hc
  obtain ⟨j, hj, X, hX, hx, hy, hl⟩ := hc
  have hthree (S : Set α) (hS : S ⊆ M.E) (hsz : j ≤ S.ncard)
      (hcS : connectivity M S < j) : 3 ≤ S.ncard := by
    by_contra! hsmall
    have he := cut_rank_sum hS
    rw [indep_iff_rank.mp (hs _ hS (by omega)), indep_iff_rank.mp (hd _ hS (by omega))] at he
    omega
  have hsym := (connectivityLaws M X hX).1
  have h3 := hthree X hX hx hl
  have h3' := hthree (M.E \ X) sdiff_subset hy (hsym ▸ hl)
  have grow (S : Set α) (hS : S ⊆ M.E) (hsz : S.ncard = 3) (hv : connectivity M S < j) :
      ∃ T ⊆ M.E, 4 ≤ T.ncard ∧ 4 ≤ (M.E \ T).ncard ∧ connectivity M T ≤ 2 := by
    obtain ⟨e, he, heS⟩ := not_subset.mp (show ¬ M.E ⊆ S by
      intro he; have := ncard_le_ncard he; omega)
    have hT := insert_subset he hS
    have ht := ncard_insert_of_notMem heS (s := S)
    have hcard := ncard_sdiff_add_ncard_of_subset hT
    have hr : rank M (insert e S) ≤ rank M S + 1 := by
      rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one, cast_rank, cast_rank]
      exact M.eRk_insert_le_add_one e S
    have hm := BinaryMatroids.rank_mono M (show M.E \ insert e S ⊆ M.E \ S from
      fun _ h ↦ ⟨h.1, fun hs ↦ h.2 (mem_insert_of_mem _ hs)⟩)
    refine ⟨_, hT, by omega, by omega, ?_⟩
    unfold connectivity at hv ⊢
    omega
  by_cases hx4 : 4 ≤ X.ncard
  · by_cases hy4 : 4 ≤ (M.E \ X).ncard
    · exact ⟨X,hX,hx4,hy4,by omega⟩
    · exact grow _ sdiff_subset (by omega) (hsym ▸ hl)
  · exact grow X hX (by omega) hl

section SplitterDeletion

open GroupOptimization.Splitter
open private step_strict map_comp map_refl wheel_card from GroupOptimization.Matroid.SplitterTheorem
open private small_indep conn_dual conn_map from GroupOptimization.Matroid.R10R12
open private large_side_rank from GroupOptimization.Matroid.TutteGraphic

private theorem noLarge_of_connected {N : Matroid α} (hc : KConnected 3 N) :
    NoLargeTwoCut N := by
  intro S hS ha hb
  exact le_of_not_gt (fun hh ↦ hc 2 (by decide) S ⟨hS,by omega,by omega,hh⟩)

/-- A nonminimal two-separation in the deletion lifts through a chain of
contractions preserving three-connectivity. The only delicate shore has
three elements. Simplicity after contraction makes it independent, while
binary simplicity in the dual gives dual rank at least two. -/
private theorem lift_noLarge_delete (hb : Binary M) (hc : KConnected 3 M)
    {x y : α} (hx : x ∈ M.E) (hy : y ∈ (M.contract {x}).E)
    (hc' : KConnected 3 (M.contract {x})) (hn : 4 ≤ (M.contract {x}).E.ncard)
    (h : NoLargeTwoCut ((M.contract {x}).delete {y})) : NoLargeTwoCut (M.delete {y}) := by
  let P := M.delete {y}
  let Q := P.contract {x}
  have hd : Disjoint ({x} : Set α) {y} := disjoint_singleton_right.mpr hy.2
  have heq : (M.contract {x}).delete {y} = Q := Matroid.contract_delete_comm M hd
  have hQ : NoLargeTwoCut Q := heq ▸ h
  have hMP : 4 ≤ M.E.ncard := hn.trans (ncard_le_ncard sdiff_subset)
  have side {S : Set α} (hS : S ⊆ P.E) (hxS : x ∈ S) (hs : 3 ≤ S.ncard)
      (ht : 3 ≤ (P.E \ S).ncard) : 2 ≤ connectivity P S := by
    let U := S \ {x}
    have hU : U ⊆ Q.E := fun _ hu ↦ ⟨hS hu.1,hu.2⟩
    have hEU : S ∩ Q.E = U := by
      ext k
      exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hU h⟩⟩
    have hcomp : Q.E \ U = P.E \ S := by
      ext k
      constructor
      · rintro ⟨⟨hk,hne⟩,hu⟩
        exact ⟨hk,fun hs ↦ hu ⟨hs,hne⟩⟩
      · rintro ⟨hk,hs⟩
        exact ⟨⟨hk,fun (he : k = x) ↦ hs (he ▸ hxS)⟩,fun hu ↦ hs hu.1⟩
    have hcard : U.ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hxS
    by_cases hu : 3 ≤ U.ncard
    · have hv := hQ U hU hu (by rwa [hcomp])
      have hminor : Q.IsMinor P := ⟨{x},∅,by simp [Q]⟩
      exact hv.trans (hEU ▸ (minorLaws P).2.2 Q hminor S hS)
    have hsmall := small_indep hc' hn (show U ⊆ (M.contract {x}).E from fun _ hk ↦ ⟨(hS hk.1).1,hk.2⟩) (by omega)
    have hind : M.Indep S := by
      have hi := (small_indep hc hMP (singleton_subset_iff.mpr hx) (by simp)).union_indep_iff_contract_indep.mpr hsmall
      rwa [union_eq_self_of_subset_left (singleton_subset_iff.mpr hxS)] at hi
    have hdel : P.Indep S := Matroid.delete_indep_iff.mpr ⟨hind,(subset_sdiff.mp hS).2⟩
    have hdual : 2 ≤ rank P.dual S := by
      change 2 ≤ rank (M.delete {y}).dual S
      rw [Matroid.dual_delete]
      exact large_side_rank hy.1 (conn_dual.mpr hc) (binary_dual hb) hMP hS hs
    have he := cut_rank_sum hS
    rw [indep_iff_rank.mp hdel] at he
    omega
  intro S hS hs ht
  have hxp : x ∈ P.E := ⟨hx,disjoint_singleton_left.mp hd⟩
  by_cases hxS : x ∈ S
  · exact side hS hxS hs ht
  · change 2 ≤ connectivity P S
    rw [← (connectivityLaws P S hS).1]
    exact side sdiff_subset ⟨hxp,hxS⟩ ht (by rwa [sdiff_sdiff_cancel_left hS])

/-- The final step of a splitter chain starting at a nonwheel retains a
(possibly relabelled) copy of the starting minor in its predecessor. -/
private theorem splitter_last {N : Matroid α} (hb : Binary M) (hc : KConnected 3 M)
    (hN : KConnected 3 N) (hn : 6 ≤ N.E.ncard) (hnw : ¬ MatroidMinors.IsWheel N)
    (hp : N.IsStrictMinor M) :
    ∃ H : Matroid α, KConnected 3 H ∧ SingleStep H M ∧
      ∃ σ : Equiv.Perm α, (N.mapEquiv σ).IsMinor H := by
  have hpc : HasProperCopy M N := ⟨Equiv.refl α,by rwa [map_refl]⟩
  obtain ⟨t,ht,s,P,⟨σ,hσ⟩,he,hconn,hzero,hsteps⟩ := Splitter.main.1 α M N hb hc hN hn hpc
  have step (i : Fin t) : SingleStep (P i.castSucc) (P i.succ) := by simpa [hzero hnw] using hsteps i
  have chain (i : Fin (t+1)) : (P 0).IsMinor (P i) := by
    induction i using Fin.induction with
    | zero => exact Matroid.IsMinor.refl
    | succ i ih => exact ih.trans (step_strict (step i)).isMinor
  let j : Fin t := ⟨t-1,by omega⟩
  have hj : j.succ = Fin.last t := Fin.ext (by dsimp [j]; omega)
  exact ⟨P j.castSucc,hconn _,by simpa [hj,he] using step j,σ,hσ ▸ chain _⟩

/-- In any proper 3-connected regular host of the K₃,₃ cycle matroid,
some deletion retains that minor and has no large 2-separation. -/
theorem k33_internal_deletion {M : Matroid α} {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K)
    (hr : Regular M) (hc : KConnected 3 M) (l : Fin 9 ↪ α)
    (hp : (K.mapEmbedding l).IsStrictMinor M) :
    ∃ y ∈ M.E, NoLargeTwoCut (M.delete {y}) ∧ ∃ f : Fin 9 ↪ α, (K.mapEmbedding f).IsMinor (M.delete {y}) := by
  have hn : (K.mapEmbedding l).E.ncard = 9 := full_card hK.1 l
  have hnw : ¬ MatroidMinors.IsWheel (K.mapEmbedding l) := by rintro ⟨r,_,hw⟩; have := wheel_card hw; omega
  obtain ⟨H,hH,step,σ,hs⟩ := splitter_last (regular_binary hr) hc ((conn_map l).mpr (three_connected hK))
    (by omega) hnw hp
  change ((K.mapEmbedding l).mapEmbedding σ.toEmbedding).IsMinor H at hs
  rw [map_comp K l σ.toEmbedding] at hs
  let f := l.trans σ.toEmbedding
  have hlt := ncard_lt_ncard (step_strict step).ssubset
  obtain ⟨x,hx,h | h⟩ := step
  · exact ⟨x,hx,h ▸ noLarge_of_connected hH,f,h ▸ hs⟩
  by_cases he : K.mapEmbedding f = H
  · exact (three_no_coextension hK f hr hc hx (h.trans he.symm)).elim
  have hminor : H.IsMinor M := h ▸ (show (M.contract {x}).IsMinor M from ⟨{x},∅,by simp⟩)
  obtain ⟨y,hy,hcut,g,hg⟩ := k33_internal_deletion (M := H) hK (regular_minor hr hminor) hH f
    (Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨hs,he⟩)
  subst H
  have hcard : (K.mapEmbedding f).E.ncard = 9 := full_card hK.1 f
  have hsz : (K.mapEmbedding f).E.ncard ≤ (M.contract {x}).E.ncard := ncard_le_ncard hs.subset
  have hd : Disjoint ({x} : Set α) {y} := disjoint_singleton_right.mpr hy.2
  refine ⟨y,hy.1,lift_noLarge_delete (regular_binary hr) hc hx hy hH (by omega) hcut,g,?_⟩
  rw [Matroid.contract_delete_comm M hd] at hg
  exact hg.trans (show ((M.delete {y}).contract {x}).IsMinor (M.delete {y}) from ⟨{x},∅,by simp⟩)
termination_by M.E.ncard
decreasing_by exact hlt

/-- A minimal nongraphic, noncographic 3-connected minor. Minimality is
tested only on proper minors which retain three-connectivity. -/
def MinimalMixed (M : Matroid α) : Prop :=
  KConnected 3 M ∧ ¬ Graphic M ∧ ¬ Cographic M ∧
    ∀ N : Matroid α, N.IsStrictMinor M → KConnected 3 N → Graphic N ∨ Cographic N

private theorem exists_minimalMixed {M : Matroid α} (hc : KConnected 3 M) (hg : ¬ Graphic M) (hcog : ¬ Cographic M) :
    ∃ H : Matroid α, H.IsMinor M ∧ MinimalMixed H := by
  classical
  by_cases h : ∀ N : Matroid α, N.IsStrictMinor M → KConnected 3 N → Graphic N ∨ Cographic N
  · exact ⟨M,Matroid.IsMinor.refl,hc,hg,hcog,h⟩
  push Not at h
  obtain ⟨N,hN,hcN,hgN,hcgN⟩ := h
  have hlt := ncard_lt_ncard hN.ssubset
  obtain ⟨H,hH,hm⟩ := exists_minimalMixed (M := N) hcN hgN hcgN
  exact ⟨H,hH.trans hN.isMinor,hm⟩
termination_by M.E.ncard
decreasing_by exact hlt

private theorem not_cographic_of_k33 {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K)
    (h : HasMinorCopy M K) : ¬ Cographic M := fun hg ↦ k33_bond_nongraphic hK (hg.of_minorCopy h.dual)

theorem MinimalMixed.graphic_of_k33 (hm : MinimalMixed M) {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K)
    {N : Matroid α} (hN : N.IsStrictMinor M) (hc : KConnected 3 N) (h : HasMinorCopy N K) : Graphic N :=
  (hm.2.2.2 N hN hc).resolve_right (not_cographic_of_k33 hK h)

/-- Restriction to representatives of the columns preserves every simple
minor up to labelling. The contracted columns are represented by the same
set of vectors on both sides, so all the ranks after contraction agree. -/
private theorem minor_in_representatives {k : ℕ} {K : Matroid (Fin k)} (hK : K.E = univ)
    (hc : KConnected 3 K) (hn : 4 ≤ k)
    {s : ℕ} {B : Matrix (Fin s) α (ZMod 2)} (hB : Represents B M) {S : Set α}
    (hS : S ⊆ M.E) (he : B.col '' S = B.col '' M.E) (l : Fin k ↪ α)
    (hm : (K.mapEmbedding l).IsMinor M) :
    ∃ g : Fin k ↪ α, (K.mapEmbedding g).IsMinor (M.delete (M.E \ S)) := by
  classical
  let P := M.delete (M.E \ S)
  have hP : P.E = S := sdiff_sdiff_cancel_left hS
  have hBP : Represents B P := represents_delete hB _
  have hE : (K.mapEmbedding l).E = range l := by rw [Matroid.mapEmbedding_ground_eq,hK,image_univ]
  have hsize : 4 ≤ (K.mapEmbedding l).E.ncard := by rw [full_card hK l,Fintype.card_fin]; exact hn
  obtain ⟨C,D,hC,_,_,hCD⟩ := hm.exists_eq_contract_delete_disjoint
  have hground (j : Fin k) : l j ∈ (K.mapEmbedding l).E := hE.symm ▸ mem_range_self _
  have hld (Y : Set (Fin k)) : l '' Y ⊆ ((M.contract C).delete D).E := by
    rw [← hCD]; exact hE.symm ▸ image_subset_range ..
  have hcol : ∀ j, ∃ a ∈ S, B.col a = B.col (l j) := fun j ↦
    (he.symm ▸ mem_image_of_mem B.col (hm.subset (hground j)) : B.col (l j) ∈ B.col '' S)
  choose a ha hae using hcol
  let g : Fin k ↪ α := ⟨a,by
    intro i j hij
    by_contra hne
    have hpair := small_indep ((conn_map l).mpr hc) hsize (pair_subset (hground i) (hground j)) (ncard_pair (l.injective.ne hne)).le
    have hi := hpair.of_isMinor hm
    exact l.injective.ne hne (((hB _ hi.subset_ground).mp hi).injOn (mem_insert ..) (by simp)
      ((hae i).symm.trans ((congrArg B.col hij).trans (hae j))))⟩
  have hecols (Y : Set (Fin k)) : B.col '' (g '' Y) = B.col '' (l '' Y) := by
    rw [image_image,image_image]
    exact image_congr (fun j _ ↦ hae j)
  let C' := {a ∈ S | B.col a ∈ B.col '' C}
  have hC' : C' ⊆ P.E := fun _ h ↦ hP.symm ▸ h.1
  have hcc : B.col '' C' = B.col '' C := by
    apply Subset.antisymm
    · rintro _ ⟨a,ha,rfl⟩; exact ha.2
    · rintro _ ⟨j,hj,rfl⟩
      obtain ⟨a,ha,hh⟩ := (he.symm ▸ mem_image_of_mem B.col (hC hj) : B.col j ∈ B.col '' S)
      exact ⟨a,⟨ha,hh.symm ▸ mem_image_of_mem B.col hj⟩,hh⟩
  have mapRank (f : Fin k ↪ α) (Y : Set (Fin k)) : rank (K.mapEmbedding f) (f '' Y) = rank K Y :=
    congrArg ENat.toNat (K.eRk_map f.injective.injOn (hK.symm ▸ subset_univ Y))
  have oldRank (Y : Set (Fin k)) : rank K Y + rank M C = rank M (l '' Y ∪ C) := by
    rw [← mapRank l Y,hCD,rank_delete (M.contract C) (hld Y)]
    exact rank_contract M hC ((hld Y).trans sdiff_subset)
  have hdis (j : Fin k) : g j ∉ C' := by
    intro h
    have hmj : B.col (l j) ∈ B.col '' C := hae j ▸ h.2
    have hcols : B.col '' (l '' {j} ∪ C) = B.col '' C := by
      rw [image_union,image_singleton,image_singleton,union_eq_right]; exact singleton_subset_iff.mpr hmj
    have hsub := (hld {j}).trans (sdiff_subset.trans sdiff_subset)
    have hj := oldRank {j}
    rw [rank_columns hB (union_subset hsub hC),hcols,← rank_columns hB hC] at hj
    have hjK := small_indep hc (by simpa [hK] using hn) (singleton_subset_iff.mpr (hK.symm ▸ mem_univ j))
      (by simp)
    rw [indep_iff_rank.mp hjK,ncard_singleton] at hj
    omega
  have hgr : range g ⊆ (P.contract C').E := by
    rintro _ ⟨j,rfl⟩
    exact ⟨hP.symm ▸ ha j,hdis j⟩
  let Q := (P.contract C').delete (range g)ᶜ
  have hQ : Q.E = range g := by
    change (P.contract C').E \ (range g)ᶜ = range g
    rw [Set.sdiff_compl,inter_eq_right.mpr hgr]
  have newRank (Y : Set (Fin k)) : rank Q (g '' Y) = rank K Y := by
    have hY : g '' Y ⊆ Q.E := hQ.symm ▸ image_subset_range ..
    have hgY := (image_subset_range g Y).trans hgr
    have hrank := rank_contract P hC' hgY
    have hleft : rank P C' = rank M C := by rw [rank_columns hBP hC',hcc,← rank_columns hB hC]
    have hright : rank P (g '' Y ∪ C') = rank M (l '' Y ∪ C) := by
      rw [rank_columns hBP (union_subset (hgY.trans sdiff_subset) hC'),
        rank_columns hB (union_subset ((hld Y).trans (sdiff_subset.trans sdiff_subset)) hC),
        image_union,image_union,hecols,hcc]
    rw [hleft,hright,← oldRank Y] at hrank
    exact (rank_delete (P.contract C') hY).trans (Nat.add_right_cancel hrank)
  have hEq : K.mapEmbedding g = Q := by
    apply Matroid.ext_indep (by rw [Matroid.mapEmbedding_ground_eq,hK,image_univ,hQ])
    intro X hX
    rw [Matroid.mapEmbedding_ground_eq,hK,image_univ] at hX
    obtain ⟨Y,rfl⟩ := subset_range_iff_exists_image_eq.mp hX
    rw [indep_iff_rank,indep_iff_rank,mapRank,newRank]
  exact ⟨g,hEq.symm ▸ P.contract_delete_isMinor C' (range g)ᶜ⟩

/-- The graphic and cographic obstruction tests survive simplification and
cosimplification, since all four models in Tutte's test are 3-connected. -/
private theorem core_copies {s k : ℕ} {K : Matroid (Fin k)} (hK : K.E = univ)
    (hc : KConnected 3 K) (hn : 4 ≤ k) {B : Matrix (Fin s) α (ZMod 2)} (hB : Represents B M.dual)
    {S : Set α} (hS : S ⊆ M.E) (he : B.col '' S = B.col '' M.E) (h : HasMinorCopy M K) :
    HasMinorCopy (M.contract (M.E \ S)) K := by
  obtain ⟨l,hl⟩ := (full_minor_iff (K := K.dual) hK).mp h.dual
  obtain ⟨g,hg⟩ := minor_in_representatives (K := K.dual) hK (conn_dual.mpr hc) hn hB hS he l hl
  have hcopy := (full_minor_iff (K := K.dual) hK).mpr ⟨g,hg⟩
  exact (hasMinorCopy_dual_iff _ K).mp (by simpa only [Matroid.dual_contract,Matroid.dual_ground] using hcopy)

/-- The chosen deletion of a minimal mixed matroid is graphic even when
it contains series pairs. Its cosimplification retains the K₃,₃ minor,
and any graphic obstruction in the deletion would survive there as well. -/
theorem MinimalMixed.graphic_deletion (hm : MinimalMixed M) (hr : Regular M)
    {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) {x : α} (hx : x ∈ M.E)
    (hcut : NoLargeTwoCut (M.delete {x})) (h : HasMinorCopy (M.delete {x}) K) : Graphic (M.delete {x}) := by
  let N := M.delete {x}
  have hmN : N.IsStrictMinor M := step_strict ⟨x,hx,Or.inl rfl⟩
  have hrN := regular_minor hr hmN.isMinor
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp h
  have hs : 4 ≤ M.E.ncard := by
    have hn : (K.mapEmbedding l).E.ncard = 9 := full_card hK.1 l
    have := ncard_le_ncard (hl.trans hmN.isMinor).subset
    omega
  obtain ⟨s,B,hB⟩ := regular_binary (regular_dual hrN)
  obtain ⟨S,hS,hrep⟩ := exists_subset_bijOn N.E B.col
  let P := N.contract (N.E \ S)
  have hp : P.IsStrictMinor M := (show P.IsMinor N from ⟨N.E \ S,∅,by simp [P]⟩).trans_isStrictMinor hmN
  have hc := cosimple_core_of_reps hB hm.1 hs hx hcut hS hrep
  have hg := hm.graphic_of_k33 hK hp hc (core_copies hK.1 (three_connected hK) (by decide) hB hS hrep.image_eq h)
  obtain ⟨L,hL,_⟩ := existsUnique_cycleMatroid k5
  have hob := (GraphicMatroids.main.2.2.2 L K hL hK α P (regular_minor hr hp.isMinor)).1.mp hg
  apply (GraphicMatroids.main.2.2.2 L K hL hK α N hrN).1.mpr
  refine ⟨fun hh ↦ hob.1 ?_,fun hh ↦ hob.2 ?_⟩
  · exact core_copies (K := L.dual) hL.1 (conn_dual.mpr (five_connected hL)) (by decide) hB hS hrep.image_eq hh
  · exact core_copies (K := K.dual) hK.1 (conn_dual.mpr (three_connected hK)) (by decide) hB hS hrep.image_eq hh

end SplitterDeletion

section GraftReduction

open GroupOptimization.Splitter
open private conn_dual small_indep from GroupOptimization.Matroid.R10R12
open private step_strict connected_one_extra rep_pair from GroupOptimization.Matroid.SplitterTheorem
open private supportV Ends atVertex series_nz nonspanning_row rowSet indep_two_columns
  from GroupOptimization.Matroid.TutteGraphic
open private SeriesFamily.edge_eq SeriesFamily.removed_sub from GroupOptimization.Matroid.TutteGraphic

private theorem end_weight {r : ℕ} (a b : Fin r) : (supportV (endCol a b)).ncard ≤ 2 := by
  refine (ncard_le_ncard (t := {a,b}) ?_).trans (ncard_insert_le .. |>.trans ?_)
  · intro k hk
    by_contra! h
    exact hk (by simp [endCol,show a ≠ k from fun e ↦ h (e ▸ mem_insert ..),
      show b ≠ k from fun e ↦ h (by simp [← e])])
  · simp

/-- Adding a non-coloop to a 3-connected deletion preserves cosimplicity.
Together with simplicity of the extension this gives three-connectivity. -/
private theorem connected_of_simple_extension {N : Matroid α} {x : α} (hx : x ∈ N.E)
    (hnc : ¬ N.IsColoop x) (hs : SmallIndep N) (hc : KConnected 3 (N.delete {x}))
    (hn : 4 ≤ (N.delete {x}).E.ncard) : KConnected 3 N := by
  have hi : N.dual.Indep {x} := (Matroid.isNonloop_of_not_isLoop (M := N.dual) hx hnc).indep
  have hd : KConnected 3 (N.dual.contract {x}) := Matroid.dual_delete N {x} ▸ conn_dual.mpr hc
  have hsmall : SmallIndep N.dual := by
    intro S hS hcard
    have hu : S \ {x} ⊆ (N.dual.contract {x}).E := fun _ h ↦ ⟨hS h.1,h.2⟩
    have hI := small_indep hd hn hu ((ncard_le_ncard sdiff_subset).trans hcard)
    exact (hi.union_indep_iff_contract_indep.mpr hI).subset subset_union_right
  exact connected_one_extra hs hsmall (show (N.delete {x}).IsMinor N from ⟨∅,{x},by simp⟩) hc
    ((ncard_le_ncard (show N.E \ (N.delete {x}).E ⊆ {x} from fun _ h ↦ by_contra fun hn ↦ h.2 ⟨h.1,hn⟩)).trans (by simp))

/-- Minimality forces the exceptional vector of each proper graft over a
3-connected K₃,₃-containing deletion to have at most two nonzeros in the
specified graph coordinates. -/
private theorem MinimalMixed.graft_weight (hm : MinimalMixed M) {H : Matroid α} (hp : H.IsStrictMinor M)
    {x : α} (hx : x ∈ H.E) (hnc : ¬ H.IsColoop x) {r : ℕ} {A : Matrix (Fin r) α (ZMod 2)}
    (hA : Represents A H) (he : Ends (H.delete {x}) A) (hc : KConnected 3 (H.delete {x}))
    {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy (H.delete {x}) K) :
    (supportV (A.col x)).ncard ≤ 2 := by
  classical
  let N := H.delete {x}
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp hk
  have hsize : 4 ≤ N.E.ncard := by
    have h : (K.mapEmbedding l).E.ncard = 9 := full_card hK.1 l
    have := ncard_le_ncard hl.subset
    change _ ≤ (H.delete {x}).E.ncard
    omega
  by_contra! hbig
  have hd := represents_delete hA {x}
  change 2 < (supportV (A.col x)).ncard at hbig
  have hxz : A.col x ≠ 0 := fun hz ↦ by rw [hz] at hbig; simp [supportV] at hbig
  have hdiff {j : α} (hj : j ∈ N.E) : A.col x ≠ A.col j := by
    obtain ⟨a,b,hab⟩ := he j hj
    exact fun eq ↦ (not_le.mpr hbig) ((eq.trans hab).symm ▸ end_weight a b)
  have hni : InjOn A.col N.E := by
    intro j hj k hkk hh
    by_contra nn
    exact nn (((hd _ (pair_subset hj hkk)).mp (small_indep hc hsize (pair_subset hj hkk)
      (ncard_pair nn).le)).injOn (mem_insert ..) (by simp) hh)
  have hinj : InjOn A.col H.E := by
    intro j hj k hkk hh
    by_cases h : j = k
    · exact h
    by_cases e : j = x
    · subst j; exact (hdiff ⟨hkk,Ne.symm h⟩ hh).elim
    by_cases f : k = x
    · subst k; exact (hdiff ⟨hj,h⟩ hh.symm).elim
    exact hni ⟨hj,e⟩ ⟨hkk,f⟩ hh
  have hnz (j : α) (hj : j ∈ H.E) : A.col j ≠ 0 := by
    by_cases e : j = x
    · exact e ▸ hxz
    have hj' : j ∈ N.E := ⟨hj,e⟩
    exact ((hd _ (singleton_subset_iff.mpr hj')).mp (small_indep hc hsize (singleton_subset_iff.mpr hj') (by simp))).ne_zero rfl
  have hH := connected_of_simple_extension hx hnc
    (fun S hS n ↦ indep_two_columns hA hS (fun j hj ↦ hnz j (hS hj)) (hinj.mono hS) n) hc hsize
  have hDel : N.IsMinor H := ⟨∅,{x},by simp [N]⟩
  have hg := hm.graphic_of_k33 hK hp hH ((full_minor_iff hK.1).mpr ⟨l,hl.trans hDel⟩)
  rw [Matroid.isColoop_iff_forall_notMem_isCircuit hx] at hnc
  push Not at hnc
  obtain ⟨C,hC,hxC⟩ := hnc
  exact (not_le.mpr hbig) (graphic_graft_weight_le_two hA he hc hsize hg hC hxC)

/-- Choosing either edge of each series pair gives the same collection of
dual column vectors on the remaining labels. -/
private theorem series_representatives {x : α} {r s : ℕ} {ι : Type} [Fintype ι]
    {A : Matrix (Fin r) α (ZMod 2)} {B : Matrix (Fin s) α (ZMod 2)}
    (G : SeriesFamily ι (M.delete {x}) A) (c : ι → Bool) (hA : Represents A M)
    (hB : Represents B (M.delete {x}).dual) (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) :
    B.col '' ((M.delete {x}).E \ G.removed c) = B.col '' (M.delete {x}).E := by
  let N := M.delete {x}
  have pair (i : ι) (b : Bool) : B.col (G.edge i b) = B.col (G.edge i (!b)) := by
    let a := G.edge i b
    let d := G.edge i (!b)
    have hne : a ≠ d := fun hh ↦ (show b ≠ !b by cases b <;> decide) (SeriesFamily.edge_eq G hh).2
    have he : atVertex N A (G.tip i) = {a,d} := by
      rw [G.star i]
      ext j
      constructor
      · rintro ⟨t,rfl⟩; cases b <;> cases t <;> simp [a,d]
      · rintro (h|h)
        · exact ⟨b,h.symm⟩
        · exact ⟨!b,h.symm⟩
    have hns := nonspanning_row (represents_delete hA {x}) (LinearMap.proj (G.tip i))
    change (atVertex N A (G.tip i)).Nonempty → ¬ N.Spanning (N.E \ atVertex N A (G.tip i)) at hns
    rw [he] at hns
    by_contra h
    have nz (b : Bool) := series_nz hB hc hn hx (G.edge_mem i b)
    have hi := (rep_pair hB (G.edge_mem i b) (G.edge_mem i (!b)) hne (nz b) (nz (!b))).mpr h
    exact hns ⟨a,mem_insert ..⟩ (Matroid.Coindep.compl_spanning (M := N) hi)
  apply (image_mono sdiff_subset).antisymm
  rintro _ ⟨j,hj,rfl⟩
  by_cases h : j ∈ G.removed c
  · obtain ⟨i,rfl⟩ := h
    have hkeep : G.edge i (!(c i)) ∉ G.removed c := by
      rintro ⟨k,hk⟩
      obtain ⟨rfl,hk⟩ := SeriesFamily.edge_eq G hk
      cases h : c k <;> simp [h] at hk
    exact ⟨_,⟨G.edge_mem ..,hkeep⟩,(pair i (c i)).symm⟩
  · exact ⟨_,⟨hj,h⟩,rfl⟩

end GraftReduction

section SeriesReduction

open GroupOptimization.Splitter Module
open private supportV Ends endCol_left ends_symm from GroupOptimization.Matroid.TutteGraphic
open private SeriesFamily.direction SeriesFamily.direction_inj SeriesFamily.projection_coset
  SeriesFamily.matched_weight SeriesFamily.matching_of_independent SeriesFamily.span_off
  SeriesFamily.triangle_ends SeriesFamily.rename SeriesFamily.orient_pair SeriesFamily.triangle_coset
  SeriesFamily.removed_sub from GroupOptimization.Matroid.TutteGraphic

variable {r : ℕ} {x : α} {A : Matrix (Fin r) α (ZMod 2)} {K : Matroid (Fin 9)}
variable {ι : Type} [Fintype ι]

private theorem copy_size {s : ℕ} {P : Matroid (Fin s)} (hP : P.E = univ) (h : HasMinorCopy M P) :
    s ≤ M.E.ncard := by
  obtain ⟨l,hl⟩ := (full_minor_iff hP).mp h
  simpa only [full_card hP l,Fintype.card_fin] using ncard_le_ncard hl.subset

private theorem series_core_copy (G : SeriesFamily ι (M.delete {x}) A) (c : ι → Bool)
    (hm : MinimalMixed M) (hr : Regular M) (hx : x ∈ M.E) (hA : Represents A M)
    (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy (M.delete {x}) K) :
    HasMinorCopy ((M.delete {x}).contract (G.removed c)) K := by
  have hN := copy_size hK.1 hk
  have hsize : 4 ≤ M.E.ncard := (show 4 ≤ (M.delete {x}).E.ncard by omega).trans (ncard_le_ncard sdiff_subset)
  obtain ⟨s,B,hB⟩ := regular_binary (regular_dual (regular_minor hr (show (M.delete {x}).IsMinor M from ⟨∅,{x},by simp⟩)))
  have he := series_representatives G c hA hB hm.1 hsize hx
  simpa only [sdiff_sdiff_cancel_left (SeriesFamily.removed_sub G c)] using
    core_copies hK.1 (three_connected hK) (by decide) hB sdiff_subset he hk

private theorem projected_low [Nonempty ι] (G : SeriesFamily ι (M.delete {x}) A) (c : ι → Bool)
    (hm : MinimalMixed M) (hr : Regular M) (hx : x ∈ M.E) (hnc : ¬ M.IsColoop x)
    (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy (M.delete {x}) K) :
    (supportV (G.projection c (A.col x))).ncard ≤ 2 := by
  let C := G.removed c
  let H := M.contract C
  have hnot : x ∉ C := fun h ↦ (SeriesFamily.removed_sub G c h).2 rfl
  have hxe : x ∈ H.E := ⟨hx,hnot⟩
  have hcomm : H.delete {x} = (M.delete {x}).contract C := Matroid.contract_delete_comm _ (disjoint_singleton_right.mpr hnot)
  have hstrict : H.IsStrictMinor M := by
    refine Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨⟨C,∅,by simp [H]⟩,?_⟩
    intro eq
    let i := Classical.arbitrary ι
    exact (show G.edge i (c i) ∉ H.E from fun h ↦ h.2 ⟨i,rfl⟩) (eq.symm ▸ (G.edge_mem ..).1)
  apply MinimalMixed.graft_weight hm hstrict hxe (fun h ↦ hnc (Matroid.contract_isColoop_iff.mp h).1) (G.project_rep c hA) _
    (hcomm.symm ▸ (G.core c).2) hK (hcomm.symm ▸ series_core_copy G c hm hr hx hA hK hk)
  intro j hj
  obtain ⟨a,b,hab⟩ := he j ⟨hj.1.1,hj.2⟩
  exact ⟨_,_,(congrArg (G.projection c) hab).trans (foldTips_endCol ..)⟩

private theorem mixed_numbered [Nonempty ι] (G : SeriesFamily ι (M.delete {x}) A)
    (hm : MinimalMixed M) (hr : Regular M) (hx : M.IsNonloop x) (hxc : ¬ M.IsColoop x)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hz : ∀ i, A (G.tip i) x ≠ 0)
    (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy (M.delete {x}) K) :
    ∃ (H : SeriesFamily (Fin 3) (M.delete {x}) A) (p : Fin 3 ↪ Fin r), (∀ t, A (H.tip t) x ≠ 0) ∧
      ∀ t, H.foot t false = p t ∧ H.foot t true = p (t+1) := by
  classical
  have low := fun c ↦ projected_low G c hm hr hx.mem_ground hxc hA he hK hk
  have hn := copy_size hK.1 hk
  have hsz (c : ι → Bool) : 4 ≤ ((M.delete {x}).contract (G.removed c)).E.ncard := by
    have := copy_size hK.1 (series_core_copy G c hm hr hx.mem_ground hA hK hk)
    omega
  have hc : Fintype.card ι ≤ 3 := by
    let V := Submodule.span F (range (SeriesFamily.direction G))
    have hdim := coset_rank_le_weight V (G.projection (fun _ ↦ false) (A.col x)) 2 (fun w hw' ↦ by
      obtain ⟨c,hc⟩ := SeriesFamily.projection_coset G (z := A.col x) hz hw'; rw [← hc]; exact low c)
    let g (i : ι) : V := ⟨(SeriesFamily.direction G) i,Submodule.subset_span (mem_range_self _)⟩
    have hi : Function.Injective g := fun _ _ h ↦ SeriesFamily.direction_inj G (represents_delete hA {x}) (hsz _) (congrArg Subtype.val h)
    have hlt := Fintype.card_lt_of_injective_of_notMem (f := g) hi (b := 0) (by
      rintro ⟨i,hi⟩; have eq := congrFun (congrArg Subtype.val hi) (G.foot i false)
      change endCol _ _ _ = 0 at eq; rw [endCol_left (G.distinct i)] at eq; exact one_ne_zero eq)
    rw [Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hlt
    have hpow : (2 : ℕ) ^ Module.finrank F V ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hdim
    exact Nat.le_of_lt_succ (hlt.trans_le hpow)
  have hd : ¬ LinearIndependent F (SeriesFamily.direction G) := by
    intro hind; let z := A.col x
    obtain ⟨c,w,hw,hi,hzero⟩ := SeriesFamily.matching_of_independent G hind z
    have hbig := G.switched_lower hA he hm.2.1 hx hxc hz hw
    have heq := SeriesFamily.matched_weight G c (z + w) hi hzero (fun i ↦ by change z _ + w _ ≠ 0; rw [SeriesFamily.span_off G hw,add_zero]; exact hz i)
    have hwfix : G.projection c w = w := by simp [G.projection_apply,SeriesFamily.span_off G hw]
    let d (i : ι) := if c i then z (G.tip i) else 0
    let w' := ∑ i, d i • (SeriesFamily.direction G) i
    have hw' : w' ∈ span F (range (SeriesFamily.direction G)) := Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (subset_span (mem_range_self _)))
    obtain ⟨b,hb⟩ := SeriesFamily.projection_coset G (z := z) hz (Submodule.add_mem _ hw' hw)
    have hp : G.projection c (z+w) = G.projection b z := by
      rw [map_add,hwfix,G.projection_flip,hb,← add_assoc]; congr 2; dsimp only [w',d]; apply Finset.sum_congr rfl; intro i _; cases c i <;> simp
    have hlow := low b
    change 4 ≤ (supportV (z+w)).ncard at hbig; change (supportV (G.projection b z)).ncard ≤ 2 at hlow
    rw [hp] at heq; omega
  rw [← linearIndepOn_univ_iff,indep_iff_no_zero_sum] at hd; push Not at hd
  obtain ⟨S,_,hne,hS⟩ := hd
  have hinj := SeriesFamily.direction_inj G (represents_delete hA {x}) (hsz _)
  have h3 : 3 ≤ S.ncard := by
    by_contra! hl; rcases Nat.lt_or_eq_of_le (show S.ncard ≤ 2 by omega) with h|h
    · obtain ⟨i,rfl⟩ := ncard_eq_one.mp (show S.ncard = 1 by have := (ncard_pos S.toFinite).mpr hne; omega)
      have eq := congrFun (show (SeriesFamily.direction G) i = 0 by simpa [colSum] using hS) (G.foot i false)
      change endCol _ _ _ = 0 at eq; rw [endCol_left (G.distinct i)] at eq; exact one_ne_zero eq
    obtain ⟨i,j,hij,rfl⟩ := ncard_eq_two.mp h
    have heq : (SeriesFamily.direction G) i + (SeriesFamily.direction G) j = 0 := by simpa [colSum,hij] using hS
    exact hij (hinj (funext fun k ↦ (by decide : ∀ a b : F, a + b = 0 → a = b) _ _ (congrFun heq k)))
  have hle := ncard_le_ncard (subset_univ S); rw [ncard_univ,Nat.card_eq_fintype_card] at hle
  have hS' : S = univ := eq_of_subset_of_ncard_le (subset_univ S) (by rw [ncard_univ,Nat.card_eq_fintype_card]; omega)
  obtain ⟨i,j,k,hij,hik,hjk,hs⟩ := ncard_eq_three.mp (show S.ncard = 3 by omega)
  have hzero : (SeriesFamily.direction G) i + (SeriesFamily.direction G) j + (SeriesFamily.direction G) k = 0 := by simpa [hs,colSum,hij,hik,hjk,add_assoc] using hS
  replace hs := hs.symm.trans hS'
  let a := G.foot i false; let b := G.foot i true
  obtain ⟨v,hva,hvb,hpairs⟩ := SeriesFamily.triangle_ends (G.distinct i) (G.distinct j) (G.distinct k) hzero
  let p' : Fin 3 → Fin r := ![a,b,v]; have hab : a ≠ b := G.distinct i
  change v ≠ a at hva; change v ≠ b at hvb
  let p : Fin 3 ↪ Fin r := ⟨p',by intro u w; fin_cases u <;> fin_cases w <;> simp [p',hab,hva,hvb,hab.symm,Ne.symm hva,Ne.symm hvb]⟩
  have mk (j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hs : ({i,j,k} : Set _) = univ)
      (hj : ({G.foot j false,G.foot j true} : Set _) = {b,v}) (hk : ({G.foot k false,G.foot k true} : Set _) = {a,v}) :
      ∃ (H : SeriesFamily (Fin 3) (M.delete {x}) A), (∀ t, A (H.tip t) x ≠ 0) ∧ ∀ t, H.foot t false = p t ∧ H.foot t true = p (t+1) := by
    let q' : Fin 3 → ι := ![i,j,k]; let q : Fin 3 ≃ ι := Equiv.ofBijective q' ⟨by
      intro u w; fin_cases u <;> fin_cases w <;> simp [q',hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk],by
      intro u; have hu : u ∈ ({i,j,k} : Set _) := hs.symm ▸ mem_univ u
      rcases hu with eq|eq|eq; · exact ⟨0,eq.symm⟩
      · exact ⟨1,eq.symm⟩
      exact ⟨2,eq.symm⟩⟩
    have eq (t : Fin 3) : ({G.foot (q t) false,G.foot (q t) true} : Set _) = {p t,p (t+1)} := by
      fin_cases t; · rfl
      · exact hj
      exact hk.trans (pair_comm ..)
    choose s hl hr using fun t ↦ SeriesFamily.orient_pair (eq t)
    let H := SeriesFamily.rename G q s
    have eb (t : Fin 3) (b : Bool) : H.foot t b = if s t b then G.foot (q t) true else G.foot (q t) false := by
      change G.foot (q t) (s t b) = _; cases s t b <;> rfl
    exact ⟨H,fun t ↦ hz (q t),fun t ↦ ⟨(eb t false).trans (hl t),(eb t true).trans (hr t)⟩⟩
  obtain ⟨H,hz',hf⟩ := hpairs.elim (fun h ↦ mk k j hik hij hjk.symm (by rw [pair_comm k j]; exact hs) h.2 h.1)
    (fun h ↦ mk j k hij hik hjk hs h.1 h.2)
  exact ⟨H,p,hz',hf⟩

private theorem zero_projection (G : SeriesFamily (Fin 3) (M.delete {x}) A) (p : Fin 3 ↪ Fin r)
    (hf : ∀ i, G.foot i false = p i ∧ G.foot i true = p (i+1)) (hz : ∀ i, A (G.tip i) x ≠ 0)
    (hw : ∀ c, (supportV (G.projection c (A.col x))).ncard ≤ 2) :
    ∃ c, G.projection c (A.col x) = 0 := by
  let W := span F (range (SeriesFamily.direction G))
  let y := G.projection (fun _ ↦ false) (A.col x)
  have hy : y ∈ W := SeriesFamily.triangle_coset W p y (fun i ↦ by
    rw [← (hf i).1,← (hf i).2]
    exact subset_span (mem_range_self (f := SeriesFamily.direction G) i)) (fun w hw' ↦ by
      obtain ⟨c,hc⟩ := SeriesFamily.projection_coset G (z := A.col x) hz hw'
      change G.projection c (A.col x) = y+w at hc
      rw [← hc]; exact hw c)
  obtain ⟨c,hc⟩ := SeriesFamily.projection_coset G (z := A.col x) hz (W.neg_mem hy)
  exact ⟨c,hc.trans (add_neg_cancel y)⟩

private theorem copy_after_zero_projection (G : SeriesFamily ι (M.delete {x}) A) (c : ι → Bool)
    (hx : x ∈ M.E) (hA : Represents A M) (hz : G.projection c (A.col x) = 0)
    (hk : HasMinorCopy ((M.delete {x}).contract (G.removed c)) K) (hK : K.E = univ) :
    HasMinorCopy (M.contract {x}) K := by
  let C := G.removed c
  let H := M.contract C
  have hnot : x ∉ C := fun h ↦ (SeriesFamily.removed_sub G c h).2 rfl
  have hE : x ∈ H.E := ⟨hx,hnot⟩
  have hloop : H.IsLoop x := by
    by_contra hn
    have hi := (Matroid.isNonloop_of_not_isLoop hE hn).indep
    exact (((G.project_rep c hA) _ (singleton_subset_iff.mpr hE)).mp hi).ne_zero rfl hz
  have eq : (M.contract {x}).contract C = (M.delete {x}).contract C := by
    rw [Matroid.contract_comm, Matroid.contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hloop)]
    exact Matroid.contract_delete_comm M (disjoint_singleton_right.mpr hnot)
  obtain ⟨l,hl⟩ := (full_minor_iff hK).mp hk
  exact (full_minor_iff hK).mpr ⟨l,(eq.symm ▸ hl).trans (show ((M.contract {x}).contract C).IsMinor _ from ⟨C,∅,by simp⟩)⟩

end SeriesReduction

section ThreeTriangles

open Module
open private shore_dimension nonspanning_row atVertex rowSet SeriesFamily.edge_eq from GroupOptimization.Matroid.TutteGraphic
open private triple_of_dep triple_sum from GroupOptimization.Matroid.SplitterTheorem
open private small_indep conn_dual from GroupOptimization.Matroid.R10R12

/-- Three different binary triangles through a point ensure that deleting
the point preserves 3-connectivity. If neither shore spans the point,
each triangle straddles the cut. The three pairs then supply three
distinct elements of the common column space, including zero. -/
private theorem delete_three_triangles {r : ℕ} {A : Matrix (Fin r) α F} {x : α}
    (hA : Represents A M) (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E)
    (e : Fin 3 → Bool → α) (he : ∀ i b, e i b ∈ (M.delete {x}).E)
    (hin : ∀ i j b d, e i b = e j d → i = j)
    (hsum : ∀ i, A.col x = A.col (e i false) + A.col (e i true)) :
    KConnected 3 (M.delete {x}) := by
  classical
  let N := M.delete {x}
  let V (S : Set α) := span F (A.col '' S)
  have hN : Represents A N := represents_delete hA _
  have mem {j : α} {S : Set α} (h : j ∈ S) : A.col j ∈ V S := subset_span (mem_image_of_mem _ h)
  have inj : InjOn A.col M.E := by
    intro i hi j hj eq
    by_contra h
    exact h (((hA {i,j} (pair_subset hi hj)).mp (small_indep hc hn (pair_subset hi hj) (ncard_pair h).le)).injOn
      (mem_insert ..) (by simp) eq)
  intro k hk S hsep
  obtain ⟨hS,hks,hkt,hl⟩ := hsep
  let T := N.E \ S
  have hT : T ⊆ N.E := sdiff_subset
  have hnospan {U : Set α} (hu : U ⊆ N.E) (hu1 : k ≤ U.ncard) (hu2 : k ≤ (N.E \ U).ncard)
      (hcut : connectivity N U < k) : A.col x ∉ V U := by
    intro h
    have hground : insert x U ⊆ M.E := insert_subset hx (hu.trans sdiff_subset)
    have heq : M.E \ insert x U = N.E \ U := by dsimp [N]; ext; simp; tauto
    have hspan : V (insert x U) = V U := by
      apply le_antisymm (span_le.mpr ?_) (span_mono (image_mono (subset_insert ..)))
      rintro _ ⟨j,rfl|hj,rfl⟩
      · exact h
      · exact mem hj
    apply hc k hk (insert x U)
    refine ⟨hground,hu1.trans (ncard_le_ncard (subset_insert ..)),by rwa [heq],?_⟩
    rw [← shore_dimension hA hground,heq]
    change finrank F (V (insert x U) ⊓ V (N.E \ U) : Submodule F _) < k
    rw [hspan]
    exact (shore_dimension hN hu).symm ▸ hcut
  have hnotS := hnospan hS hks hkt hl
  have eqT : N.E \ T = S := sdiff_sdiff_cancel_left hS
  have hnotT := hnospan hT hkt (eqT.symm ▸ hks) (by
    simpa only [connectivity,eqT,add_comm] using hl)
  have split (i : Fin 3) : ∃ b : Bool, e i b ∈ S ∧ e i (!b) ∈ T := by
    by_cases h : e i false ∈ S
    · refine ⟨false,h,he i true,fun ht ↦ hnotS ((hsum i).symm ▸ (V S).add_mem (mem h) (mem ht))⟩
    have ht : e i false ∈ T := ⟨he _ _,h⟩
    refine ⟨true,?_,ht⟩
    by_contra h'
    exact hnotT ((hsum i).symm ▸ (V T).add_mem (mem ht) (mem (show e i true ∈ T from ⟨he _ _,h'⟩)))
  choose b hb hd using split
  let u (i : Fin 3) := A.col (e i (b i))
  let v (i : Fin 3) := A.col (e i (!(b i)))
  have hu : Function.Injective u := fun i j eq ↦ hin _ _ _ _ (inj (he ..).1 (he ..).1 eq)
  have hv (i : Fin 3) : A.col x = u i + v i := by
    cases h : b i <;> simpa [u,v,h,add_comm] using hsum i
  let W := V S ⊓ V T
  have hv' (i : Fin 3) : u 0 + u i = v 0 + v i := by
    have h := (hv 0).symm.trans (hv i)
    funext j
    exact (by decide : ∀ a b c d : F, a+b=c+d → a+c=b+d) _ _ _ _ (congrFun h j)
  let w (i : Fin 3) : W := ⟨u 0 + u i,(V S).add_mem (mem (hb 0)) (mem (hb i)),
    hv' i ▸ (V T).add_mem (mem (hd 0)) (mem (hd i))⟩
  have hw : Function.Injective w := fun i j eq ↦ hu (add_left_cancel (congrArg Subtype.val eq))
  have hcard := Fintype.card_le_of_injective w hw
  have hdim : finrank F W ≤ 1 := by
    have eq : finrank F W = connectivity N S := shore_dimension hN hS
    change connectivity N S < k at hl
    omega
  rw [Fintype.card_fin,Fintype.card_congr (Module.finBasis F W).equivFun.toEquiv,Fintype.card_fun,
    Fintype.card_fin,ZMod.card] at hcard
  have : (2 : ℕ) ^ finrank F W ≤ 2^1 := Nat.pow_le_pow_right (by decide) hdim
  omega

private theorem tip_triangle_sum {r s : ℕ} {x : α} {A : Matrix (Fin r) α F} {B : Matrix (Fin s) α F}
    (G : SeriesFamily (Fin 3) (M.delete {x}) A) (hA : Represents A M) (hB : Represents B M.dual)
    (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) (hz : ∀ i, A (G.tip i) x ≠ 0)
    (i : Fin 3) : B.col x = B.col (G.edge i false) + B.col (G.edge i true) := by
  let a := G.edge i false
  let b := G.edge i true
  have hab : a ≠ b := fun h ↦ Bool.false_ne_true (SeriesFamily.edge_eq G h).2
  have ha : a ∈ (M.delete {x}).E := G.edge_mem ..
  have hb : b ∈ (M.delete {x}).E := G.edge_mem ..
  let P : (Fin r → F) →ₗ[F] F := LinearMap.proj (G.tip i)
  have eq : rowSet M A P = {a,b,x} := by
    ext j
    constructor
    · rintro ⟨hj,hv⟩
      by_cases h : j = x
      · simp [h]
      have mem : j ∈ atVertex (M.delete {x}) A (G.tip i) := ⟨⟨hj,h⟩,hv⟩
      rw [G.star] at mem
      obtain ⟨c,rfl⟩ := mem
      cases c <;> simp [a,b]
    · rintro (rfl|rfl|h)
      · exact ⟨ha.1,(show a ∈ atVertex _ A (G.tip i) from (G.star i).symm ▸ mem_range_self false).2⟩
      · exact ⟨hb.1,(show b ∈ atVertex _ A (G.tip i) from (G.star i).symm ▸ mem_range_self true).2⟩
      · exact h ▸ ⟨hx,hz i⟩
  have hns := nonspanning_row hA P
  rw [eq] at hns
  have htri : M.dual.IsCircuit {a,b,x} := triple_of_dep (fun _ hs n ↦ small_indep (conn_dual.mpr hc) hn hs n) (insert_subset ha.1 (pair_subset hb.1 hx))
    (show ({a,b,x} : Set α).ncard = 3 by rw [ncard_insert_of_notMem (by simp [hab,ha.2]),ncard_pair hb.2])
    (fun h ↦ hns ⟨a,mem_insert ..⟩ (Matroid.Coindep.compl_spanning (M := M) h))
  exact triple_sum hB htri hab ha.2 hb.2

end ThreeTriangles

section ColoredTriangles

open private atomV Ends ends_symm connectivity_le_one_of_boundary SeriesFamily.belongs_ends
  from GroupOptimization.Matroid.TutteGraphic

private theorem end_members {r : ℕ} {a b u : Fin r} (h : endCol a b u ≠ 0) : u = a ∨ u = b := by
  by_cases hab : a = b
  · subst b; simp [endCol] at h
  exact (SeriesFamily.belongs_ends hab).mp h

omit [Fintype α] in
/-- In a graphic triangle each active vertex meets two of its three edges.
Two active vertices therefore share an edge. -/
private theorem active_triangle_common {r : ℕ} {A : Matrix (Fin r) α F} (g : Fin 3 → α)
    (h : ∑ i, A.col (g i) = 0) {u v : Fin r}
    (hu : ∃ i, A u (g i) ≠ 0) (hv : ∃ i, A v (g i) ≠ 0) :
    ∃ i, A u (g i) ≠ 0 ∧ A v (g i) ≠ 0 := by
  have parity (u : Fin r) : ∑ i, A u (g i) = 0 := by simpa [Finset.sum_apply] using congrFun h u
  exact (by decide : ∀ a b : Fin 3 → F, (∑ i, a i) = 0 → (∑ i, b i) = 0 →
    (∃ i, a i ≠ 0) → (∃ i, b i ≠ 0) → ∃ i, a i ≠ 0 ∧ b i ≠ 0)
    _ _ (parity u) (parity v) hu hv

/-- Two disjoint triangles in a graphic matroid with three-connectivity.
Suppose their six edges are precisely the nonzero edges of a two-coordinate
vertex coloring. Each monochromatic edge class attaches to the rest at at
most one vertex of either triangle, so contains at most one edge. -/
private theorem colored_graph_bound {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A M)
    (he : Ends M A) (hc : KConnected 3 M) (e : Fin 3 × Bool ↪ α) (hE : range e ⊆ M.E)
    (ht : ∀ b, ∑ i, A.col (e (i,b)) = 0) (L : (Fin r → F) →ₗ[F] F × F)
    (hs : ∀ j ∈ M.E, L (A.col j) ≠ 0 ↔ j ∈ range e) : M.E.ncard ≤ 10 := by
  classical
  let color (u : Fin r) := L (atomV u)
  have grad (a b : Fin r) : L (endCol a b) = color b - color a := map_sub L (atomV b) (atomV a)
  let active (b : Bool) (u : Fin r) := ∃ i, A u (e (i,b)) ≠ 0
  have unique (g : F × F) (b : Bool) {u v : Fin r} (hu : active b u) (hv : active b v)
      (hcu : color u = g) (hcv : color v = g) : u = v := by
    obtain ⟨i,hi,hj⟩ := active_triangle_common _ (ht b) hu hv
    obtain ⟨a,d,had⟩ := he _ (hE (mem_range_self (i,b)))
    have hneq := (hs _ (hE (mem_range_self (i,b)))).mpr (mem_range_self (i,b))
    rw [had,grad,sub_ne_zero] at hneq
    change A.col _ _ ≠ 0 at hi hj
    rw [had] at hi hj
    rcases end_members hi with rfl|rfl <;> rcases end_members hj with rfl|rfl <;> first | rfl | exact (hneq (hcv.trans hcu.symm)).elim | exact (hneq (hcu.trans hcv.symm)).elim
  obtain ⟨a₀,_,_⟩ := he _ (hE (mem_range_self (0,false)))
  have anchor (g : F × F) (b : Bool) : ∃ w, ∀ u, active b u → color u = g → u = w := by
    by_cases h : ∃ u, active b u ∧ color u = g
    · obtain ⟨w,hw,hg⟩ := h
      exact ⟨w,fun u hu h ↦ unique g b hu hw h hg⟩
    exact ⟨a₀,fun u hu hg ↦ (h ⟨u,hu,hg⟩).elim⟩
  let X (g : F × F) := {j ∈ M.E \ range e | ∀ u, A u j ≠ 0 → color u = g}
  have mono {j} (hj : j ∈ M.E \ range e) : ∃ g, j ∈ X g := by
    obtain ⟨a,b,hab⟩ := he j hj.1
    have hz : L (A.col j) = 0 := by_contra fun h ↦ hj.2 ((hs j hj.1).mp h)
    rw [hab,grad,sub_eq_zero] at hz
    refine ⟨color a,hj,fun u hv ↦ ?_⟩
    change A.col j u ≠ 0 at hv
    rw [hab] at hv
    rcases end_members hv with rfl|rfl
    · rfl
    · exact hz
  have card (g : F × F) : (X g).ncard ≤ 1 := by
    obtain ⟨u,hu⟩ := anchor g false
    obtain ⟨v,hv⟩ := anchor g true
    have hsub : X g ⊆ M.E := fun _ h ↦ h.1.1
    have hcut := connectivity_le_one_of_boundary hA he hsub u v (fun w hwu hwv ↦ by
      by_cases h : color w = g
      · right
        intro j hj
        by_contra hn
        by_cases hmark : j ∈ range e
        · obtain ⟨⟨i,b⟩,rfl⟩ := hmark
          cases b
          · exact hwu (hu w ⟨i,hn⟩ h)
          · exact hwv (hv w ⟨i,hn⟩ h)
        obtain ⟨q,hq⟩ := mono ⟨hj.1,hmark⟩
        exact hj.2 ((h.symm.trans (hq.2 w hn)).symm ▸ hq)
      left
      exact fun j hj ↦ by_contra fun hn ↦ h (hj.2 w hn))
    have hbig : range e ⊆ M.E \ X g := fun _ hj ↦ ⟨hE hj,fun h ↦ h.1.2 hj⟩
    have hcard := ncard_le_ncard hbig
    rw [ncard_range_of_injective e.injective] at hcard
    have h6 : Nat.card (Fin 3 × Bool) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    rw [h6] at hcard
    by_contra! hh
    exact hc 2 (by decide) (X g) ⟨hsub,by omega,by omega,by omega⟩
  have hcover : M.E ⊆ range e ∪ ⋃ g, X g := by
    intro j hj
    by_cases h : j ∈ range e
    · exact Or.inl h
    obtain ⟨g,hg⟩ := mono ⟨hj,h⟩
    exact Or.inr (mem_iUnion.mpr ⟨g,hg⟩)
  have hsize := (ncard_le_ncard hcover).trans (ncard_union_le ..)
  rw [ncard_range_of_injective e.injective] at hsize
  have hsum := (ncard_iUnion_le_of_fintype X).trans (Finset.sum_le_sum fun g _ ↦ card g)
  have h4 : (∑ _g : F × F, (1:ℕ)) = 4 := by decide
  have h6 : Nat.card (Fin 3 × Bool) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  omega

end ColoredTriangles

section Prism

open GroupOptimization.Splitter
open private rowSet cocircuit_row sum_disjoint end_chain ends_symm SeriesFamily.edge_eq
  sum_insert from GroupOptimization.Matroid.TutteGraphic
open private small_indep conn_dual from GroupOptimization.Matroid.R10R12
open private triple_of_dep from GroupOptimization.Matroid.SplitterTheorem

/-- In a simple matroid a nonempty cycle on at most five elements has just
one circuit part. -/
private theorem short_cycle {Q : Set α} (hs : ∀ S ⊆ M.E, S.ncard ≤ 2 → M.Indep S)
    (h : IsCycle M Q) (hq : Q.Nonempty) (hn : Q.ncard ≤ 5) : M.IsCircuit Q := by
  classical
  obtain ⟨J,hJ,hdis,eq⟩ := h
  have hne : J.Nonempty := by
    by_contra! hh
    simp [hh] at eq
    exact hq.ne_empty eq
  obtain ⟨C,hC⟩ := hne
  have sub (D) (hd : D ∈ J) : D ⊆ Q := by rw [eq]; exact subset_iUnion_of_subset D (subset_iUnion_of_subset hd Subset.rfl)
  have big (D) (hd : D ∈ J) : 3 ≤ D.ncard := by
    by_contra! h
    exact (hJ D hd).not_indep (hs D (hJ D hd).subset_ground (by omega))
  have allC (D) (hd : D ∈ J) : D = C := by
    by_contra h
    have hdj : Disjoint D C := hdis hd hC h
    have hh := ncard_le_ncard (union_subset (sub D hd) (sub C hC))
    rw [ncard_union_eq hdj] at hh
    have := big C hC
    have := big D hd
    omega
  have he : Q = C := by
    apply Subset.antisymm _ (sub C hC)
    intro j hj
    rw [eq] at hj
    obtain ⟨D,hd,hj⟩ := mem_iUnion₂.mp hj
    exact allC D hd ▸ hj
  exact he.symm ▸ hJ C hC

private theorem sum_range_embedding {ι V : Type} [Fintype ι] [AddCommMonoid V]
    (f : α → V) (e : ι ↪ α) : colSum f (range e) = ∑ i, f (e i) := by
  classical
  simp [colSum,Finset.sum_image,e.injective.injOn]

/-- Equal binary sums on the three pairs give two four-edge cocircuits.
Their row functionals color precisely the six distinguished edges. -/
private theorem pair_colors {r s : ℕ} {A : Matrix (Fin r) α F} {B : Matrix (Fin s) α F}
    (hA : Represents A M) (hB : Represents B M.dual) (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard)
    (e : Fin 3 × Bool ↪ α) (hE : range e ⊆ M.E) (d : Fin s → F)
    (hd : ∀ i, B.col (e (i,false)) + B.col (e (i,true)) = d) :
    ∃ L : (Fin r → F) →ₗ[F] F × F, ∀ j ∈ M.E, L (A.col j) ≠ 0 ↔ j ∈ range e := by
  classical
  let P (i : Fin 3) : Set α := {e (i,false), e (i,true)}
  have hp (i) : P i ⊆ M.E := pair_subset (hE (mem_range_self _)) (hE (mem_range_self _))
  have diff (i : Fin 3) : e (i,false) ≠ e (i,true) := e.injective.ne (by simp)
  have hsum (i) : colSum B.col (P i) = d := by simpa [P,colSum,diff i] using hd i
  have row (i : Fin 3) (hi : i ≠ 0) : ∃ f : (Fin r → F) →ₗ[F] F, rowSet M A f = P 0 ∪ P i := by
    have dis : Disjoint (P 0) (P i) := by
      rw [disjoint_left]
      rintro j (rfl|hj) (h|h) <;> simp_all [P,e.injective.eq_iff]
    have hcy := (binaryCycles _ B M.dual hB (P 0 ∪ P i)).mpr ⟨union_subset (hp _) (hp _),show colSum B.col _ = 0 by
      rw [sum_disjoint _ dis,hsum,hsum]
      exact funext fun j ↦ (by decide : ∀ t : F, t+t=0) _⟩
    have hq := short_cycle (fun _ hS n ↦ small_indep (conn_dual.mpr hc) hn hS n) hcy
      (show (P 0 ∪ P i).Nonempty from ⟨_,Or.inl (mem_insert ..)⟩)
      (by rw [ncard_union_eq dis,ncard_pair (diff 0),ncard_pair (diff i)]; decide)
    exact cocircuit_row hA hq
  obtain ⟨f,hf⟩ := row 1 (by decide)
  obtain ⟨g,hg⟩ := row 2 (by decide)
  refine ⟨f.prod g,fun j hj ↦ ?_⟩
  have hf' : f (A.col j) ≠ 0 ↔ j ∈ P 0 ∪ P 1 := by rw [← hf]; exact (and_iff_right hj).symm
  have hg' : g (A.col j) ≠ 0 ↔ j ∈ P 0 ∪ P 2 := by rw [← hg]; exact (and_iff_right hj).symm
  change (f (A.col j),g (A.col j)) ≠ (0,0) ↔ _
  have heq : (∃ i, j ∈ P i) ↔ j ∈ range e := by
    constructor
    · rintro ⟨i,h|h⟩
      · exact ⟨(i,false),h.symm⟩
      · exact ⟨(i,true),h.symm⟩
    · rintro ⟨⟨i,b⟩,rfl⟩
      cases b <;> exact ⟨i,by simp [P]⟩
  rw [← heq,ne_eq,Prod.mk.injEq,not_and_or,← ne_eq,← ne_eq,hf',hg']
  constructor
  · rintro ((h|h)|(h|h)) <;> exact ⟨_,h⟩
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inr hi)

private theorem contraction_triangle {r s : ℕ} {x : α} {A : Matrix (Fin r) α F} {B : Matrix (Fin s) α F}
    (hA : Represents A M) (hB : Represents B (M.contract {x})) (hx : M.IsNonloop x)
    (hc : KConnected 3 (M.contract {x})) (hn : 4 ≤ (M.contract {x}).E.ncard)
    (e : Fin 3 ↪ α) (hE : range e ⊆ (M.contract {x}).E)
    (hs : A.col x = ∑ i, A.col (e i)) : ∑ i, B.col (e i) = 0 := by
  let Q := range e
  have hnot : x ∉ Q := fun h ↦ (hE h).2 rfl
  have hQ : Q ⊆ M.E := hE.trans sdiff_subset
  have hbig : ¬ M.Indep (insert x Q) := by
    intro h
    apply (indep_iff_no_zero_sum.mp ((hA _ (insert_subset hx.mem_ground hQ)).mp h)) _ Subset.rfl (insert_nonempty ..)
    rw [sum_insert _ hnot,show colSum A.col Q = _ from sum_range_embedding A.col e,← hs]
    exact funext fun j ↦ (by decide : ∀ t : F, t+t=0) _
  have htri := triple_of_dep (fun _ h n ↦ small_indep hc hn h n) hE
    (by rw [ncard_range_of_injective e.injective]; simp)
    (fun hh ↦ hbig (by simpa [Q,union_singleton] using (hx.indep.contract_indep_iff.mp hh).2))
  rw [← sum_range_embedding B.col e]
  exact circuit_sum hB htri

end Prism

section OrdinaryDeletion

open GroupOptimization.Splitter
open private Ends supportV end_chain ends_symm SeriesFamily.edge_eq from GroupOptimization.Matroid.TutteGraphic
open private small_indep conn_dual from GroupOptimization.Matroid.R10R12
open private step_strict from GroupOptimization.Matroid.SplitterTheorem

private def prismEdge {r : ℕ} {A : Matrix (Fin r) α F} {N : Matroid α}
    (G : SeriesFamily (Fin 3) N A) (c : Fin 3 → Bool) : Fin 3 × Bool ↪ α where
  toFun t := G.edge t.1 (if t.2 then !(c t.1) else c t.1)
  inj' := by
    rintro ⟨i,b⟩ ⟨j,d⟩ he
    obtain ⟨rfl,he⟩ := SeriesFamily.edge_eq G he
    congr
    cases b <;> cases d <;> cases h : c i <;> simp_all

private theorem sums_prism {r : ℕ} {x : α} {A : Matrix (Fin r) α F}
    (G : SeriesFamily (Fin 3) (M.delete {x}) A) (p : Fin 3 ↪ Fin r)
    (hf : ∀ i, G.foot i false = p i ∧ G.foot i true = p (i+1)) (hz : ∀ i, A (G.tip i) x ≠ 0)
    (c : Fin 3 → Bool) (hc : G.projection c (A.col x) = 0) :
    ∀ b, A.col x = ∑ i, A.col (prismEdge G c (i,b)) := by
  have one (i) : A (G.tip i) x = 1 := (by decide : ∀ t : F, t ≠ 0 → t = 1) _ (hz i)
  rw [G.projection_apply] at hc
  have left := sub_eq_zero.mp hc
  simp only [col_apply,one,one_smul] at left
  have hl : A.col x = ∑ i, A.col (prismEdge G c (i,false)) := by
    change A.col x = ∑ i, A.col (G.edge i (c i))
    simpa only [G.col] using left
  have dir (i : Fin 3) : A.col (prismEdge G c (i,false)) + A.col (prismEdge G c (i,true)) =
      endCol (p i) (p (i+1)) := by
    have h := end_chain (G.foot i false) (G.tip i) (G.foot i true)
    rw [ends_symm (G.foot i false) (G.tip i), (hf i).1,(hf i).2] at h
    change A.col (G.edge i (c i)) + A.col (G.edge i (!(c i))) = _
    cases hh : c i <;> simpa [hh,G.col,(hf i).1,(hf i).2,add_comm] using h
  have hsum : (∑ i, A.col (prismEdge G c (i,false))) + (∑ i, A.col (prismEdge G c (i,true))) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [dir]
    rw [Fin.sum_univ_three]
    change endCol (p 0) (p 1) + endCol (p 1) (p 2) + endCol (p 2) (p 0) = 0
    rw [end_chain,end_chain]
    funext j; simp [endCol]
  rintro (_|_)
  · exact hl
  rw [← hl] at hsum
  exact funext fun j ↦ (by decide : ∀ a b : F, a+b=0 → a=b) _ _ (congrFun hsum j)

private theorem impossible_series {x : α} {r : ℕ} {A : Matrix (Fin r) α F} {ι : Type} [Fintype ι] [Nonempty ι]
    (G : SeriesFamily ι (M.delete {x}) A) (hm : MinimalMixed M) (hr : Regular M) (hx : M.IsNonloop x)
    (hnc : ¬ M.IsColoop x) (hA : Represents A M) (he : Ends (M.delete {x}) A) (hz : ∀ i, A (G.tip i) x ≠ 0)
    {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy (M.delete {x}) K) : False := by
  classical
  obtain ⟨T,p,hz,hf⟩ := mixed_numbered G hm hr hx hnc hA he hz hK hk
  obtain ⟨c,hc⟩ := zero_projection T p hf hz (fun c ↦ projected_low T c hm hr hx.mem_ground hnc hA he hK hk)
  let H := M.contract {x}
  let e := prismEdge T c
  have hE : range e ⊆ H.E := by rintro _ ⟨⟨i,b⟩,rfl⟩; exact T.edge_mem ..
  have hcore := series_core_copy T c hm hr hx.mem_ground hA hK hk
  have hsize := (T.core_size c).1
  simp only [Fintype.card_fin] at hsize
  have hn := copy_size hK.1 hcore
  have hbig : 12 ≤ H.E.ncard := by change 12 ≤ (M.delete {x}).E.ncard; omega
  have h4 : 4 ≤ M.E.ncard := (show 4 ≤ H.E.ncard by omega).trans (ncard_le_ncard sdiff_subset)
  have hcopy : HasMinorCopy H K := copy_after_zero_projection T c hx.mem_ground hA hc hcore hK.1
  obtain ⟨s,B,hB⟩ := regular_binary (regular_dual hr)
  have hsum := tip_triangle_sum T hA hB hm.1 h4 hx.mem_ground hz
  have hcH : KConnected 3 H := conn_dual.mp (by
    rw [Matroid.dual_contract]
    exact delete_three_triangles hB (conn_dual.mpr hm.1) h4 hx.mem_ground T.edge T.edge_mem
      (fun _ _ _ _ h ↦ (SeriesFamily.edge_eq T h).1) hsum)
  have hg := hm.graphic_of_k33 hK (step_strict ⟨x,hx.mem_ground,Or.inr rfl⟩) hcH hcopy
  obtain ⟨t,D,hD,hends⟩ := (graphic_iff_endpoint_rep H).mp hg
  have hBH : Represents B H.dual := Matroid.dual_contract M {x} ▸ represents_delete hB {x}
  obtain ⟨L,hL⟩ := pair_colors hD hBH hcH (by omega) e hE (B.col x) (fun i ↦ by
    change B.col (T.edge i (c i)) + B.col (T.edge i (!(c i))) = B.col x
    cases h : c i <;> simpa [h,add_comm] using (hsum i).symm)
  have htri (b) : ∑ i, D.col (e (i,b)) = 0 := by
    let l : Fin 3 ↪ α := ⟨fun i ↦ e (i,b),fun _ _ h ↦ (Prod.mk.inj (e.injective h)).1⟩
    exact contraction_triangle hA hD hx hcH (show 4 ≤ H.E.ncard by omega) l
      (by rintro _ ⟨i,rfl⟩; exact hE (mem_range_self (i,b))) (sums_prism T p hf hz c hc b)
  have := colored_graph_bound hD hends hcH e hE htri L hL
  omega

/-- A minimal mixed matroid has a graphic 3-connected deletion retaining a
K₃,₃ minor. In its graph coordinates the added column is even and has at
least four nonzero vertex entries. -/
theorem MinimalMixed.ordinary_graft (hm : MinimalMixed M) (hr : Regular M)
    {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) :
    ∃ (x : α) (r : ℕ) (A : Matrix (Fin r) α F), M.IsNonloop x ∧ ¬ M.IsColoop x ∧
      Represents A M ∧ Ends (M.delete {x}) A ∧ KConnected 3 (M.delete {x}) ∧
      HasMinorCopy (M.delete {x}) K ∧ Even (supportV (A.col x)).ncard ∧ 4 ≤ (supportV (A.col x)).ncard := by
  classical
  obtain ⟨l,hl⟩ := k33_minor hK hr hm.1 hm.2.1 hm.2.2.1
  have hp := Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨hl,fun eq ↦ hm.2.1 (eq ▸ graphic_model_copy hK l)⟩
  obtain ⟨x,hx,hcut,g,hg⟩ := k33_internal_deletion hK hr hm.1 l hp
  have hk := (full_minor_iff hK.1).mpr ⟨g,hg⟩
  have hb := regular_binary hr
  have hde := hm.graphic_deletion hr hK hx hcut hk
  have hsn := copy_size hK.1 hk
  have hn : 4 ≤ M.E.ncard := (show 4 ≤ (M.delete {x}).E.ncard by omega).trans (ncard_le_ncard sdiff_subset)
  have hx1 := small_indep hm.1 hn (singleton_subset_iff.mpr hx) (by simp)
  have hx2 := small_indep (conn_dual.mpr hm.1) hn (singleton_subset_iff.mpr hx) (by simp)
  obtain ⟨r,A,hA,he,hev,hbig⟩ := exists_graft_of_graphic_delete hb hm.2.1 hx1.isNonloop hx2.isNonloop.not_isLoop hde
  obtain ⟨s,B,hB⟩ := binary_dual (show Binary (M.delete {x}) from ⟨r,A,represents_delete hA {x}⟩)
  obtain ⟨J,G,hz⟩ := seriesFamily_exists hA hB hm.1 hn hx he hcut
  let _ := Fintype.ofFinite J
  cases isEmpty_or_nonempty J with
  | inl h =>
    have hc := (G.core (fun _ ↦ false)).2
    rw [Set.range_eq_empty,Matroid.contract_empty] at hc
    exact ⟨x,r,A,hx1.isNonloop,hx2.isNonloop.not_isLoop,hA,he,hc,hk,hev,hbig⟩
  | inr h => exact (impossible_series G hm hr hx1.isNonloop hx2.isNonloop.not_isLoop hA he hz hK hk).elim

end OrdinaryDeletion

section FourTerminals

open GroupOptimization.Splitter
open private small_indep conn_map conn_dual from GroupOptimization.Matroid.R10R12
open private map_comp step_strict wheel_card from GroupOptimization.Matroid.SplitterTheorem
open private Ends supportV merge_weight spanning_columns col_active other_end
  from GroupOptimization.Matroid.TutteGraphic

variable {K : Matroid (Fin 9)} {r : ℕ} {A : Matrix (Fin r) α F}

private theorem noncoloop_after_one_delete {j x : α} (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) (hj : j ∈ M.E) (hd : j ≠ x) :
    ¬ (M.delete {j}).IsColoop x := by
  have hI : (M.delete {j}).dual.Indep {x} := by
    rw [Matroid.dual_delete]
    have hi := small_indep (conn_dual.mpr hc) hn (singleton_subset_iff.mpr hj) (by simp)
    exact hi.isNonloop.contractElem_indep_iff.mpr ⟨hd,small_indep (conn_dual.mpr hc) hn (pair_subset hj hx) (ncard_pair hd).le⟩
  exact hI.isNonloop.not_isLoop

private theorem MinimalMixed.colours_of_contraction (hm : MinimalMixed M) (hA : Represents A M)
    {x j : α} (hx : x ∈ M.E) (hxc : ¬ M.IsColoop x) (hj : j ∈ M.E) (hxj : x ≠ j)
    (he : Ends (M.delete {x}) A) (hbig : 4 ≤ (supportV (A.col x)).ncard)
    {a b : Fin r} (hab : a ≠ b) (heq : A.col j = endCol a b)
    (D : Set α) (hxD : x ∉ D)
    (hsp : ((M.contract {j}).delete {x}).Spanning (((M.contract {j}).delete D).delete {x}).E)
    (hc : KConnected 3 (((M.contract {j}).delete D).delete {x}))
    (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy (((M.contract {j}).delete D).delete {x}) K) :
    (supportV (A.col x)).ncard = 4 ∧ A a x ≠ 0 ∧ A b x ≠ 0 := by
  classical
  let N := M.contract {j}; let H := N.delete D; let T := mergeVertices a b
  let B : Matrix (Fin r) α F := fun i k ↦ T (A.col k) i
  have hB : Represents B N := graft_contract_rep hA hj hab heq
  have hBH := represents_delete hB D
  have hxe : x ∈ H.E := ⟨⟨hx,hxj⟩,hxD⟩
  have hng : ¬ N.IsColoop x := fun h ↦ hxc (Matroid.contract_isColoop_iff.mp h).1
  have hNsp : N.Spanning (N.E \ {x}) := not_not.mp (mt Matroid.isColoop_iff_sdiff_not_spanning.mpr hng)
  have hs : (H.delete {x}).E ⊆ (N.delete {x}).E := fun k hk ↦ ⟨hk.1.1,hk.2⟩
  have hle : span F (B.col '' (N.E \ {x})) ≤ span F (B.col '' (H.delete {x}).E) := by
    apply span_le.mpr; rintro _ ⟨k,hk,rfl⟩
    exact (spanning_columns (represents_delete hB {x}) hs).mp hsp k hk
  have hcirc : ¬ H.IsColoop x := by
    rw [Matroid.isColoop_iff_sdiff_not_spanning,not_not]
    apply (spanning_columns hBH sdiff_subset).mpr
    intro k hk; exact hle ((spanning_columns hB sdiff_subset).mp hNsp k hk.1)
  have ends : Ends (H.delete {x}) B := by
    intro k hk; obtain ⟨u,v,hh⟩ := he k ⟨hk.1.1.1,hk.2⟩
    exact ⟨_,_,(congrArg T hh).trans (mergeVertices_endCol hab u v)⟩
  have hm' : H.IsStrictMinor M := Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨M.contract_delete_isMinor _ _,
    fun eq ↦ (show j ∉ H.E from fun h ↦ h.1.2 rfl) (eq.symm ▸ hj)⟩
  have hbound := MinimalMixed.graft_weight hm hm' hxe hcirc hBH ends hc hK hk
  have hcount := merge_weight hab (A.col x)
  change (supportV (mergeVertices a b (A.col x))).ncard ≤ 2 at hbound
  split_ifs at hcount with h
  · exact ⟨by omega,h⟩
  · omega

/-- A splitter step retaining K₃,₃ in the ordinary graph must contract
an edge joining two colored vertices. It follows that the exceptional
vector has exactly four nonzero entries, unless the matroid is R10. -/
private theorem four_or_ten (hm : MinimalMixed M) (hr : Regular M) {x : α}
    (hx : x ∈ M.E) (hnc : ¬ M.IsColoop x) (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hc : KConnected 3 (M.delete {x})) (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy (M.delete {x}) K)
    (hbig : 4 ≤ (supportV (A.col x)).ncard) :
    IsR10Copy M ∨ ∃ (j : α) (a b : Fin r), j ∈ (M.delete {x}).E ∧ a ≠ b ∧
      A.col j = endCol a b ∧ A a x ≠ 0 ∧ A b x ≠ 0 ∧ (supportV (A.col x)).ncard = 4 ∧
      KConnected 3 ((M.delete {x}).contract {j}) ∧ HasMinorCopy ((M.delete {x}).contract {j}) K := by
  let N := M.delete {x}
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp hk
  by_cases eq : K.mapEmbedding l = N
  · exact Or.inl ((graphic_or_r10_of_k33_step hK l hr hm.1 ⟨x,hx,Or.inl eq.symm⟩).resolve_left hm.2.1)
  let hN := represents_delete hA {x}
  have hs := copy_size hK.1 hk
  have hn : 4 ≤ M.E.ncard := (show 4 ≤ N.E.ncard by change 4 ≤ (M.delete {x}).E.ncard; omega).trans (ncard_le_ncard sdiff_subset)
  have h9 : (K.mapEmbedding l).E.ncard = 9 := full_card hK.1 l
  have hnw : ¬ MatroidMinors.IsWheel (K.mapEmbedding l) := by rintro ⟨t,_,hw⟩; have := wheel_card hw; omega
  obtain ⟨H,hH,step,σ,hL⟩ := splitter_last ⟨r,A,hN⟩ hc ((conn_map l).mpr (three_connected hK))
    (by omega) hnw (Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨hl,eq⟩)
  change ((K.mapEmbedding l).mapEmbedding σ.toEmbedding).IsMinor H at hL
  rw [map_comp K l σ.toEmbedding] at hL
  have hcopy := (full_minor_iff hK.1).mpr ⟨l.trans σ.toEmbedding,hL⟩
  obtain ⟨j,hj,h|h⟩ := step
  · have heq : (M.delete {j}).delete {x} = H := (Matroid.delete_comm ..).trans h
    have low := MinimalMixed.graft_weight hm (step_strict ⟨j,hj.1,Or.inl rfl⟩)
      (show x ∈ (M.delete {j}).E from ⟨hx,Ne.symm hj.2⟩) (noncoloop_after_one_delete hm.1 hn hx hj.1 hj.2)
      (represents_delete hA {j}) (fun k hk ↦ he k ⟨hk.1.1,hk.2⟩) (heq.symm ▸ hH) hK (heq.symm ▸ hcopy)
    omega
  have heq : (((M.contract {j}).delete ∅).delete {x}) = H := by
    rw [Matroid.delete_empty,Matroid.contract_delete_comm _ (disjoint_singleton_left.mpr hj.2)]; exact h
  obtain ⟨a,ha⟩ := col_active hc (by omega) hN hj
  obtain ⟨b,hab,hjcol⟩ := other_end he hj ha
  have hcol := MinimalMixed.colours_of_contraction hm hA hx hnc hj.1 (Ne.symm hj.2) he hbig hab hjcol ∅
    (notMem_empty _) (by rw [Matroid.delete_empty]; exact Matroid.ground_spanning _) (heq.symm ▸ hH) hK (heq.symm ▸ hcopy)
  exact Or.inr ⟨j,a,b,hj,hab,hjcol,hcol.2.1,hcol.2.2,hcol.1,h.symm ▸ hH,h.symm ▸ hcopy⟩

end FourTerminals

section LocalEdges

open GroupOptimization.Splitter
open private small_indep conn_dual from GroupOptimization.Matroid.R10R12
open private Ends atVertex supportV merge_weight SeriesFamily.removed_sub
  SeriesFamily.belongs_ends SeriesFamily.off SeriesFamily.edge_eq from GroupOptimization.Matroid.TutteGraphic
open private step_strict from GroupOptimization.Matroid.SplitterTheorem

variable {K : Matroid (Fin 9)} {r : ℕ} {A : Matrix (Fin r) α F} {x j : α}

/-- Simplifying an ordinary contraction with no large two-cut preserves
the K₃,₃ copy. The two endpoints of that edge must both be colored. -/
private theorem contract_colors (hm : MinimalMixed M) (hA : Represents A M) (hx : x ∈ M.E)
    (hnc : ¬ M.IsColoop x) (he : Ends (M.delete {x}) A) (hc : KConnected 3 (M.delete {x}))
    (hbig : 4 ≤ (supportV (A.col x)).ncard) (hj : j ∈ (M.delete {x}).E) {a b : Fin r} (hab : a ≠ b)
    (hjcol : A.col j = endCol a b) (hK : IsCycleMatroid k33 K)
    (hk : HasMinorCopy ((M.delete {x}).contract {j}) K) (hcut : NoLargeTwoCut ((M.delete {x}).contract {j})) :
    A a x ≠ 0 ∧ A b x ≠ 0 := by
  let N := M.delete {x}
  let R := N.contract {j}
  have hr := graft_contract_rep (represents_delete hA {x}) hj hab hjcol
  let B : Matrix (Fin r) α F := fun i k ↦ mergeVertices a b (A.col k) i
  have hB : Represents B R := hr
  have hs := copy_size hK.1 hk
  have hn : 4 ≤ N.E.ncard := (show 4 ≤ R.E.ncard by change 4 ≤ ((M.delete {x}).contract {j}).E.ncard; omega).trans (ncard_le_ncard sdiff_subset)
  have hco (Z) (hZ : Z ⊆ R.E) (h : Z.ncard ≤ 2) : R.Coindep Z := by
    change (N.contract {j}).dual.Indep Z
    rw [Matroid.dual_contract,Matroid.delete_indep_iff]
    exact ⟨small_indep (conn_dual.mpr hc) hn (hZ.trans sdiff_subset) h,(subset_sdiff.mp hZ).2⟩
  have hnz (y) (hy : y ∈ R.E) : B.col y ≠ 0 := by
    have hi := small_indep hc hn (singleton_subset_iff.mpr hj) (by simp)
    have hIy : R.Indep {y} := hi.isNonloop.contractElem_indep_iff.mpr ⟨Ne.symm hy.2,
      small_indep hc hn (pair_subset hj hy.1) (ncard_pair (Ne.symm hy.2)).le⟩
    exact ((hB _ hIy.subset_ground).mp hIy).ne_zero rfl
  obtain ⟨S,hS,hsp,_,hcols,hconn⟩ := threeConnected_simple_core hB hnz hco hcut
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp hk
  have hcopy := (full_minor_iff hK.1).mpr (minor_in_representatives hK.1 (three_connected hK) (by decide) hB hS hcols l hl)
  let D := R.E \ S
  have hxD : x ∉ D := fun h ↦ h.1.1.2 rfl
  have eq : (((M.contract {j}).delete D).delete {x}) = R.delete D := by
    rw [Matroid.delete_comm,Matroid.contract_delete_comm _ (disjoint_singleton_left.mpr hj.2)]
  have eqR : (M.contract {j}).delete {x} = R := Matroid.contract_delete_comm _ (disjoint_singleton_left.mpr hj.2)
  exact (MinimalMixed.colours_of_contraction hm hA hx hnc hj.1 (Ne.symm hj.2) he hbig hab hjcol D hxD
    (by rw [eq,eqR]; change R.Spanning (R.E \ (R.E \ S)); rwa [sdiff_sdiff_cancel_left hS]) (eq.symm ▸ hconn) hK (eq.symm ▸ hcopy)).2

/-- The low weight bound after deleting an ordinary edge and suppressing
series pairs holds for every choice of partners in the ordinary graph. -/
private theorem after_delete_low {ι : Type} [Fintype ι]
    (G : SeriesFamily ι ((M.delete {j}).delete {x}) A) (c : ι → Bool)
    (hm : MinimalMixed M) (hx : x ∈ M.E) (hj : j ∈ (M.delete {x}).E) (hA : Represents A M)
    (he : Ends (M.delete {x}) A) (hc : KConnected 3 (M.delete {x})) (hK : IsCycleMatroid k33 K)
    (hk : HasMinorCopy ((M.delete {x}).delete {j}) K) :
    (supportV (G.projection c (A.col x))).ncard ≤ 2 := by
  let H := M.delete {j}
  let N := M.delete {x}
  let R := H.delete {x}
  let C := G.removed c
  have hcomm : R = N.delete {j} := Matroid.delete_comm ..
  have hsize := copy_size hK.1 hk
  have hn : 4 ≤ N.E.ncard := (show 4 ≤ (N.delete {j}).E.ncard by change 4 ≤ ((M.delete {x}).delete {j}).E.ncard; omega).trans (ncard_le_ncard sdiff_subset)
  have hnM := hn.trans (show N.E.ncard ≤ M.E.ncard from ncard_le_ncard sdiff_subset)
  obtain ⟨s,B,hB⟩ := binary_dual (show Binary (N.delete {j}) from ⟨_,A,represents_delete (represents_delete hA {x}) {j}⟩)
  have hcopy : HasMinorCopy (R.contract C) K := by
    suffices aux : ∀ R' : Matroid α, R' = N.delete {j} → ∀ G' : SeriesFamily ι R' A,
        HasMinorCopy (R'.contract (G'.removed c)) K from aux R hcomm G
    rintro _ rfl G'
    have hrep := series_representatives G' c (represents_delete hA {x}) hB hc hn hj
    simpa only [sdiff_sdiff_cancel_left (SeriesFamily.removed_sub G' c)] using
      core_copies hK.1 (three_connected hK) (by decide) hB sdiff_subset hrep hk
  have hnot : x ∉ C := fun h ↦ (SeriesFamily.removed_sub G c h).2 rfl
  have hxe : x ∈ (H.contract C).E := ⟨⟨hx,Ne.symm hj.2⟩,hnot⟩
  have eq : (H.contract C).delete {x} = R.contract C := Matroid.contract_delete_comm H (disjoint_singleton_right.mpr hnot)
  have hstrict : (H.contract C).IsStrictMinor M :=
    (show (H.contract C).IsMinor H from ⟨C,∅,by simp⟩).trans_isStrictMinor (step_strict ⟨j,hj.1,Or.inl rfl⟩)
  apply MinimalMixed.graft_weight hm hstrict hxe
    (fun h ↦ noncoloop_after_one_delete hm.1 hnM hx hj.1 hj.2 (Matroid.contract_isColoop_iff.mp h).1)
    (G.project_rep c (represents_delete hA {j})) _ (eq.symm ▸ (G.core c).2) hK (eq.symm ▸ hcopy)
  intro k hk
  obtain ⟨a,b,hab⟩ := he k ⟨hk.1.1.1,hk.2⟩
  exact ⟨_,_,(congrArg (G.projection c) hab).trans (foldTips_endCol ..)⟩

private theorem uncoloured_neighbour (hm : MinimalMixed M) {x j : α}
    (hx : x ∈ M.E) (hc : KConnected 3 (M.delete {x})) (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hbig : 4 ≤ (supportV (A.col x)).ncard) (hj : j ∈ (M.delete {x}).E) {u v : Fin r}
    (huv : u ≠ v) (hjcol : A.col j = endCol u v) (hu : A u x = 0)
    (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy ((M.delete {x}).delete {j}) K)
    (hcut : NoLargeTwoCut ((M.delete {x}).delete {j})) :
    A v x ≠ 0 ∧ ∃ (p q : α) (a b : Fin r), p ≠ q ∧ p ≠ j ∧ q ≠ j ∧ a ≠ b ∧
      A a x ≠ 0 ∧ A b x ≠ 0 ∧ A.col p = endCol v a ∧ A.col q = endCol v b ∧
      atVertex (M.delete {x}) A v = {j,p,q} := by
  classical
  let N := M.delete {x}; let H := M.delete {j}; let R := H.delete {x}
  have hcomm : N.delete {j} = R := Matroid.delete_comm ..
  have hRsz := copy_size hK.1 hk
  have hNsize : 4 ≤ N.E.ncard := (show 4 ≤ (N.delete {j}).E.ncard by change 4 ≤ ((M.delete {x}).delete {j}).E.ncard; omega).trans (ncard_le_ncard sdiff_subset)
  have hN := represents_delete hA {x}
  obtain ⟨s,B,hB⟩ := binary_dual (show Binary (N.delete {j}) from ⟨_,A,represents_delete hN {j}⟩)
  have hfamily := seriesFamily_exists (M := N) hN hB hc hNsize hj (fun k hk ↦ he k hk.1) hcut
  rw [hcomm] at hfamily; obtain ⟨J,G,hmark⟩ := hfamily; let _ := Fintype.ofFinite J
  have hends : ∀ i, G.tip i = u ∨ G.tip i = v := by
    intro i; apply (SeriesFamily.belongs_ends huv).mp; rw [← hjcol]; exact hmark i
  have low := fun c ↦ after_delete_low G c hm hx hj hA he hc hK hk
  obtain ⟨i,hi⟩ : ∃ i, A (G.tip i) x ≠ 0 := by
    by_contra! h
    have hlow := low (fun _ ↦ false); simp [G.projection_apply,h] at hlow; omega
  have hiv : G.tip i = v := (hends i).resolve_left (fun eq ↦ hi (eq ▸ hu))
  have alone (k : J) (hk : k ≠ i) : A (G.tip k) x = 0 := by
    have hku := (hends k).resolve_right fun hv ↦ hk (G.tip.injective (hv.trans hiv.symm)); exact hku ▸ hu
  have foot (b : Bool) : A (G.foot i b) x ≠ 0 := by
    have hlow := low (fun _ ↦ b)
    have eq : G.projection (fun _ ↦ b) (A.col x) = mergeVertices (G.tip i) (G.foot i b) (A.col x) := by
      rw [G.projection_apply,Finset.sum_eq_single i]; · rfl
      · intro k _ hk; simp [alone k hk]
      · simp
    rw [eq] at hlow; have count := merge_weight (SeriesFamily.off G i i b).symm (A.col x)
    split_ifs at count with h; · exact h.2
    omega
  let p := G.edge i false; let q := G.edge i true
  have hstar : atVertex N A v = insert j (atVertex R A v) := by
    rw [← hcomm]; ext k; by_cases hk : k = j
    · subst k; have hv : A v j ≠ 0 := (hjcol ▸ (SeriesFamily.belongs_ends huv).mpr (Or.inr rfl) : A.col j v ≠ 0); simp [atVertex,show j ∈ N.E from hj,hv]
    · simp [atVertex,hk]
  refine ⟨hiv ▸ hi,p,q,_,_,fun eq ↦ Bool.false_ne_true (SeriesFamily.edge_eq G eq).2,(G.edge_mem i false).1.2,(G.edge_mem i true).1.2,G.distinct i,foot false,foot true,
    hiv ▸ G.col i false,hiv ▸ G.col i true,?_⟩
  rw [hstar,← hiv,G.star]; congr 1; ext k; constructor
  · rintro ⟨b,rfl⟩; cases b <;> simp [p,q]
  · rintro (h|h); · exact ⟨false,h.symm⟩
    exact ⟨true,h.symm⟩

end LocalEdges

section MatrixDecomposition

variable {m n : ℕ} {A : Mat ℤ m n} {P : Matroid (Fin m ⊕ Fin n)}

private def TableauRep (A : Mat ℤ m n) (P : Matroid (Fin m ⊕ Fin n)) : Prop :=
  P.E = univ ∧ Represents (standard (A.map (fun z ↦ (z : ℚ)))) P

private theorem exists_tableau (A : Mat ℤ m n) : ∃ P, TableauRep A P :=
  (exists_column_matroid _ univ).exists

private theorem TableauRep.regular (h : TableauRep A P) (htu : TotallyUnimodular A) : Regular P :=
  ⟨m, (1 : Mat ℤ m m).fromCols A, (one_fromCols_isTotallyUnimodular_iff _).mpr htu,
    cast_standard (K := ℚ) A ▸ h.2⟩

private theorem TableauRep.binary_rep (h : TableauRep A P) (htu : TotallyUnimodular A) :
    Represents (standard (A.map (fun z ↦ (z : ZMod 2)))) P := by
  rw [← cast_standard]
  apply (tuReduction _ _ ((one_fromCols_isTotallyUnimodular_iff _).mpr htu) P).mp
  rw [cast_standard]; exact h.2

private theorem blockCut_of_large_shores (h : TableauRep A P)
    (hb : Binary P) (hs : SmallIndep P) (hd : SmallIndep P.dual)
    (S : Set (Fin m ⊕ Fin n)) (h₁ : 4 ≤ S.ncard) (h₂ : 4 ≤ (P.E \ S).ncard)
    (hl : connectivity P S ≤ 2) : HasBlockCut A := by
  let Q := A.map (fun z ↦ (z : ℚ))
  obtain ⟨I,J,rfl⟩ := exists_shore S
  have hc (I : Finset (Fin m)) (J : Finset (Fin n))
      (sz : 4 ≤ (shore I J).ncard) (cut : connectivity P (shore I J) ≤ 2) :
      I.Nonempty ∧ J.Nonempty := by
    have sub : shore I J ⊆ P.E := h.1 ▸ subset_univ _
    have r := four_rank hb hs sub sz
    have d := four_rank (binary_dual hb) hd (show shore I J ⊆ P.dual.E from sub) sz
    have total := cut_rank_sum sub
    constructor
    · by_contra! he
      subst I
      have eqn := rank_dual_shore h.1 h.2 (∅ : Finset (Fin m)) J
      have hz : blockRank Q ∅ Jᶜ = 0 := by
        apply Nat.le_zero.mp
        have := (Q.submatrix (fun i : (∅ : Finset (Fin m)) ↦ i.val)
          (fun j : (Jᶜ : Finset (Fin n)) ↦ j.val)).rank_le_card_height
        simpa [blockRank] using this
      change rank P.dual _ = blockRank Q ∅ Jᶜ + _ at eqn
      rw [hz, zero_add] at eqn
      rw [shore_card, Finset.card_empty, zero_add] at total
      omega
    · by_contra! he
      subst J
      have eqn := rank_shore h.1 h.2 I (∅ : Finset (Fin n))
      have hz : blockRank Q Iᶜ ∅ = 0 := by
        apply Nat.le_zero.mp
        have := (Q.submatrix (fun i : (Iᶜ : Finset (Fin m)) ↦ i.val)
          (fun j : (∅ : Finset (Fin n)) ↦ j.val)).rank_le_card_width
        simpa [blockRank] using this
      change rank P _ = blockRank Q Iᶜ ∅ + _ at eqn
      rw [hz, zero_add] at eqn
      rw [shore_card, Finset.card_empty, add_zero] at total
      omega
  have hcomp : P.E \ shore I J = shore Iᶜ Jᶜ := by rw [h.1, ← compl_eq_univ_sdiff, shore_compl]
  have sym := (connectivityLaws P (shore I J) (h.1 ▸ subset_univ _)).1
  rw [hcomp] at h₂ sym
  obtain ⟨hi,hj⟩ := hc I J h₁ hl
  obtain ⟨hi',hj'⟩ := hc Iᶜ Jᶜ h₂ (sym ▸ hl)
  rw [connectivity_standard h.1 h.2] at hl
  exact ⟨I,J,hi,hi',hj,hj',shore_card I J ▸ h₁,shore_card Iᶜ Jᶜ ▸ h₂,
    (Nat.add_comm _ _ ▸ hl)⟩

/-- Translate the exceptional-minor theorem into the four alternatives using
the graphic and R10 standard-representation identifications. -/
private theorem tuDecomposition_of_tableaux (minorTheorem : R12MinorTheorem)
    (net : ∀ {m n} (A : Mat ℤ m n) (P : Matroid (Fin m ⊕ Fin n)), TotallyUnimodular A →
      TableauRep A P → Graphic P → IsNetworkMatrix A)
    (ten : ∀ {m n} (A : Mat ℤ m n) (P : Matroid (Fin m ⊕ Fin n)), TotallyUnimodular A →
      TableauRep A P → IsR10Copy P → IsSignedCopy A r10Block ∨ IsSignedCopy A r10AltBlock) :
    TUDecomposition := by
  intro m n A htu
  obtain ⟨P,hP⟩ := exists_tableau A
  obtain ⟨N,hN⟩ := exists_tableau A.transpose
  have hr := hP.regular htu
  have hrt := hN.regular htu.transpose
  have eqn := standard_dual hP.1 hP.2 hN.1 hN.2
  by_cases hg : Graphic P
  · exact Or.inl (Or.inl (net _ _ htu hP hg))
  by_cases hcg : Cographic P
  · apply Or.inl <| Or.inr <| net _ N htu.transpose hN ?_
    rw [← eqn]; exact (graphic_mapEmbedding_iff _ (Equiv.sumComm _ _).toEmbedding).mpr hcg
  by_cases hten : IsR10Copy P
  · exact Or.inr (Or.inl (ten A P htu hP hten))
  by_cases hdeg : HasDegenerateRow A ∨ HasDegenerateRow A.transpose
  · exact Or.inr (Or.inr (Or.inl hdeg))
  apply Or.inr <| Or.inr <| Or.inr ?_
  have hs := smallIndep_of_reduced hP.2 (fun hh ↦ hdeg (Or.inr hh))
  have hd : SmallIndep P.dual := by
    apply smallIndep_mapEquiv (Equiv.sumComm _ _)
    rw [eqn]
    exact smallIndep_of_reduced hN.2 (fun hh ↦ hdeg (Or.inl hh))
  apply Exists.elim (p := fun S ↦ S ⊆ P.E ∧ 4 ≤ S.ncard ∧ 4 ≤ (P.E \ S).ncard ∧ connectivity P S ≤ 2)
  · by_cases hc : KConnected 3 P
    · obtain ⟨R,l,hR,hm⟩ := minorTheorem _ P hr hc hg hcg hten
      obtain ⟨S,hS,h₁,h₂,_⟩ := SporadicMatroids.main.2 _ P R l hr hc hR hm
      exact ⟨S,hS.1.1,h₁,h₂,by have := hS.2; omega⟩
    · apply low_cut_of_disconnected hs hd _ hc
      have hm := rank_standard hP.1 hP.2
      have hn := rank_standard hN.1 hN.2
      have h1 : 4 ≤ m := by
        by_contra! hh; exact hg (graphic_of_regular_rank_le_three hr (by omega))
      have h2 : 4 ≤ n := by
        by_contra! hh
        have g := graphic_of_regular_rank_le_three hrt (by omega)
        rw [← eqn] at g
        exact hcg ((graphic_mapEmbedding_iff _ (Equiv.sumComm _ _).toEmbedding).mp g)
      simpa [hP.1, Nat.card_eq_fintype_card] using (show 8 ≤ m + n by omega)
  · rintro S ⟨_,h₁,h₂,hl⟩
    exact blockCut_of_large_shores hP (regular_binary hr) hs hd S h₁ h₂ hl

end MatrixDecomposition

section Coordinates

variable {r m n : ℕ} {N : Matroid (Fin m ⊕ Fin n)}

private theorem binary_mulVec_support {β : Type} [Fintype β] (A : Matrix (Fin r) β F)
    (z : β → F) : A *ᵥ z = colSum A.col (Function.support z) := by
  rw [← A.vecMul_transpose, vecMul_eq_sum]
  change ∑ j, z j • A.col j = ∑ j ∈ (Function.support z).toFinset, A.col j
  calc
    _ = ∑ j ∈ (Function.support z).toFinset, z j • A.col j := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      have hz : z j = 0 := by simpa [Function.mem_support] using hj
      simp [hz]
    _ = _ := Finset.sum_congr rfl fun j hj ↦ by
      have hz : z j ≠ 0 := by simpa using hj
      rw [(by decide : ∀ x : F, x ≠ 0 → x = 1) _ hz, one_smul]

/-- The basis columns of any other binary representation take each fundamental
column to the vector specified by that representation. -/
private theorem fundamental_coordinates {B : Mat F m n} {L : Matrix (Fin r) (Fin m) F}
    {D : Matrix (Fin r) (Fin n) F} (hE : N.E = univ)
    (hB : Represents (standard B) N) (hD : Represents (L.fromCols D) N) : L * B = D := by
  ext i j
  let z := Sum.elim (-B.col j) (Pi.single j (1 : F))
  have hz : standard B *ᵥ z = 0 := by
    simp [z, fromCols_mulVec_sumElim]
  have sub : Function.support z ⊆ N.E := hE ▸ subset_univ _
  have hz' := (binaryCycles _ _ _ hD (Function.support z)).mp
    ((binaryCycles _ _ _ hB (Function.support z)).mpr ⟨sub, (binary_mulVec_support _ z).symm.trans hz⟩)
  have hh : (L.fromCols D) *ᵥ z = 0 := (binary_mulVec_support _ z).trans hz'.2
  rw [show z = Sum.elim (-B.col j) (Pi.single j (1 : F)) from rfl,
    fromCols_mulVec_sumElim, mulVec_neg, mulVec_single_one, neg_add_eq_zero] at hh
  exact congrFun hh i

private theorem basis_cols_indep {B : Mat F m n} {L : Matrix (Fin r) (Fin m) F}
    {D : Matrix (Fin r) (Fin n) F} (hE : N.E = univ)
    (hB : Represents (standard B) N) (hD : Represents (L.fromCols D) N) :
    LinearIndependent F L.col := by
  let f := Sum.inl (β := Fin n) (α := Fin m)
  have hs : range f ⊆ N.E := hE ▸ subset_univ _
  have hb : LinearIndependent F ((standard B).col ∘ f) := by
    change LinearIndependent F (1 : Mat F m m).col
    exact linearIndependent_col_iff_isUnit.mpr isUnit_one
  exact (linearIndepOn_range_iff Sum.inl_injective _).mp <|
    (hD _ hs).mp <| (hB _ hs).mpr ((linearIndepOn_range_iff Sum.inl_injective _).mpr hb)

private theorem tu_mod_zero {I J : Type} {A : Matrix I J ℤ} (h : TotallyUnimodular A) (i j) :
    (A i j : F) = 0 ↔ A i j = 0 := by
  obtain ⟨s, hs⟩ := h.apply i j
  rw [← hs]; cases s <;> decide

end Coordinates

section Networks

open GroupOptimization.Polyhedra (Digraph pathMatrix)

variable {m n v : ℕ}

/-- Pairing a reduced incidence with a potential measures the difference
between endpoint values. The root value is subtracted on every retained row. -/
private theorem gradient (G : Digraph (m + 1) n) (w : Fin (m+1) → ℤ) (j : Fin n) :
    ((fun i ↦ w i.succ - w 0) ᵥ* G.reducedIncidence 0) j = w (G.head j) - w (G.tail j) := by
  let p (i : Fin (m+1)) := w i - w 0
  have hgrad : (p ᵥ* G.incidence) j = p (G.head j) - p (G.tail j) := by
    simp [vecMul, dotProduct, Polyhedra.Digraph.incidence, mul_sub, Finset.sum_sub_distrib, mul_ite]
  have hr : (p ᵥ* G.incidence) j = ((fun i ↦ w i.succ - w 0) ᵥ* G.reducedIncidence 0) j := by
    change (∑ i, p i * G.incidence i j) = _
    rw [Fin.sum_univ_succ]
    simp [p, vecMul, dotProduct, Polyhedra.Digraph.reducedIncidence]
  rw [← hr, hgrad]; simp [p]

private theorem equal_on_component {β : Type} {T : Digraph v m} {S : Set (Fin m)}
    {w : Fin v → β} (h : ∀ j ∈ S, w (T.tail j) = w (T.head j)) {a b : Fin v}
    (hab : T.joined S a b) : w a = w b := by
  induction hab with
  | rel a b he => obtain ⟨j, hj, rfl, rfl⟩ := he; exact h j hj
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

private theorem tree_of_unit (T : Digraph (m+1) m) (hu : IsUnit (T.reducedIncidence 0).det) :
    T.Tree := by
  let L := T.reducedIncidence 0
  have hgrad (x : Fin m → ℤ) (j : Fin m) :
      (x ᵥ* L) j = Fin.cases 0 x (T.head j) - Fin.cases 0 x (T.tail j) := by
    simpa [L] using gradient T (Fin.cases 0 x) j
  constructor
  · intro i hi
    let x := L⁻¹.row i
    have hx : x ᵥ* L = Pi.single i 1 := by
      ext j
      change (L⁻¹ * L) i j = _
      rw [Matrix.nonsing_inv_mul _ hu]
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    have he (j) (hj : j ≠ i) : (Fin.cases (motive := fun _ ↦ ℤ) 0 x) (T.tail j) =
        (Fin.cases (motive := fun _ ↦ ℤ) 0 x) (T.head j) := by
      have h := hgrad x j
      rw [hx, Pi.single_eq_of_ne hj] at h
      omega
    have heq := equal_on_component (S := {k | k ≠ i}) he hi
    have h := hgrad x i
    simp [hx, heq] at h
  · suffices hc : ∀ a, T.joined univ 0 a from fun a b ↦ .trans _ _ _ (.symm _ _ (hc a)) (hc b)
    intro a
    let w (b : Fin (m+1)) : ℤ := if T.joined univ 0 b then 0 else 1
    have hw : w 0 = 0 := if_pos (Relation.EqvGen.refl _)
    have hz : (fun i ↦ w i.succ) ᵥ* L = 0 := by
      ext j
      have he : T.joined univ (T.tail j) (T.head j) := .rel _ _ ⟨j,trivial,rfl,rfl⟩
      have hh : T.joined univ 0 (T.head j) ↔ T.joined univ 0 (T.tail j) :=
        ⟨fun h ↦ .trans _ _ _ h (.symm _ _ he),fun h ↦ .trans _ _ _ h he⟩
      simpa [hw, L, w, hh] using gradient T w j
    have hx := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det L).mpr hu)
      (hz.trans (zero_vecMul L).symm)
    have ha : w a = 0 := Fin.cases hw (fun i ↦ congrFun hx i) a
    by_contra hn
    simp [w, hn] at ha

/-- The signed path coordinates are recovered from the reduced incidence
equations on the given row labels. -/
private theorem path_of_equations (T : Digraph (m+1) m) (G : Digraph (m+1) n)
    (hT : T.Forest) (A : Mat ℤ m n) (hA : T.reducedIncidence 0 * A = G.reducedIncidence 0) :
    A = pathMatrix T G := by
  ext i j
  let S := {k | k ≠ i}
  let w (a : Fin (m+1)) : ℤ := if T.joined S (T.head i) a then 1 else 0
  let x (k : Fin m) := w k.succ - w 0
  have hw : x ᵥ* T.reducedIncidence 0 = Pi.single i 1 := by
    ext k
    rw [show (x ᵥ* T.reducedIncidence 0) k = _ from gradient T w k]
    by_cases hk : k = i
    · subst k
      have hno : ¬ T.joined S (T.head i) (T.tail i) := fun h ↦ hT i (.symm _ _ h)
      have hr : T.joined S (T.head i) (T.head i) := .refl _
      simp [w, hno, hr]
    · have he : T.joined S (T.tail k) (T.head k) := .rel _ _ ⟨k,hk,rfl,rfl⟩
      have hh : T.joined S (T.head i) (T.tail k) ↔ T.joined S (T.head i) (T.head k) :=
        ⟨fun h ↦ .trans _ _ _ h he,fun h ↦ .trans _ _ _ h (.symm _ _ he)⟩
      simp [w, hh, Pi.single_eq_of_ne hk]
  have hg := gradient G w j
  change (x ᵥ* G.reducedIncidence 0) j = _ at hg
  rw [← hA, ← vecMul_vecMul, hw, single_one_vecMul] at hg
  exact hg

private def orient (G : Digraph v n) (s : Fin n → ℤˣ) : Digraph v n :=
  ⟨fun j ↦ if (s j : ℤ) = 1 then G.tail j else G.head j,
   fun j ↦ if (s j : ℤ) = 1 then G.head j else G.tail j⟩

private theorem orient_reduced (G : Digraph (m+1) n) (s : Fin n → ℤˣ) :
    (orient G s).reducedIncidence 0 = G.reducedIncidence 0 * diagonal (fun j ↦ (s j : ℤ)) := by
  ext i j
  rw [mul_diagonal]
  rcases Int.isUnit_iff.mp (s j).isUnit with h | h
  · have hu : s j = 1 := Units.ext h
    simp [Polyhedra.Digraph.reducedIncidence, Polyhedra.Digraph.incidence, orient, hu]
  · have hu : s j ≠ 1 := fun hh ↦ by simp [hh] at h
    simp [Polyhedra.Digraph.reducedIncidence, Polyhedra.Digraph.incidence, orient, hu, h]

private theorem network_of_signed_chart (T : Digraph (m+1) m) (G : Digraph (m+1) n)
    (hu : IsUnit (T.reducedIncidence 0).det) (A C : Mat ℤ m n)
    (heq : T.reducedIncidence 0 * C = G.reducedIncidence 0)
    (s : Fin m → ℤˣ) (t : Fin n → ℤˣ) (h : ∀ i j, A i j = (s i : ℤ) * C i j * (t j : ℤ)) :
    IsNetworkMatrix A := by
  let S := diagonal (fun i ↦ (s i : ℤ))
  let D := diagonal (fun j ↦ (t j : ℤ))
  have hSS : S * S = 1 := by
    rw [show S * S = _ from diagonal_mul_diagonal .., ← diagonal_one]
    congr 1; funext i
    rcases Int.isUnit_iff.mp (s i).isUnit with hi | hi <;> simp [hi]
  have hA : A = S * C * D := by ext i j; simpa [S, D, mul_diagonal, diagonal_mul] using h i j
  have hu' : IsUnit ((orient T s).reducedIncidence 0).det := by
    rw [orient_reduced, det_mul, det_diagonal]; exact hu.mul (IsUnit.prod_iff.mpr (fun i _ ↦ (s i).isUnit))
  have ht := tree_of_unit (orient T s) hu'
  refine ⟨orient T s, orient G t, ht, path_of_equations _ _ ht.1 A ?_⟩
  rw [orient_reduced, orient_reduced, hA]
  change _ * S * (S * C * D) = _ * D
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc (T.reducedIncidence 0) S S, hSS, mul_one, heq]

/-- Contract the unused vertex rows into a single root. The retained incidence
rows, including their signs, are exactly the nonroot rows of the new graph. -/
private theorem compress_vertices (f : Fin m ↪ Fin v) :
    ∃ p : Fin v → Fin (m+1), ∀ {n : ℕ} (G : Digraph v n),
      Polyhedra.Digraph.reducedIncidence (⟨p ∘ G.tail, p ∘ G.head⟩ : Digraph (m+1) n) 0 =
        G.incidence.submatrix f id := by
  let p (a : Fin v) : Fin (m+1) := if h : ∃ i, f i = a then h.choose.succ else 0
  have hp (a i) : p a = i.succ ↔ a = f i := by
    by_cases h : ∃ i, f i = a
    · simp only [p, dite_eq_left h, Fin.succ_inj]
      exact ⟨fun he ↦ he ▸ h.choose_spec.symm,fun he ↦ f.injective (h.choose_spec.trans he)⟩
    · have ha : a ≠ f i := fun he ↦ h ⟨i,he.symm⟩
      simp [p,h,ha,Ne.symm (Fin.succ_ne_zero i)]
  refine ⟨p,fun G ↦ ?_⟩
  ext i j
  simp [Polyhedra.Digraph.reducedIncidence, Polyhedra.Digraph.incidence, hp]

private theorem tu_reduced_pair (T : Digraph (m+1) m) (G : Digraph (m+1) n) :
    TotallyUnimodular ((T.reducedIncidence 0).fromCols (G.reducedIncidence 0)) := by
  let H : Digraph (m+1) (m+n) :=
    ⟨Fin.addCases T.tail G.tail, Fin.addCases T.head G.head⟩
  have ht : TotallyUnimodular H.incidence := by
    apply (Polyhedra.ghouilaHouri _ _ _).2.mpr
    intro s
    refine ⟨s, Finset.Subset.rfl, fun j ↦ ?_⟩
    simp [Matrix.transpose_apply, Polyhedra.Digraph.incidence, Finset.sum_sub_distrib,
      Polyhedra.Ternary, Finset.sum_ite_eq]
    split_ifs <;> decide
  have he : (T.reducedIncidence 0).fromCols (G.reducedIncidence 0) =
      H.incidence.submatrix (0 : Fin (m+1)).succAbove finSumFinEquiv := by
    ext i (j | j) <;> simp [H, Polyhedra.Digraph.reducedIncidence, Polyhedra.Digraph.incidence]
  rw [he]; exact ht.submatrix _ _

private theorem network_of_graphic {m n : ℕ} (A : Mat ℤ m n) (P : Matroid (Fin m ⊕ Fin n))
    (htu : TotallyUnimodular A) (hP : TableauRep A P) (hg : Graphic P) : IsNetworkMatrix A := by
  obtain ⟨v,H,hH,hends⟩ := (graphic_iff_endpoint_rep P).mp hg
  choose a b hab using fun j ↦ hends j (hP.1 ▸ mem_univ j)
  let T₀ : Digraph v m := ⟨a ∘ Sum.inl,b ∘ Sum.inl⟩
  let G₀ : Digraph v n := ⟨a ∘ Sum.inr,b ∘ Sum.inr⟩
  let φ := Int.castRingHom F
  let B := A.map φ
  let U := T₀.incidence.map φ
  let V := G₀.incidence.map φ
  have he : U.fromCols V = H := by
    ext i (j | j) <;> symm
    · simpa [GraphicMatroids.endCol,U,T₀,φ,Polyhedra.Digraph.incidence,Matrix.col] using congrFun (hab (.inl j)) i
    · simpa [GraphicMatroids.endCol,V,G₀,φ,Polyhedra.Digraph.incidence,Matrix.col] using congrFun (hab (.inr j)) i
  have hrep := he ▸ hH
  have hs : Represents (standard B) P := hP.binary_rep htu
  obtain ⟨f,hf⟩ := (independent_iff_square U).mp (basis_cols_indep hP.1 hs hrep)
  have hi : Function.Injective f := by
    intro i j h
    by_contra hij
    exact hf (det_zero_of_row_eq hij (by change U (f i) = U (f j); rw [h]))
  let e : Fin m ↪ Fin v := ⟨f,hi⟩
  obtain ⟨p,hp⟩ := compress_vertices e
  let T : Digraph (m+1) m := ⟨p ∘ T₀.tail,p ∘ T₀.head⟩
  let G : Digraph (m+1) n := ⟨p ∘ G₀.tail,p ∘ G₀.head⟩
  let L := T.reducedIncidence 0
  let N := G.reducedIncidence 0
  have hL : L = T₀.incidence.submatrix f id := hp T₀
  have hN : N = G₀.incidence.submatrix f id := hp G₀
  have hh : (L.map φ).det ≠ 0 := by rw [hL]; exact hf
  have hl : L.map φ * B = N.map φ := by
    rw [hL,hN]
    exact congrArg (fun W : Mat F v n ↦ W.submatrix f id) (fundamental_coordinates hP.1 hs hrep)
  have ht : TotallyUnimodular (L.fromCols N) := tu_reduced_pair T G
  have hltu : TotallyUnimodular L := ht.submatrix id Sum.inl
  obtain ⟨s,hsg⟩ := (isTotallyUnimodular_iff L).mp hltu m id id
  have hz : φ L.det ≠ 0 := by rw [φ.map_det]; exact hh
  change (s : ℤ) = L.det at hsg
  have hu : IsUnit L.det := by
    rw [← hsg] at hz ⊢
    cases s <;> first | decide | exact (hz rfl).elim
  let C := L⁻¹ * N
  have hC := Polyhedra.tu_basis_coordinates L N ht hu
  have heq : L * C = N := Matrix.mul_nonsing_inv_cancel_left L N hu
  have hφ : C.map φ = B := by
    have hmul := congrArg (fun W : Mat ℤ m n ↦ W.map φ) heq
    rw [Matrix.map_mul, ← hl] at hmul
    have h := congrArg (fun W : Mat F m n ↦ (L.map φ)⁻¹ * W) hmul
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh),
      Matrix.one_mul] using h
  obtain ⟨s,t,hst⟩ := Polyhedra.uniqueSigning m n C A hC htu (fun i j ↦ by
    rw [← tu_mod_zero hC i j, ← tu_mod_zero htu i j]
    exact iff_of_eq (congrArg (fun x : F ↦ x = 0) (congrFun (congrFun hφ i) j)))
  exact network_of_signed_chart T G hu A C heq s t hst

end Networks

section ExceptionalTableaux

private def tenMatrix : Mat F 5 10 := (tableau r10Block).map (fun z ↦ (z : F))
private def tenForm (alt : Bool) : Mat ℤ 5 5 := if alt then r10AltBlock else r10Block

private def maskSet (k : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter fun j ↦ k.testBit j.val

/-- A zero entry marks a set of the wrong cardinality. An entry below 1024
gives a nonempty subset with column sum zero. All other entries encode the
exceptional display and an ordering of all ten labels, least significant digit first. -/
private def basisCertificates : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 19753087444, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19529707427,
  0, 0, 0, 0, 0, 0, 0, 51, 0, 0, 0, 51,
  0, 13783505633, 1375909486, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 71, 0, 0, 0, 0,
  0, 0, 0, 71, 0, 0, 0, 15905727845, 0, 3179525884, 11741929649, 0,
  0, 0, 0, 0, 0, 0, 0, 71, 0, 0, 0, 15788528044,
  0, 16835871437, 19681472266, 0, 0, 0, 0, 51, 0, 116, 116, 0,
  0, 2575892284, 5781493655, 0, 116, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142,
  0, 0, 0, 0, 0, 0, 0, 16731895427, 0, 0, 0, 11653884484,
  0, 3793145831, 142, 0, 0, 0, 0, 0, 0, 0, 0, 17872915444,
  0, 0, 0, 12589747324, 0, 18336905639, 142, 0, 0, 0, 0, 51,
  0, 19236745835, 7921746106, 0, 0, 16392551885, 16185350087, 0, 19362151889, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 71, 0, 0, 0, 201,
  0, 201, 142, 0, 0, 0, 0, 7970535844, 0, 19027749437, 17900750266, 0,
  0, 201, 18057093659, 0, 11803694488, 0, 0, 0, 0, 0, 0, 7685936045,
  0, 17882751544, 18807752249, 0, 0, 201, 1784954051, 0, 2169948328, 0, 0, 0,
  0, 7843753924, 18416754053, 0, 116, 0, 0, 0, 18560350097, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 9539167229, 0, 0, 0, 0,
  0, 0, 0, 18751257844, 0, 0, 0, 5519277233, 0, 284, 284, 0,
  0, 0, 0, 0, 0, 0, 0, 15928717445, 0, 0, 0, 13894567235,
  0, 12994307441, 12958117451, 0, 0, 0, 0, 51, 0, 18723565924, 7215966053, 0,
  0, 15258317704, 19254108706, 0, 284, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 71, 0, 0, 0, 11854877237, 0, 15098328664, 19094137666, 0,
  0, 0, 0, 19504737827, 0, 7039570229, 14701969546, 0, 0, 10594337831, 10558127861, 0,
  284, 0, 0, 0, 0, 0, 0, 14784918244, 0, 14683972264, 6819571457, 0,
  0, 360, 360, 0, 360, 0, 0, 0, 0, 6435973835, 18641574106, 0,
  116, 0, 0, 0, 360, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 10873975264, 0, 0, 0, 8531963639,
  0, 18833165764, 142, 0, 0, 0, 0, 402, 0, 2791349441, 402, 0,
  0, 10259357884, 402, 0, 284, 0, 0, 0, 0, 0, 0, 417,
  0, 417, 1869371459, 0, 0, 417, 8138558086, 0, 18128352688, 0, 0, 0,
  0, 417, 402, 0, 18027316708, 0, 0, 0, 253915901, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 10984757344, 0, 10638976265, 9807158267, 0,
  0, 201, 19004973766, 0, 10029974471, 0, 0, 0, 0, 3870570239, 402, 0,
  3906176273, 0, 0, 0, 4381170550, 0, 0, 0, 0, 0, 0, 0,
  0, 417, 788552261, 0, 698358275, 0, 0, 0, 360, 0, 0, 0,
  0, 0, 0, 0, 2065958152, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9153787264,
  0, 0, 0, 0, 0, 0, 0, 7731499445, 0, 0, 0, 537,
  0, 537, 1751389451, 0, 0, 0, 0, 0, 0, 0, 0, 17469260044,
  0, 0, 0, 554, 0, 3569271443, 554, 0, 0, 0, 0, 51,
  0, 17522786104, 15207785855, 0, 0, 537, 554, 0, 14217319708, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 71, 0, 0, 0, 5709524884,
  0, 9437188265, 17140939667, 0, 0, 0, 0, 7565100244, 0, 7503790264, 15016789457, 0,
  0, 537, 14116529663, 0, 14170339673, 0, 0, 0, 0, 0, 0, 16685540027,
  0, 14836792229, 7481791546, 0, 0, 3748592231, 554, 0, 3694188275, 0, 0, 0,
  0, 14427794033, 17440793926, 0, 116, 0, 0, 0, 1456390330, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10736995229,
  0, 0, 0, 10529784431, 0, 17032986484, 142, 0, 0, 0, 0, 13706595233,
  0, 13166295443, 13076099459, 0, 0, 537, 17210550886, 0, 11216359888, 0, 0, 0,
  0, 0, 0, 4697359235, 0, 676, 676, 0, 0, 16429352884, 554, 0,
  676, 0, 0, 0, 0, 16526316904, 6536120506, 0, 676, 0, 0, 0,
  5203715903, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9647159237,
  0, 6916336864, 16906140466, 0, 0, 201, 16805194486, 0, 8031793679, 0, 0, 0,
  0, 720, 720, 0, 720, 0, 0, 0, 720, 0, 0, 0,
  0, 0, 0, 0, 0, 8566340039, 8476136063, 0, 676, 0, 0, 0,
  843736930, 0, 0, 0, 0, 0, 0, 0, 720, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 773, 0, 0, 0, 13085563643,
  0, 773, 12095197486, 0, 0, 0, 0, 5350797304, 0, 773, 753185861, 0,
  0, 537, 10055387986, 0, 284, 0, 0, 0, 0, 0, 0, 5269579324,
  0, 773, 1472966063, 0, 0, 8334588184, 554, 0, 14328191788, 0, 0, 0,
  0, 5427398105, 12614580107, 0, 1526380109, 0, 0, 0, 3241592711, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 834, 0, 773, 834, 0,
  0, 4314998284, 834, 0, 3081593681, 0, 0, 0, 0, 3465173843, 834, 0,
  350780308, 0, 0, 0, 10340574910, 0, 0, 0, 0, 0, 0, 0,
  0, 2744994041, 834, 0, 269598328, 0, 0, 0, 360, 0, 0, 0,
  0, 0, 0, 0, 2654198117, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12904784441,
  0, 773, 12106979566, 0, 0, 5128398485, 12850198487, 0, 1029380489, 0, 0, 0,
  0, 7230590584, 402, 0, 11226195988, 0, 0, 0, 12241196693, 0, 0, 0,
  0, 0, 0, 0, 0, 417, 6409392586, 0, 676, 0, 0, 0,
  4122996695, 0, 0, 0, 0, 0, 0, 0, 4032792719, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 4287180364, 834, 0, 2900774483, 0, 0, 0, 2810580497, 0, 0, 0,
  0, 0, 0, 0, 720, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 6284174974, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0]

private def tenLabel (code : ℕ) (j : Fin 10) : Fin 10 :=
  ⟨((code - 1024) / 2 / 10^j.val) % 10, Nat.mod_lt _ (by decide)⟩

private def basesCertifies (k : Fin 1024) : Bool :=
  let c := basisCertificates[k.val]!
  if c = 0 then decide ((maskSet k).card ≠ 5)
  else if c < 1024 then decide (maskSet c ⊆ maskSet k ∧ (maskSet c).Nonempty ∧
    ∀ i : Fin 5, (∑ j ∈ maskSet c, tenMatrix i j) = 0)
  else
    let p := tenLabel c
    let u := p ∘ (Fin.castAdd 5 : Fin 5 → Fin 10)
    let v := p ∘ (Fin.natAdd 5 : Fin 5 → Fin 10)
    let D := (tenForm (c.testBit 0)).map (fun z ↦ (z : F))
    decide ((∀ a b, p a = p b → a = b) ∧ (∀ i, u i ∈ maskSet k) ∧
      ∀ i j, (tenMatrix.submatrix id u * D) i j = tenMatrix i (v j))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem bases_certified : ∀ k : Fin 1024, basesCertifies k = true := by decide

private theorem encode_bits {n : ℕ} (f : Fin n → Bool) :
    ∃ k : Fin (2^n), ∀ j, k.val.testBit j.val = f j := by
  induction n with
  | zero => exact ⟨0,fun j ↦ j.elim0⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (f ∘ Fin.succ)
    refine ⟨⟨Nat.bit (f 0) k.val,?_⟩,?_⟩
    · rw [Nat.bit_val, pow_succ]
      have := k.isLt
      cases f 0 <;> simp <;> omega
    · intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact Nat.testBit_bit_zero ..
      · exact (Nat.testBit_bit_succ ..).trans (hk i)

private theorem split_ranges (p : Equiv.Perm (Fin 10)) :
    range (p ∘ (Fin.natAdd 5 : Fin 5 → Fin 10)) = (range (p ∘ (Fin.castAdd 5 : Fin 5 → Fin 10)))ᶜ := by
  ext j
  obtain ⟨j,rfl⟩ := p.surjective j
  refine Fin.addCases (m := 5) (n := 5) (motive := fun j ↦ p j ∈ range (p ∘ (Fin.natAdd 5 : Fin 5 → Fin 10)) ↔
    p j ∈ (range (p ∘ (Fin.castAdd 5 : Fin 5 → Fin 10)))ᶜ) ?_ ?_ j
  · intro i
    simp [Function.comp_def,p.injective.eq_iff,Fin.ext_iff]
    omega
  · intro i
    simp [Function.comp_def,p.injective.eq_iff,Fin.ext_iff]
    omega

/-- Every five-element basis of the binary R10 has one of the two standard
forms, with the selected basis first. -/
private theorem chart_of_ten_basis (S : Set (Fin 10)) (h5 : S.ncard = 5)
    (hs : LinearIndepOn F tenMatrix.col S) :
    ∃ (a : Bool) (p : Equiv.Perm (Fin 10)),
      range (p ∘ (Fin.castAdd 5 : Fin 5 → Fin 10)) = S ∧
      tenMatrix.submatrix id (p ∘ (Fin.castAdd 5 : Fin 5 → Fin 10)) * (tenForm a).map (fun z ↦ (z : F)) =
        tenMatrix.submatrix id (p ∘ (Fin.natAdd 5 : Fin 5 → Fin 10)) := by
  obtain ⟨k,hk⟩ := encode_bits (fun i : Fin 10 ↦ decide (i ∈ S))
  have hS : (maskSet k : Set (Fin 10)) = S := by ext j; simp [maskSet,hk]
  let c := basisCertificates[k.val]!
  have h := bases_certified k
  unfold basesCertifies at h
  change (if c = 0 then _ else if c < 1024 then _ else _) = true at h
  split at h
  · have bad := of_decide_eq_true h
    exact (bad (by rwa [← hS, Set.ncard_coe_finset] at h5)).elim
  split at h
  · obtain ⟨hsub,hne,hzero⟩ := of_decide_eq_true h
    apply False.elim
    apply indep_iff_no_zero_sum.mp hs (maskSet c) (hS ▸ hsub) hne
    ext i
    simpa [colSum,Finset.sum_apply] using hzero i
  obtain ⟨hinj,hmem,heq⟩ := of_decide_eq_true h
  let p := Equiv.ofBijective (tenLabel c) ⟨@hinj, Finite.surjective_of_injective (@hinj)⟩
  refine ⟨c.testBit 0, p, ?_, Matrix.ext heq⟩
  refine eq_of_subset_of_ncard_le ?_ ?_ S.toFinite
  · rintro _ ⟨i,rfl⟩
    exact hS ▸ hmem i
  · rw [h5, ncard_range_of_injective (p.injective.comp (Fin.castAdd_injective _ _))]
    simp

private theorem reindex_range {X Y : Type} (f g : X ↪ Y) (h : range f = range g) :
    ∃ p : Equiv.Perm X, ∀ i, g (p i) = f i := by
  let a := Equiv.ofInjective f f.injective
  let b := Equiv.ofInjective g g.injective
  let e := a.trans ((Set.equivOfEq h).trans b.symm)
  refine ⟨e,fun i ↦ ?_⟩
  exact congrArg Subtype.val (b.apply_symm_apply ((Set.equivOfEq h) (a i)))

private theorem signed_ten_of_five (A : Mat ℤ 5 5) (P : Matroid (Fin 5 ⊕ Fin 5))
    (htu : TotallyUnimodular A) (hP : TableauRep A P) (R : Matroid (Fin 10))
    (e : Fin 10 ≃ Fin 5 ⊕ Fin 5) (hR : IsR10 R) (he : R.mapEquiv e = P) :
    IsSignedCopy A r10Block ∨ IsSignedCopy A r10AltBlock := by
  let b := (Function.Embedding.inl : Fin 5 ↪ Fin 5 ⊕ Fin 5).trans e.symm.toEmbedding
  let d := (Function.Embedding.inr : Fin 5 ↪ Fin 5 ⊕ Fin 5).trans e.symm.toEmbedding
  let L := tenMatrix.submatrix id b
  let N := tenMatrix.submatrix id d
  have hrep : Represents (L.fromCols N) P := by
    intro S hS
    rw [← he, Matroid.mapEquiv_indep_iff, hR.2 _ (hR.1 ▸ subset_univ _)]
    have hh : tenMatrix.col ∘ e.symm = (L.fromCols N).col := by funext j; cases j <;> rfl
    exact ⟨fun h ↦ hh ▸ h.comp_of_image e.symm.injective.injOn,
      fun h ↦ (hh.symm ▸ h).image_of_comp e.symm tenMatrix.col⟩
  let B := A.map (Int.castRingHom F)
  have hB : Represents (standard B) P := hP.binary_rep htu
  have hL := basis_cols_indep hP.1 hB hrep
  have hLB := fundamental_coordinates hP.1 hB hrep
  have hs := (linearIndepOn_range_iff b.injective tenMatrix.col).mpr hL
  obtain ⟨a,p,hb,hm⟩ := chart_of_ten_basis (range b)
    (by rw [ncard_range_of_injective b.injective]; simp) hs
  let b' := (Fin.castAddEmb 5 (n := 5)).trans p.toEmbedding
  let d' := (Fin.natAddEmb 5 (m := 5)).trans p.toEmbedding
  have hd : range d = (range b)ᶜ := by
    ext z
    obtain ⟨z,rfl⟩ := e.symm.surjective z
    cases z <;> simp [b,d,Function.Embedding.trans,Function.comp_def]
  obtain ⟨u,hu⟩ := reindex_range b b' hb.symm
  obtain ⟨v,hv⟩ := reindex_range d d' (hd.trans ((split_ranges p).trans (congrArg (fun S : Set (Fin 10) ↦ Sᶜ) hb)).symm)
  let D := (tenForm a).map (Int.castRingHom F)
  have hcoord : L * D.submatrix u v = N := by
    ext i j
    have hh := congrFun (congrFun hm i) (v j)
    change (∑ k, tenMatrix i (b' k) * D k (v j)) = tenMatrix i (d' (v j)) at hh
    change (∑ k, tenMatrix i (b k) * D (u k) (v j)) = tenMatrix i (d j)
    rw [← hv j, ← hh]
    simpa only [hu] using (Equiv.sum_comp u (fun k ↦ tenMatrix i (b' k) * D k (v j)))
  have hBR : B = D.submatrix u v :=
    (linearIndependent_col_iff_isUnit.mp hL).mul_left_cancel (hLB.trans hcoord.symm)
  have hD : TotallyUnimodular (tenForm a) := by
    have htab (B : Mat ℤ 5 5) : (tableau B).submatrix id (Fin.natAdd 5) = B := by
      ext i j
      fin_cases j <;> rfl
    cases a with
    | false => simpa only [htab, tenForm, Bool.false_eq_true, if_false] using exceptionalModels.1.submatrix id (Fin.natAdd 5)
    | true => simpa only [htab, tenForm, if_true] using exceptionalModels.2.1.submatrix id (Fin.natAdd 5)
  let Z := (tenForm a).submatrix u v
  have hz : TotallyUnimodular Z := hD.submatrix u v
  obtain ⟨s,t,hst⟩ := Polyhedra.uniqueSigning 5 5 Z A hz htu (fun i j ↦ by
    rw [← tu_mod_zero hz i j, ← tu_mod_zero htu i j]
    exact iff_of_eq (congrArg (fun x : F ↦ x = 0) (congrFun (congrFun hBR i) j).symm))
  have hal : IsSignedCopy A (tenForm a) := ⟨u,v,s,t,hst⟩
  cases a
  · exact Or.inl hal
  · exact Or.inr hal

private theorem signed_of_r10 {m n : ℕ} (A : Mat ℤ m n) (P : Matroid (Fin m ⊕ Fin n))
    (htu : TotallyUnimodular A) (hP : TableauRep A P) (h : IsR10Copy P) :
    IsSignedCopy A r10Block ∨ IsSignedCopy A r10AltBlock := by
  obtain ⟨R,l,hR,rfl⟩ := h
  have hsur : Function.Surjective l := range_eq_univ.mp (by
    simpa [Matroid.mapEmbedding_ground_eq,hR.1] using hP.1)
  have hr : rank (R.mapEmbedding l) (l '' R.E) = rank R R.E :=
    congrArg ENat.toNat (R.eRk_map l.injective.injOn (Subset.rfl (s := R.E)))
  have h₁ := rank_standard hP.1 hP.2
  rw [Matroid.mapEmbedding_ground_eq, hr, (exceptionalModels.2.2.1 _ hR).2.1] at h₁
  have h₂ := Fintype.card_of_bijective (f := l) ⟨l.injective,hsur⟩
  simp only [Fintype.card_fin, Fintype.card_sum] at h₂
  obtain rfl : m = 5 := h₁.symm
  obtain rfl : n = 5 := by omega
  exact signed_ten_of_five A _ htu hP R (Equiv.ofBijective l ⟨l.injective,hsur⟩) hR rfl

end ExceptionalTableaux

/-- Schrijver's matrix corollary follows from the exceptional-minor theorem on
the full labelled standard tableau, including when a dimension is zero. -/
theorem tuDecomposition_of_r12 (h : R12MinorTheorem) : TUDecomposition :=
  tuDecomposition_of_tableaux h network_of_graphic signed_of_r10

section SixCertificates

open GroupOptimization.Polyhedra (Mat)
open private bits encode Lift Lift.sub Cert Cert.direct Cert.dual Cert.test Cert.sound from GroupOptimization.Matroid.R10R12
open private restriction_of_display shore_basis from GroupOptimization.Matroid.TutteGraphic

/-- The quotient representation also allows a different number of target rows. -/
private theorem contracted_by {r s : ℕ} {A : Matrix (Fin r) α F}
    (hA : Represents A M) {S : Set α} (hS : S ⊆ M.E)
    (L : (Fin r → F) →ₗ[F] (Fin s → F)) (hker : LinearMap.ker L = span F (A.col '' S)) :
    Represents (fun i j ↦ L (A.col j) i) (M.contract S) := by
  obtain ⟨I,hI⟩ := M.exists_isBasis S hS
  let W := span F (A.col '' I)
  have hk : LinearMap.ker L = W := hker.trans (shore_basis hA hI).symm
  let T := W.liftQ L hk.ge
  have hi : Function.Injective T := LinearMap.ker_eq_bot.mp (W.ker_liftQ_eq_bot _ hk.ge hk.le)
  intro X hX
  rw [contract_quotient hA hI hX]
  exact (T.linearIndepOn_iff_of_injOn hi.injOn).symm

private def sixRow : Fin 10 → Fin 16 := ![0,15,5,10,3,12,1,2,4,8]
private def sixSeed (w : Fin 10) : Mat F 6 4 :=
  fun i j ↦ Fin.lastCases (bits (sixRow w) j) (threeBlock.col j) i
private def sixBlock (w : Fin 10) (v : Fin 3 → Fin 64) : Mat F 6 7 :=
  fun i k ↦ Fin.addCases (sixSeed w i) (fun j ↦ bits (v j) i) k

private inductive SixCert where
  | fano (c : Cert 6 7)
  | ten (t : Fin 13) (lin : Fin 6 → ℕ) (pick : Fin 10 → Fin 13)
  | twelve (c : RestrictionCert 6 12 13)

private def SixCert.check (B : Mat F 6 7) : SixCert → Bool
  | .fano c => Cert.test B c
  | .ten t lin pick =>
    let H := tableau B
    let Q : Mat F 5 6 := bitColumns lin
    decide (Q *ᵥ H.col t = 0 ∧ (∀ v : Fin 64, Q *ᵥ bits (n := 6) v = 0 → bits (n := 6) v = 0 ∨ bits (n := 6) v = H.col t) ∧
      (∀ j, H.col (pick j) ≠ H.col t) ∧ Q * H.submatrix id pick = tenBinary)
  | .twelve c => decide (RestrictionCert.Valid c (tableau r12Block) (tableau B))

private def HasExceptional (M : Matroid α) : Prop :=
  (∃ R : Matroid (Fin 10), IsR10 R ∧ HasMinorCopy M R) ∨
  (∃ R : Matroid (Fin 12), IsR12 R ∧ HasMinorCopy M R)

/-- A Fano witness contradicts the TU lift. An R10 witness projects along
one host column, and an R12 witness displays the twelve columns directly. -/
private theorem SixCert.sound {B : Mat F 6 7} {P : Matrix (Fin 6) α F}
    (c : SixCert) (h : c.check B = true) (ht : Lift B) (hP : Represents P M)
    (pres : ∀ i, (tableau B).col i ∈ P.col '' M.E) : HasExceptional M := by
  cases c with
  | fano c =>
    change Cert.test B c = true at h
    rw [Cert.sound ht c] at h
    contradiction
  | twelve c =>
    obtain ⟨_,hb,hf⟩ := of_decide_eq_true h
    obtain ⟨R,hR,_⟩ := exists_column_matroid (tableau r12Block) univ
    exact Or.inr ⟨R,hR,restriction_of_display hR.2 hP (bitColumns (RestrictionCert.forward c)).mulVecLin
      (inj_of_left_inverse_matrix hb) (by intro i j; exact (by decide : ∀ i j, (tableau r12Block).col i = (tableau r12Block).col j → i = j) _ _)
      (fun j _ ↦ by change (bitColumns (RestrictionCert.forward c) * tableau r12Block).col j ∈ _; rw [hf]; exact pres _)⟩
  | ten t lin pick =>
    let H := tableau B
    let Q : Mat F 5 6 := bitColumns lin
    change decide (_ ∧ _ ∧ _ ∧ Q * H.submatrix id pick = tenBinary) = true at h
    obtain ⟨htz,hk,hd,hQ⟩ := of_decide_eq_true h
    obtain ⟨y,hy,he⟩ := pres t
    have ker : LinearMap.ker Q.mulVecLin = span F (P.col '' {y}) := by
      rw [image_singleton]
      apply le_antisymm
      · intro z hz
        obtain ⟨v,rfl⟩ := encode z
        rcases hk v hz with hz | hz
        · exact hz ▸ zero_mem _
        · rw [hz,← he]; exact subset_span rfl
      · apply span_le.mpr
        rintro _ rfl
        change Q *ᵥ P.col y = 0
        exact he ▸ htz
    have hrep := contracted_by hP (singleton_subset_iff.mpr hy) Q.mulVecLin ker
    obtain ⟨R,hR,_⟩ := exists_column_matroid tenBinary univ
    obtain ⟨l,hl⟩ := (full_minor_iff hR.1).mp (restriction_of_display hR.2 hrep LinearMap.id
      Function.injective_id (by intro i j; exact (by decide : ∀ i j, tenBinary.col i = tenBinary.col j → i = j) _ _) (by
      intro i _
      obtain ⟨j,hj,hjv⟩ := pres (pick i)
      refine ⟨j,⟨hj,fun hh ↦ hd i (hjv.symm.trans ((congrArg P.col hh).trans he))⟩,?_⟩
      change Q *ᵥ P.col j = tenBinary.col i
      rw [hjv,← hQ]; rfl))
    exact Or.inl ⟨R,hR,(full_minor_iff hR.1).mpr ⟨l,hl.trans (show (M.contract {y}).IsMinor M from ⟨{y},∅,by simp⟩)⟩⟩

end SixCertificates

section SixData

open GroupOptimization.Polyhedra (Mat)
open private bits encode Cert.direct Cert.dual from GroupOptimization.Matroid.R10R12

private structure SixRecord where
  mask : ℕ
  extra : Fin 3 → Fin 64
  cert : SixCert

private def valueMask (v : Fin 64) : ℕ := 2^v.val
private def maskThree (a b c : Fin 64) : ℕ := valueMask a ||| valueMask b ||| valueMask c

private def SixRecord.check (w : Fin 10) (d : SixRecord) : Bool :=
  d.mask == maskThree (d.extra 0) (d.extra 1) (d.extra 2) &&
    d.cert.check (sixBlock w d.extra)

/- For each extra row, these are the minimal sets of additional columns
that fail to fit any of the vertex splittings. The bit mask is a search
index. Both it and the mathematical certificate are checked below. -/

private def sixRecords0 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.ten 5 ![1,2,25,4,16,0] ![0,1,3,9,4,8,6,10,7,2])⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.ten 5 ![1,2,25,4,16,0] ![0,1,3,9,4,8,6,10,7,2])⟩,
   ⟨283467841536,![33,38,38],(.fano (Cert.dual [(0,0)] ![1,4,5] ![0,5,2,1]))⟩,
   ⟨8804682956800,![33,43,43],(.fano (Cert.dual [(0,1)] ![2,4,5] ![3,5,1,0]))⟩,
   ⟨35192962023424,![33,45,45],(.fano (Cert.dual [(0,0)] ![3,4,5] ![3,5,2,0]))⟩,
   ⟨2251808403619840,![33,51,51],(.fano (Cert.dual [(0,0)] ![3,4,5] ![1,5,4,0]))⟩,
   ⟨9007207844675584,![33,53,53],(.fano (Cert.dual [(0,1)] ![2,4,5] ![2,5,4,0]))⟩,
   ⟨72057602627862528,![33,56,56],(.fano (Cert.dual [(0,0)] ![2,4,5] ![0,5,4,3]))⟩,
   ⟨154618822656,![34,37,37],(.fano (Cert.dual [(1,0)] ![1,4,5] ![3,5,2,0]))⟩,
   ⟨1116691496960,![34,40,40],(.fano (Cert.direct [(1,4)] ![0,3,5] ![1,5,2,0]))⟩,
   ⟨35201551958016,![34,45,45],(.fano (Cert.dual [(1,2)] ![3,4,5] ![4,5,2,0]))⟩,
   ⟨281492156579840,![34,48,48],(.fano (Cert.direct [(1,4)] ![0,4,5] ![3,5,0,2]))⟩,
   ⟨9007216434610176,![34,53,53],(.fano (Cert.dual [(1,0)] ![1,4,5] ![3,5,2,0]))⟩,
   ⟨72057611217797120,![34,56,56],(.fano (Cert.dual [(1,0)] ![2,4,5] ![1,5,4,3]))⟩,
   ⟨103079215104,![35,36,36],(.fano (Cert.dual [(2,1)] ![0,4,5] ![1,5,3,0]))⟩,
   ⟨2233382993920,![35,41,41],(.fano (Cert.dual [] ![0,4,5] ![1,5,3,0]))⟩,
   ⟨35218731827200,![35,45,45],(.fano (Cert.dual [] ![0,4,5] ![1,5,3,0]))⟩,
   ⟨562984313159680,![35,49,49],(.fano (Cert.dual [] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨9007233614479360,![35,53,53],(.fano (Cert.dual [] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨72057628397666304,![35,56,56],(.fano (Cert.dual [(0,0)] ![2,4,5] ![0,5,4,3]))⟩,
   ⟨1168231104512,![36,40,40],(.fano (Cert.direct [(2,4)] ![0,3,5] ![0,5,3,1]))⟩,
   ⟨8864812498944,![36,43,43],(.fano (Cert.dual [(2,3)] ![2,4,5] ![4,5,1,0]))⟩,
   ⟨281543696187392,![36,48,48],(.fano (Cert.direct [(2,4)] ![0,4,5] ![2,5,1,3]))⟩,
   ⟨2251868533161984,![36,51,51],(.fano (Cert.dual [(2,1)] ![0,4,5] ![3,5,1,0]))⟩,
   ⟨72057662757404672,![36,56,56],(.fano (Cert.dual [(2,1)] ![3,4,5] ![2,5,4,3]))⟩,
   ⟨2336462209024,![37,41,41],(.fano (Cert.dual [] ![1,4,5] ![2,5,3,0]))⟩,
   ⟨8933531975680,![37,43,43],(.fano (Cert.dual [] ![1,4,5] ![2,5,3,0]))⟩,
   ⟨563087392374784,![37,49,49],(.fano (Cert.dual [] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨2251937252638720,![37,51,51],(.fano (Cert.dual [] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨72057731476881408,![37,56,56],(.fano (Cert.dual [(0,0)] ![2,4,5] ![0,5,4,3]))⟩,
   ⟨1374389534720,![38,40,40],(.fano (Cert.dual [(3,0)] ![1,4,5] ![2,5,3,1]))⟩,
   ⟨2473901162496,![38,41,41],(.fano (Cert.dual [(0,0)] ![1,4,5] ![2,5,0,1]))⟩,
   ⟨281749854617600,![38,48,48],(.fano (Cert.dual [(4,2)] ![3,4,5] ![2,5,4,1]))⟩,
   ⟨563224831328256,![38,49,49],(.fano (Cert.dual [(0,0)] ![1,4,5] ![2,5,0,1]))⟩,
   ⟨72057868915834880,![38,56,56],(.fano (Cert.dual [(1,0)] ![2,4,5] ![1,5,4,3]))⟩,
   ⟨564049465049088,![40,49,49],(.fano (Cert.dual [(3,0)] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨2252899325313024,![40,51,51],(.fano (Cert.dual [(3,1)] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨9008298766368768,![40,53,53],(.fano (Cert.dual [(3,0)] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨283673999966208,![41,48,48],(.fano (Cert.dual [(4,2)] ![0,4,5] ![3,5,1,0]))⟩,
   ⟨2253998836940800,![41,51,51],(.fano (Cert.dual [] ![0,4,5] ![3,5,1,0]))⟩,
   ⟨9009398277996544,![41,53,53],(.fano (Cert.dual [] ![1,4,5] ![3,5,2,0]))⟩,
   ⟨290271069732864,![43,48,48],(.fano (Cert.dual [(4,3)] ![1,4,5] ![3,5,2,0]))⟩,
   ⟨571746046443520,![43,49,49],(.fano (Cert.dual [] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨9015995347763200,![43,53,53],(.fano (Cert.dual [] ![1,4,5] ![3,5,2,0]))⟩,
   ⟨316659348799488,![45,48,48],(.fano (Cert.dual [(4,2)] ![0,4,5] ![3,5,1,0]))⟩,
   ⟨598134325510144,![45,49,49],(.fano (Cert.dual [] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨2286984185774080,![45,51,51],(.fano (Cert.dual [] ![0,4,5] ![3,5,1,0]))⟩,
   ⟨60129542144,![33,34,35],(.fano (Cert.direct [] ![0,1,5] ![0,5,4,6]))⟩,
   ⟨214748364800,![33,36,37],(.fano (Cert.direct [] ![0,2,5] ![1,5,4,6]))⟩,
   ⟨3307124817920,![33,40,41],(.fano (Cert.direct [] ![0,3,5] ![0,5,4,6]))⟩,
   ⟨844433520066560,![33,48,49],(.fano (Cert.direct [] ![0,4,5] ![2,5,4,6]))⟩,
   ⟨360777252864,![34,36,38],(.fano (Cert.direct [(0,0)] ![1,2,5] ![1,5,4,6]))⟩,
   ⟨11012296146944,![34,41,43],(.fano (Cert.direct [] ![0,1,5] ![0,4,5,6]))⟩,
   ⟨2814766946975744,![34,49,51],(.fano (Cert.direct [] ![0,1,5] ![0,4,5,6]))⟩,
   ⟨446676598784,![35,37,38],(.fano (Cert.direct [] ![0,1,5] ![0,6,5,4]))⟩,
   ⟨9929964388352,![35,40,43],(.fano (Cert.direct [] ![0,3,5] ![0,5,4,6]))⟩,
   ⟨2533309150134272,![35,48,51],(.fano (Cert.direct [] ![0,4,5] ![2,5,4,6]))⟩,
   ⟨37452114821120,![36,41,45],(.fano (Cert.direct [] ![0,2,5] ![1,4,5,6]))⟩,
   ⟨9570217927639040,![36,49,53],(.fano (Cert.direct [] ![0,2,5] ![1,4,5,6]))⟩,
   ⟨36421322670080,![37,40,45],(.fano (Cert.direct [] ![0,3,5] ![0,5,4,6]))⟩,
   ⟨9288811670405120,![37,48,53],(.fano (Cert.direct [] ![0,4,5] ![2,5,4,6]))⟩,
   ⟨44255343017984,![38,43,45],(.fano (Cert.direct [] ![0,1,5] ![0,4,6,5]))⟩,
   ⟨11259273946333184,![38,51,53],(.fano (Cert.direct [] ![0,1,5] ![0,4,6,5]))⟩,
   ⟨72340168526266368,![40,48,56],(.fano (Cert.direct [(0,0)] ![3,4,5] ![2,5,4,6]))⟩,
   ⟨72622743014604800,![41,49,56],(.fano (Cert.direct [] ![0,3,5] ![0,6,5,4]))⟩,
   ⟨74318189944635392,![43,51,56],(.fano (Cert.direct [] ![0,3,5] ![0,6,5,4]))⟩,
   ⟨81099977664757760,![45,53,56],(.fano (Cert.direct [] ![0,3,5] ![0,6,5,4]))⟩]

private def sixRecords1 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2048,![11,11,11],(.fano (Cert.direct [] ![1,3,5] ![4,1,2,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨8192,![13,13,13],(.fano (Cert.direct [] ![2,3,5] ![4,0,3,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.direct [] ![1,3,5] ![4,1,2,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨524288,![19,19,19],(.fano (Cert.direct [] ![1,4,5] ![4,3,0,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨2097152,![21,21,21],(.fano (Cert.direct [] ![2,4,5] ![4,2,1,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.direct [] ![1,4,5] ![4,3,0,2]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.direct [] ![1,3,5] ![4,1,2,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.direct [] ![2,3,5] ![4,0,3,1]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.fano (Cert.direct [] ![1,3,5] ![4,1,2,0]))⟩,
   ⟨274877906944,![38,38,38],(.fano (Cert.dual [] ![0,1,4] ![0,2,1,5]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨72057594037927936,![56,56,56],(.fano (Cert.dual [] ![0,2,4] ![0,4,3,5]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.ten 0 ![0,1,2,28,8,25] ![1,2,6,4,8,9,7,10,3,5])⟩,
   ⟨520,![3,9,9],(.fano (Cert.direct [(0,0)] ![1,3,5] ![3,4,5,0]))⟩,
   ⟨131080,![3,17,17],(.fano (Cert.dual [(0,1)] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨17179869192,![3,34,34],(.fano (Cert.direct [] ![0,1,5] ![4,5,1,0]))⟩,
   ⟨68719476744,![3,36,36],(.twelve (RestrictionCert.mk ![1,36,8,16,3,32] ![1,17,34,4,8,32] ![0,11,3,4,10,5,7,9,1,2,6,8]))⟩,
   ⟨544,![5,9,9],(.fano (Cert.direct [(0,1)] ![2,3,5] ![2,4,5,1]))⟩,
   ⟨131104,![5,17,17],(.fano (Cert.dual [(0,0)] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨17179869216,![5,34,34],(.twelve (RestrictionCert.mk ![1,34,8,16,5,32] ![1,34,17,4,8,32] ![0,11,3,4,10,5,6,8,2,1,7,9]))⟩,
   ⟨68719476768,![5,36,36],(.fano (Cert.direct [] ![0,2,5] ![4,5,0,1]))⟩,
   ⟨1099511628288,![9,40,40],(.fano (Cert.direct [] ![0,3,5] ![4,5,2,0]))⟩,
   ⟨281474976711168,![9,48,48],(.twelve (RestrictionCert.mk ![1,48,2,4,9,32] ![1,4,8,17,34,32] ![0,11,1,2,10,5,8,9,3,4,6,7]))⟩,
   ⟨1099511758848,![17,40,40],(.twelve (RestrictionCert.mk ![1,40,2,4,17,32] ![1,4,8,34,17,32] ![0,11,1,2,10,5,6,7,4,3,8,9]))⟩,
   ⟨281474976841728,![17,48,48],(.fano (Cert.direct [] ![0,4,5] ![4,5,0,2]))⟩,
   ⟨1116691496960,![34,40,40],(.fano (Cert.direct [(0,0)] ![1,3,5] ![3,5,4,0]))⟩,
   ⟨281492156579840,![34,48,48],(.fano (Cert.dual [(5,1)] ![2,4,5] ![1,0,4,2]))⟩,
   ⟨1168231104512,![36,40,40],(.fano (Cert.direct [(0,1)] ![2,3,5] ![2,5,4,1]))⟩,
   ⟨281543696187392,![36,48,48],(.fano (Cert.dual [(5,0)] ![3,4,5] ![2,0,4,1]))⟩]

private def sixRecords2 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![0,2,4] ![5,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.fano (Cert.dual [] ![0,2,4] ![5,4,3,0]))⟩,
   ⟨137438953472,![37,37,37],(.fano (Cert.dual [] ![0,1,4] ![3,2,5,0]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1099511627776,![40,40,40],(.fano (Cert.direct [] ![0,3,5] ![1,4,2,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨35184372088832,![45,45,45],(.fano (Cert.dual [] ![2,3,4] ![4,2,5,0]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨281474976710656,![48,48,48],(.fano (Cert.direct [] ![0,4,5] ![3,4,0,2]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨9007199254740992,![53,53,53],(.fano (Cert.dual [] ![0,1,4] ![3,2,5,0]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨72057594037927936,![56,56,56],(.fano (Cert.direct [] ![0,3,5] ![1,4,2,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.ten 1 ![1,0,2,4,16,25] ![0,2,3,8,4,9,7,10,6,5])⟩,
   ⟨8589934600,![3,33,33],(.fano (Cert.direct [(0,0)] ![1,3,5] ![5,4,1,0]))⟩,
   ⟨68719476744,![3,36,36],(.twelve (RestrictionCert.mk ![1,4,8,16,3,32] ![1,17,2,4,8,32] ![0,2,3,4,10,5,7,9,1,11,6,8]))⟩,
   ⟨2199023255560,![3,41,41],(.fano (Cert.direct [(0,2)] ![1,4,5] ![5,4,3,1]))⟩,
   ⟨562949953421320,![3,49,49],(.fano (Cert.direct [(0,0)] ![1,3,5] ![5,4,1,0]))⟩,
   ⟨8589934656,![6,33,33],(.twelve (RestrictionCert.mk ![1,4,8,16,33,2] ![1,32,2,4,8,17] ![0,2,3,4,11,1,7,9,5,10,6,8]))⟩,
   ⟨68719476800,![6,36,36],(.fano (Cert.direct [(0,0)] ![1,2,5] ![4,5,0,1]))⟩,
   ⟨2199023255616,![6,41,41],(.fano (Cert.direct [(2,1)] ![1,3,5] ![4,5,2,0]))⟩,
   ⟨562949953421376,![6,49,49],(.fano (Cert.dual [(1,0)] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨8589936640,![11,33,33],(.fano (Cert.direct [(0,2)] ![1,4,5] ![5,4,3,1]))⟩,
   ⟨68719478784,![11,36,36],(.fano (Cert.direct [(2,1)] ![1,3,5] ![4,5,2,0]))⟩,
   ⟨2199023257600,![11,41,41],(.fano (Cert.direct [] ![1,3,5] ![4,5,2,0]))⟩,
   ⟨562949953423360,![11,49,49],(.twelve (RestrictionCert.mk ![2,11,1,4,49,32] ![4,1,8,7,52,32] ![1,10,0,2,11,5,3,7,8,6,4,9]))⟩,
   ⟨8590458880,![19,33,33],(.fano (Cert.direct [(0,0)] ![1,3,5] ![5,4,1,0]))⟩,
   ⟨68720001024,![19,36,36],(.fano (Cert.dual [(5,0)] ![3,4,5] ![4,1,2,0]))⟩,
   ⟨2199023779840,![19,41,41],(.twelve (RestrictionCert.mk ![2,19,1,4,41,32] ![4,1,8,52,7,32] ![1,10,0,2,11,5,4,9,6,8,3,7]))⟩,
   ⟨562949953945600,![19,49,49],(.fano (Cert.direct [] ![1,4,5] ![4,5,0,2]))⟩]

private def sixRecords3 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.fano (Cert.dual [] ![1,3,4] ![5,4,3,0]))⟩,
   ⟨34359738368,![35,35,35],(.fano (Cert.dual [] ![0,1,4] ![3,5,1,0]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1099511627776,![40,40,40],(.fano (Cert.direct [] ![0,3,5] ![0,4,3,1]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨8796093022208,![43,43,43],(.fano (Cert.dual [] ![2,3,4] ![4,5,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨281474976710656,![48,48,48],(.fano (Cert.direct [] ![0,4,5] ![2,4,1,3]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨2251799813685248,![51,51,51],(.fano (Cert.dual [] ![0,1,4] ![3,5,1,0]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨72057594037927936,![56,56,56],(.fano (Cert.direct [] ![0,3,5] ![0,4,3,1]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.ten 2 ![1,2,0,4,16,25] ![0,1,3,9,4,8,6,10,7,5])⟩,
   ⟨8589934624,![5,33,33],(.fano (Cert.direct [(0,0)] ![2,3,5] ![4,5,1,3]))⟩,
   ⟨17179869216,![5,34,34],(.twelve (RestrictionCert.mk ![1,2,8,16,5,32] ![1,2,17,4,8,32] ![0,1,3,4,10,5,6,8,2,11,7,9]))⟩,
   ⟨2199023255584,![5,41,41],(.fano (Cert.direct [(0,2)] ![2,4,5] ![4,5,3,1]))⟩,
   ⟨562949953421344,![5,49,49],(.fano (Cert.direct [(0,0)] ![2,3,5] ![4,5,1,3]))⟩,
   ⟨8589934656,![6,33,33],(.twelve (RestrictionCert.mk ![1,2,8,16,33,4] ![1,2,32,4,8,17] ![0,1,3,4,11,2,6,8,5,10,7,9]))⟩,
   ⟨17179869248,![6,34,34],(.fano (Cert.direct [(1,0)] ![2,3,5] ![4,5,3,1]))⟩,
   ⟨2199023255616,![6,41,41],(.fano (Cert.direct [(1,0)] ![2,3,5] ![4,5,3,1]))⟩,
   ⟨562949953421376,![6,49,49],(.fano (Cert.dual [(2,1)] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨8589942784,![13,33,33],(.fano (Cert.direct [(0,2)] ![2,4,5] ![4,5,3,1]))⟩,
   ⟨17179877376,![13,34,34],(.fano (Cert.direct [(1,0)] ![2,3,5] ![4,5,3,1]))⟩,
   ⟨2199023263744,![13,41,41],(.fano (Cert.direct [] ![2,3,5] ![4,5,3,1]))⟩,
   ⟨562949953429504,![13,49,49],(.twelve (RestrictionCert.mk ![4,13,1,2,49,32] ![4,8,1,7,52,32] ![2,10,0,1,11,5,3,6,9,7,4,8]))⟩,
   ⟨8592031744,![21,33,33],(.fano (Cert.direct [(0,0)] ![2,3,5] ![4,5,1,3]))⟩,
   ⟨17181966336,![21,34,34],(.fano (Cert.dual [(5,1)] ![2,4,5] ![4,2,1,0]))⟩,
   ⟨2199025352704,![21,41,41],(.twelve (RestrictionCert.mk ![4,21,1,2,41,32] ![4,8,1,52,7,32] ![2,10,0,1,11,5,4,8,7,9,3,6]))⟩,
   ⟨562949955518464,![21,49,49],(.fano (Cert.direct [] ![2,4,5] ![4,5,1,3]))⟩]

private def sixRecords4 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![0,1,4] ![5,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.fano (Cert.dual [] ![0,1,4] ![5,2,1,0]))⟩,
   ⟨17179869184,![34,34,34],(.fano (Cert.direct [] ![0,1,5] ![2,4,1,0]))⟩,
   ⟨68719476736,![36,36,36],(.fano (Cert.direct [] ![0,2,5] ![3,4,0,1]))⟩,
   ⟨274877906944,![38,38,38],(.fano (Cert.direct [] ![0,1,5] ![2,4,1,0]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨562949953421312,![49,49,49],(.fano (Cert.dual [] ![0,2,4] ![1,4,5,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨2251799813685248,![51,51,51],(.fano (Cert.dual [] ![1,3,4] ![2,4,5,0]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨9007199254740992,![53,53,53],(.fano (Cert.dual [] ![0,2,4] ![1,4,5,0]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.ten 3 ![1,2,25,0,4,16] ![0,1,4,7,5,6,8,10,9,2])⟩,
   ⟨8589935104,![9,33,33],(.fano (Cert.direct [(0,0)] ![1,3,5] ![5,2,4,0]))⟩,
   ⟨34359738880,![9,35,35],(.fano (Cert.direct [(0,1)] ![2,3,5] ![5,3,4,1]))⟩,
   ⟨137438953984,![9,37,37],(.fano (Cert.direct [(0,0)] ![1,3,5] ![5,2,4,0]))⟩,
   ⟨281474976711168,![9,48,48],(.twelve (RestrictionCert.mk ![1,16,2,4,9,32] ![1,4,8,17,2,32] ![0,4,1,2,10,5,8,9,3,11,6,7]))⟩,
   ⟨8589936640,![11,33,33],(.fano (Cert.direct [(0,1)] ![2,3,5] ![5,3,4,1]))⟩,
   ⟨34359740416,![11,35,35],(.fano (Cert.direct [] ![1,3,5] ![4,1,5,0]))⟩,
   ⟨137438955520,![11,37,37],(.twelve (RestrictionCert.mk ![8,11,1,16,37,32] ![4,7,52,1,8,32] ![3,10,0,4,11,5,1,8,7,6,2,9]))⟩,
   ⟨281474976712704,![11,48,48],(.fano (Cert.dual [(5,1)] ![2,4,5] ![1,3,4,0]))⟩,
   ⟨8589942784,![13,33,33],(.fano (Cert.direct [(0,0)] ![1,3,5] ![5,2,4,0]))⟩,
   ⟨34359746560,![13,35,35],(.twelve (RestrictionCert.mk ![8,13,1,16,35,32] ![4,52,7,1,8,32] ![3,10,0,4,11,5,2,9,6,7,1,8]))⟩,
   ⟨137438961664,![13,37,37],(.fano (Cert.direct [] ![2,3,5] ![4,0,5,1]))⟩,
   ⟨281474976718848,![13,48,48],(.fano (Cert.dual [(5,0)] ![3,4,5] ![2,3,4,0]))⟩,
   ⟨8606711808,![24,33,33],(.twelve (RestrictionCert.mk ![1,16,2,4,33,8] ![1,4,8,32,2,17] ![0,4,1,2,11,3,8,9,5,10,6,7]))⟩,
   ⟨34376515584,![24,35,35],(.fano (Cert.dual [(3,1)] ![2,4,5] ![4,5,1,0]))⟩,
   ⟨137455730688,![24,37,37],(.fano (Cert.dual [(3,0)] ![3,4,5] ![4,5,2,0]))⟩,
   ⟨281474993487872,![24,48,48],(.fano (Cert.direct [(0,0)] ![3,4,5] ![4,5,0,2]))⟩]

private def sixRecords5 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.fano (Cert.dual [] ![2,3,4] ![5,2,1,0]))⟩,
   ⟨17179869184,![34,34,34],(.fano (Cert.direct [] ![0,1,5] ![0,4,3,2]))⟩,
   ⟨68719476736,![36,36,36],(.fano (Cert.direct [] ![0,2,5] ![1,4,2,3]))⟩,
   ⟨274877906944,![38,38,38],(.fano (Cert.direct [] ![0,1,5] ![0,4,3,2]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨2199023255552,![41,41,41],(.fano (Cert.dual [] ![0,2,4] ![1,5,3,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨8796093022208,![43,43,43],(.fano (Cert.dual [] ![1,3,4] ![2,5,3,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨35184372088832,![45,45,45],(.fano (Cert.dual [] ![0,2,4] ![1,5,3,0]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.ten 4 ![1,2,25,4,0,16] ![0,1,3,9,5,8,6,10,7,2])⟩,
   ⟨8590065664,![17,33,33],(.fano (Cert.direct [(0,0)] ![1,4,5] ![4,2,5,3]))⟩,
   ⟨34359869440,![17,35,35],(.fano (Cert.direct [(0,1)] ![2,4,5] ![4,3,5,2]))⟩,
   ⟨137439084544,![17,37,37],(.fano (Cert.direct [(0,0)] ![1,4,5] ![4,2,5,3]))⟩,
   ⟨1099511758848,![17,40,40],(.twelve (RestrictionCert.mk ![1,8,2,4,17,32] ![1,4,8,2,17,32] ![0,3,1,2,10,5,6,7,4,11,8,9]))⟩,
   ⟨8590458880,![19,33,33],(.fano (Cert.direct [(0,1)] ![2,4,5] ![4,3,5,2]))⟩,
   ⟨34360262656,![19,35,35],(.fano (Cert.direct [] ![1,4,5] ![4,3,5,2]))⟩,
   ⟨137439477760,![19,37,37],(.twelve (RestrictionCert.mk ![16,19,1,8,37,32] ![4,7,52,8,1,32] ![4,10,0,3,11,5,1,6,9,8,2,7]))⟩,
   ⟨1099512152064,![19,40,40],(.fano (Cert.direct [(1,0)] ![3,4,5] ![4,3,5,2]))⟩,
   ⟨8592031744,![21,33,33],(.fano (Cert.direct [(0,0)] ![1,4,5] ![4,2,5,3]))⟩,
   ⟨34361835520,![21,35,35],(.twelve (RestrictionCert.mk ![16,21,1,8,35,32] ![4,52,7,8,1,32] ![4,10,0,3,11,5,2,7,8,9,1,6]))⟩,
   ⟨137441050624,![21,37,37],(.fano (Cert.direct [] ![2,4,5] ![4,2,5,3]))⟩,
   ⟨1099513724928,![21,40,40],(.fano (Cert.direct [(2,1)] ![3,4,5] ![4,2,5,3]))⟩,
   ⟨8606711808,![24,33,33],(.twelve (RestrictionCert.mk ![1,8,2,4,33,16] ![1,4,8,2,32,17] ![0,3,1,2,11,4,6,7,5,10,8,9]))⟩,
   ⟨34376515584,![24,35,35],(.fano (Cert.direct [(1,0)] ![3,4,5] ![4,3,5,2]))⟩,
   ⟨137455730688,![24,37,37],(.fano (Cert.direct [(2,1)] ![3,4,5] ![4,2,5,3]))⟩,
   ⟨1099528404992,![24,40,40],(.fano (Cert.direct [(1,0)] ![3,4,5] ![4,3,5,2]))⟩]

private def sixRecords6 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.ten 5 ![1,2,25,4,16,0] ![0,1,3,9,4,8,6,10,7,2])⟩,
   ⟨8589934592,![33,33,33],(.fano (Cert.direct [(0,0)] ![1,3,5] ![4,2,1,0]))⟩,
   ⟨68719476736,![36,36,36],(.fano (Cert.dual [(5,0)] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨137438953472,![37,37,37],(.fano (Cert.dual [] ![0,1,4] ![3,2,5,0]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨281474976710656,![48,48,48],(.fano (Cert.dual [(5,0)] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨562949953421312,![49,49,49],(.fano (Cert.dual [] ![0,2,4] ![1,4,5,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨9007199254740992,![53,53,53],(.fano (Cert.dual [] ![0,1,4] ![3,2,5,0]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.fano (Cert.direct [(0,0)] ![2,4,5] ![4,2,1,3]))⟩,
   ⟨1116691496960,![34,40,40],(.fano (Cert.direct [(2,1),(1,2)] ![3,4,5] ![3,4,5,0]))⟩,
   ⟨2216203124736,![34,41,41],(.fano (Cert.direct [] ![0,1,5] ![2,4,5,0]))⟩,
   ⟨35201551958016,![34,45,45],(.fano (Cert.direct [] ![0,1,5] ![2,4,5,0]))⟩,
   ⟨72057611217797120,![34,56,56],(.twelve (RestrictionCert.mk ![2,19,1,4,34,43] ![4,1,8,52,7,17] ![1,8,0,2,10,6,4,9,5,11,3,7]))⟩,
   ⟨1133871366144,![35,40,40],(.fano (Cert.direct [] ![0,3,5] ![1,5,4,0]))⟩,
   ⟨2233382993920,![35,41,41],(.fano (Cert.direct [(2,1),(1,2)] ![3,4,5] ![3,4,5,0]))⟩,
   ⟨35218731827200,![35,45,45],(.twelve (RestrictionCert.mk ![8,13,1,16,35,32] ![4,52,7,1,8,32] ![3,7,0,4,10,5,2,9,6,11,1,8]))⟩,
   ⟨72057628397666304,![35,56,56],(.fano (Cert.direct [] ![0,3,5] ![1,5,4,0]))⟩,
   ⟨1374389534720,![38,40,40],(.twelve (RestrictionCert.mk ![8,13,1,16,40,43] ![4,52,7,1,8,17] ![3,7,0,4,11,6,2,9,5,10,1,8]))⟩,
   ⟨2473901162496,![38,41,41],(.fano (Cert.direct [] ![0,1,5] ![2,4,5,0]))⟩,
   ⟨35459249995776,![38,45,45],(.fano (Cert.direct [] ![0,1,5] ![2,4,5,0]))⟩,
   ⟨72057868915834880,![38,56,56],(.fano (Cert.dual [(5,0)] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨2252899325313024,![40,51,51],(.fano (Cert.direct [] ![0,3,5] ![1,4,5,0]))⟩,
   ⟨2253998836940800,![41,51,51],(.twelve (RestrictionCert.mk ![2,19,1,4,41,32] ![4,1,8,52,7,32] ![1,8,0,2,10,5,4,9,6,11,3,7]))⟩,
   ⟨2286984185774080,![45,51,51],(.fano (Cert.dual [] ![3,4,5] ![2,5,4,0]))⟩,
   ⟨74309393851613184,![51,56,56],(.fano (Cert.direct [] ![0,3,5] ![1,5,4,0]))⟩]

private def sixRecords7 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.ten 5 ![1,2,25,4,16,0] ![0,1,3,9,4,8,6,10,7,2])⟩,
   ⟨8589934592,![33,33,33],(.fano (Cert.dual [(0,0)] ![1,3,4] ![2,3,5,0]))⟩,
   ⟨17179869184,![34,34,34],(.fano (Cert.dual [(5,1)] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨34359738368,![35,35,35],(.fano (Cert.dual [] ![0,1,4] ![3,5,1,0]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨281474976710656,![48,48,48],(.fano (Cert.dual [(5,1)] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨562949953421312,![49,49,49],(.fano (Cert.dual [] ![1,3,4] ![2,4,5,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨2251799813685248,![51,51,51],(.fano (Cert.dual [] ![0,1,4] ![3,5,1,0]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.fano (Cert.dual [(0,0)] ![1,3,4] ![1,4,5,0]))⟩,
   ⟨1168231104512,![36,40,40],(.fano (Cert.direct [(1,0),(3,2)] ![2,4,5] ![3,5,4,1]))⟩,
   ⟨2267742732288,![36,41,41],(.fano (Cert.direct [] ![0,2,5] ![3,4,5,1]))⟩,
   ⟨8864812498944,![36,43,43],(.fano (Cert.direct [] ![0,2,5] ![3,4,5,1]))⟩,
   ⟨72057662757404672,![36,56,56],(.twelve (RestrictionCert.mk ![4,21,1,2,36,45] ![4,8,1,52,7,17] ![2,9,0,1,10,7,4,8,5,11,3,6]))⟩,
   ⟨1236950581248,![37,40,40],(.fano (Cert.direct [] ![0,3,5] ![0,5,4,1]))⟩,
   ⟨2336462209024,![37,41,41],(.fano (Cert.direct [(1,0),(3,2)] ![2,4,5] ![3,5,4,1]))⟩,
   ⟨8933531975680,![37,43,43],(.twelve (RestrictionCert.mk ![8,11,1,16,37,32] ![4,7,52,1,8,32] ![3,6,0,4,10,5,1,8,7,11,2,9]))⟩,
   ⟨72057731476881408,![37,56,56],(.fano (Cert.direct [] ![0,3,5] ![0,5,4,1]))⟩,
   ⟨1374389534720,![38,40,40],(.twelve (RestrictionCert.mk ![8,11,1,16,40,45] ![4,7,52,1,8,17] ![3,6,0,4,11,7,1,8,5,10,2,9]))⟩,
   ⟨2473901162496,![38,41,41],(.fano (Cert.direct [] ![0,2,5] ![3,4,5,1]))⟩,
   ⟨9070970929152,![38,43,43],(.fano (Cert.direct [] ![0,1,5] ![0,4,1,5]))⟩,
   ⟨72057868915834880,![38,56,56],(.fano (Cert.dual [(1,0)] ![2,4,5] ![1,5,4,3]))⟩,
   ⟨9008298766368768,![40,53,53],(.fano (Cert.direct [] ![0,3,5] ![0,4,5,1]))⟩,
   ⟨9009398277996544,![41,53,53],(.twelve (RestrictionCert.mk ![4,21,1,2,41,32] ![4,8,1,52,7,32] ![2,9,0,1,10,5,4,8,7,11,3,6]))⟩,
   ⟨9015995347763200,![43,53,53],(.fano (Cert.dual [] ![2,4,5] ![1,5,4,0]))⟩,
   ⟨81064793292668928,![53,56,56],(.fano (Cert.direct [] ![0,3,5] ![0,5,4,1]))⟩]

private def sixRecords8 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.ten 5 ![1,2,25,4,16,0] ![0,1,3,9,4,8,6,10,7,2])⟩,
   ⟨8589934592,![33,33,33],(.fano (Cert.dual [(0,0)] ![2,3,4] ![4,1,5,0]))⟩,
   ⟨68719476736,![36,36,36],(.fano (Cert.dual [(2,1)] ![0,2,4] ![1,5,3,0]))⟩,
   ⟨137438953472,![37,37,37],(.fano (Cert.dual [] ![2,3,4] ![4,2,5,0]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1099511627776,![40,40,40],(.fano (Cert.dual [(3,1)] ![2,3,4] ![4,2,5,0]))⟩,
   ⟨2199023255552,![41,41,41],(.fano (Cert.dual [] ![0,2,4] ![1,5,3,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨35184372088832,![45,45,45],(.fano (Cert.dual [] ![0,2,4] ![1,5,3,0]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.fano (Cert.dual [(0,0)] ![2,3,4] ![3,2,5,0]))⟩,
   ⟨281492156579840,![34,48,48],(.fano (Cert.direct [(1,0),(2,1)] ![3,4,5] ![3,5,4,2]))⟩,
   ⟨562967133290496,![34,49,49],(.fano (Cert.direct [] ![0,1,5] ![0,4,5,2]))⟩,
   ⟨9007216434610176,![34,53,53],(.fano (Cert.direct [] ![0,1,5] ![0,4,5,2]))⟩,
   ⟨72057611217797120,![34,56,56],(.twelve (RestrictionCert.mk ![2,11,1,4,34,51] ![4,1,8,7,52,17] ![1,6,0,2,10,8,3,7,5,11,4,9]))⟩,
   ⟨281509336449024,![35,48,48],(.fano (Cert.direct [] ![0,4,5] ![3,5,4,2]))⟩,
   ⟨562984313159680,![35,49,49],(.fano (Cert.direct [(1,0),(2,1)] ![3,4,5] ![3,5,4,2]))⟩,
   ⟨9007233614479360,![35,53,53],(.twelve (RestrictionCert.mk ![16,21,1,8,35,32] ![4,52,7,8,1,32] ![4,9,0,3,10,5,2,7,8,11,1,6]))⟩,
   ⟨72057628397666304,![35,56,56],(.fano (Cert.direct [] ![0,4,5] ![3,5,4,2]))⟩,
   ⟨281749854617600,![38,48,48],(.twelve (RestrictionCert.mk ![16,21,1,8,48,51] ![4,52,7,8,1,17] ![4,9,0,3,11,8,2,7,5,10,1,6]))⟩,
   ⟨563224831328256,![38,49,49],(.fano (Cert.direct [] ![0,1,5] ![0,4,5,2]))⟩,
   ⟨9007474132647936,![38,53,53],(.fano (Cert.direct [] ![0,1,5] ![0,4,5,2]))⟩,
   ⟨72057868915834880,![38,56,56],(.fano (Cert.dual [(3,0)] ![1,4,5] ![2,5,3,1]))⟩,
   ⟨290271069732864,![43,48,48],(.fano (Cert.direct [] ![0,4,5] ![3,5,4,2]))⟩,
   ⟨571746046443520,![43,49,49],(.twelve (RestrictionCert.mk ![2,11,1,4,49,32] ![4,1,8,7,52,32] ![1,6,0,2,11,5,3,7,8,10,4,9]))⟩,
   ⟨9015995347763200,![43,53,53],(.fano (Cert.dual [] ![1,4,5] ![3,5,2,0]))⟩,
   ⟨72066390130950144,![43,56,56],(.fano (Cert.direct [] ![0,3,5] ![0,5,2,4]))⟩]

private def sixRecords9 : List SixRecord :=
  [⟨128,![7,7,7],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1024,![10,10,10],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨4096,![12,12,12],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨16384,![14,14,14],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨32768,![15,15,15],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨262144,![18,18,18],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨1048576,![20,20,20],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨4194304,![22,22,22],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨8388608,![23,23,23],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨33554432,![25,25,25],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨67108864,![26,26,26],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨134217728,![27,27,27],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨268435456,![28,28,28],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨536870912,![29,29,29],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨1073741824,![30,30,30],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨2147483648,![31,31,31],(.ten 5 ![1,2,25,4,16,0] ![0,1,3,9,4,8,6,10,7,2])⟩,
   ⟨8589934592,![33,33,33],(.fano (Cert.dual [(0,1)] ![2,3,4] ![4,5,2,0]))⟩,
   ⟨17179869184,![34,34,34],(.fano (Cert.dual [(1,0)] ![1,3,4] ![2,5,3,0]))⟩,
   ⟨34359738368,![35,35,35],(.fano (Cert.dual [] ![2,3,4] ![4,5,1,0]))⟩,
   ⟨549755813888,![39,39,39],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨1099511627776,![40,40,40],(.fano (Cert.dual [(3,0)] ![2,3,4] ![4,5,1,0]))⟩,
   ⟨2199023255552,![41,41,41],(.fano (Cert.dual [] ![1,3,4] ![2,5,3,0]))⟩,
   ⟨4398046511104,![42,42,42],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨8796093022208,![43,43,43],(.fano (Cert.dual [] ![1,3,4] ![2,5,3,0]))⟩,
   ⟨17592186044416,![44,44,44],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨70368744177664,![46,46,46],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨140737488355328,![47,47,47],(.fano (Cert.dual [] ![2,3,4] ![4,2,1,0]))⟩,
   ⟨1125899906842624,![50,50,50],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨4503599627370496,![52,52,52],(.fano (Cert.direct [] ![0,2,4] ![1,4,2,3]))⟩,
   ⟨18014398509481984,![54,54,54],(.fano (Cert.direct [] ![0,1,4] ![0,4,3,2]))⟩,
   ⟨36028797018963968,![55,55,55],(.fano (Cert.dual [] ![0,1,4] ![3,2,1,0]))⟩,
   ⟨144115188075855872,![57,57,57],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨288230376151711744,![58,58,58],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨576460752303423488,![59,59,59],(.fano (Cert.dual [] ![1,3,4] ![2,4,3,0]))⟩,
   ⟨1152921504606846976,![60,60,60],(.fano (Cert.direct [] ![0,2,3] ![3,4,0,1]))⟩,
   ⟨2305843009213693952,![61,61,61],(.fano (Cert.dual [] ![0,2,4] ![1,4,3,0]))⟩,
   ⟨4611686018427387904,![62,62,62],(.fano (Cert.direct [] ![0,1,3] ![2,4,1,0]))⟩,
   ⟨9223372036854775808,![63,63,63],(.fano (Cert.dual [(0,1)] ![2,3,4] ![3,5,1,0]))⟩,
   ⟨281543696187392,![36,48,48],(.fano (Cert.direct [(1,0),(2,1)] ![3,4,5] ![2,5,4,3]))⟩,
   ⟨563018672898048,![36,49,49],(.fano (Cert.direct [] ![0,2,5] ![1,4,5,3]))⟩,
   ⟨2251868533161984,![36,51,51],(.fano (Cert.direct [] ![0,2,5] ![1,4,5,3]))⟩,
   ⟨72057662757404672,![36,56,56],(.twelve (RestrictionCert.mk ![4,13,1,2,36,53] ![4,8,1,7,52,17] ![2,7,0,1,10,9,3,6,5,11,4,8]))⟩,
   ⟨281612415664128,![37,48,48],(.fano (Cert.direct [] ![0,4,5] ![2,5,4,3]))⟩,
   ⟨563087392374784,![37,49,49],(.fano (Cert.direct [(1,0),(2,1)] ![3,4,5] ![2,5,4,3]))⟩,
   ⟨2251937252638720,![37,51,51],(.twelve (RestrictionCert.mk ![16,19,1,8,37,32] ![4,7,52,8,1,32] ![4,8,0,3,10,5,1,6,9,11,2,7]))⟩,
   ⟨72057731476881408,![37,56,56],(.fano (Cert.direct [] ![0,4,5] ![2,5,4,3]))⟩,
   ⟨281749854617600,![38,48,48],(.twelve (RestrictionCert.mk ![16,19,1,8,48,53] ![4,7,52,8,1,17] ![4,8,0,3,11,9,1,6,5,10,2,7]))⟩,
   ⟨563224831328256,![38,49,49],(.fano (Cert.direct [] ![0,2,5] ![1,4,5,3]))⟩,
   ⟨2252074691592192,![38,51,51],(.fano (Cert.direct [] ![0,1,5] ![0,4,3,5]))⟩,
   ⟨72057868915834880,![38,56,56],(.fano (Cert.direct [(0,0)] ![1,3,5] ![0,5,4,3]))⟩,
   ⟨316659348799488,![45,48,48],(.fano (Cert.direct [] ![0,4,5] ![2,5,4,3]))⟩,
   ⟨598134325510144,![45,49,49],(.twelve (RestrictionCert.mk ![4,13,1,2,49,32] ![4,8,1,7,52,32] ![2,7,0,1,11,5,3,6,9,10,4,8]))⟩,
   ⟨2286984185774080,![45,51,51],(.fano (Cert.dual [] ![0,4,5] ![3,5,1,0]))⟩,
   ⟨72092778410016768,![45,56,56],(.fano (Cert.direct [] ![0,3,5] ![0,5,3,4]))⟩]

private def sixRecords : Fin 10 → List SixRecord := ![sixRecords0,sixRecords1,sixRecords2,sixRecords3,sixRecords4,sixRecords5,sixRecords6,sixRecords7,sixRecords8,sixRecords9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
private theorem records_valid (w : Fin 10) :
    (sixRecords w).all (SixRecord.check w) = true := by
  fin_cases w <;> decide

private def chartColumns : Fin 10 → Fin 6 → Fin 6 → ℕ :=
  ![![![9,17,33,10,12,65],![9,17,33,10,12,66],![9,17,33,10,12,68],![9,17,33,10,12,72],![9,17,33,10,12,80],![9,17,33,10,12,96]],![![72,17,33,10,12,65],![65,17,33,10,12,72],![72,17,33,10,12,65],![65,17,33,10,12,72],![72,17,33,10,12,65],![65,17,33,10,12,72]],![![9,80,33,10,12,65],![9,65,33,10,12,80],![9,80,33,10,12,65],![9,65,33,10,12,80],![9,80,33,10,12,65],![9,65,33,10,12,80]],![![9,17,96,10,12,65],![9,17,65,10,12,96],![9,17,96,10,12,65],![9,17,65,10,12,96],![9,17,96,10,12,65],![9,17,65,10,12,96]],![![9,17,33,72,12,66],![9,17,33,66,12,72],![9,17,33,72,12,66],![9,17,33,66,12,72],![9,17,33,72,12,66],![9,17,33,66,12,72]],![![9,17,33,10,72,68],![9,17,33,10,68,72],![9,17,33,10,72,68],![9,17,33,10,68,72],![9,17,33,10,72,68],![9,17,33,10,68,72]],![![9,17,33,10,12,66],![9,17,33,10,12,80],![9,17,33,10,12,66],![9,17,33,10,12,80],![9,17,33,10,12,66],![9,17,33,10,12,80]],![![9,17,33,10,12,66],![9,17,33,10,12,96],![9,17,33,10,12,66],![9,17,33,10,12,96],![9,17,33,10,12,66],![9,17,33,10,12,96]],![![9,17,33,10,12,68],![9,17,33,10,12,80],![9,17,33,10,12,68],![9,17,33,10,12,80],![9,17,33,10,12,68],![9,17,33,10,12,80]],![![9,17,33,10,12,68],![9,17,33,10,12,96],![9,17,33,10,12,68],![9,17,33,10,12,96],![9,17,33,10,12,68],![9,17,33,10,12,96]]]
private def chartBack : Fin 10 → Fin 6 → Fin 7 → ℕ :=
  ![![![0,9,17,1,2,4,32],![0,9,17,1,2,4,41],![0,9,17,1,2,4,49],![0,9,17,1,2,4,33],![0,9,17,1,2,4,34],![0,9,17,1,2,4,36]],![![0,41,49,33,2,4,32],![0,41,49,33,2,4,1],![0,41,49,33,2,4,32],![0,41,49,33,2,4,1],![0,41,49,33,2,4,32],![0,41,49,33,2,4,1]],![![0,9,17,1,34,4,32],![0,9,17,1,34,4,2],![0,9,17,1,34,4,32],![0,9,17,1,34,4,2],![0,9,17,1,34,4,32],![0,9,17,1,34,4,2]],![![0,9,17,1,2,36,32],![0,9,17,1,2,36,4],![0,9,17,1,2,36,32],![0,9,17,1,2,36,4],![0,9,17,1,2,36,32],![0,9,17,1,2,36,4]],![![0,41,17,1,2,4,9],![0,41,17,1,2,4,33],![0,41,17,1,2,4,9],![0,41,17,1,2,4,33],![0,41,17,1,2,4,9],![0,41,17,1,2,4,33]],![![0,9,49,1,2,4,17],![0,9,49,1,2,4,33],![0,9,49,1,2,4,17],![0,9,49,1,2,4,33],![0,9,49,1,2,4,17],![0,9,49,1,2,4,33]],![![0,9,17,1,2,4,41],![0,9,17,1,2,4,34],![0,9,17,1,2,4,41],![0,9,17,1,2,4,34],![0,9,17,1,2,4,41],![0,9,17,1,2,4,34]],![![0,9,17,1,2,4,41],![0,9,17,1,2,4,36],![0,9,17,1,2,4,41],![0,9,17,1,2,4,36],![0,9,17,1,2,4,41],![0,9,17,1,2,4,36]],![![0,9,17,1,2,4,49],![0,9,17,1,2,4,34],![0,9,17,1,2,4,49],![0,9,17,1,2,4,34],![0,9,17,1,2,4,49],![0,9,17,1,2,4,34]],![![0,9,17,1,2,4,49],![0,9,17,1,2,4,36],![0,9,17,1,2,4,49],![0,9,17,1,2,4,36],![0,9,17,1,2,4,49],![0,9,17,1,2,4,36]]]
private def chartMask (w : Fin 10) (v : Fin 64) : ℕ :=
  (![#[63,63,63,63,63,63,63,0,63,63,0,63,0,63,0,0,63,63,0,63,0,63,0,0,63,0,0,0,0,0,0,0,63,9,17,24,33,40,48,0,10,3,0,18,0,34,0,0,12,5,0,20,0,36,0,0,6,0,0,0,0,0,0,0],#[63,63,63,2,63,2,63,0,63,1,0,0,0,0,0,0,63,1,0,0,0,0,0,0,63,0,0,0,0,0,0,0,63,63,1,63,1,63,0,0,2,63,0,63,0,63,0,0,2,63,0,63,0,63,0,0,0,0,0,0,0,0,0,0],#[63,63,63,2,63,63,2,0,63,63,0,2,0,63,0,0,63,63,0,2,0,63,0,0,63,0,0,0,0,0,0,0,63,1,63,63,1,0,63,0,0,1,0,63,0,0,0,0,0,1,0,63,0,0,0,0,0,0,0,0,0,0,0,0],#[63,63,63,63,63,2,2,0,63,63,0,63,0,2,0,0,63,63,0,63,0,2,0,0,63,0,0,0,0,0,0,0,63,1,1,0,63,63,63,0,0,1,0,0,0,63,0,0,0,1,0,0,0,63,0,0,0,0,0,0,0,0,0,0],#[63,63,63,63,63,63,63,0,63,1,0,1,0,1,0,0,63,63,0,63,0,63,0,0,1,0,0,0,0,0,0,0,63,2,0,2,0,2,0,0,63,63,0,63,0,63,0,0,2,0,0,0,0,0,0,0,63,0,0,0,0,0,0,0],#[63,63,63,63,63,63,63,0,63,63,0,63,0,63,0,0,63,1,0,1,0,1,0,0,1,0,0,0,0,0,0,0,63,2,0,2,0,2,0,0,2,0,0,0,0,0,0,0,63,63,0,63,0,63,0,0,63,0,0,0,0,0,0,0],#[63,63,63,63,63,63,63,0,63,63,0,63,0,63,0,0,63,63,0,63,0,63,0,0,63,0,0,0,0,0,0,0,63,0,2,2,0,0,2,0,1,1,0,63,0,1,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,0],#[63,63,63,63,63,63,63,0,63,63,0,63,0,63,0,0,63,63,0,63,0,63,0,0,63,0,0,0,0,0,0,0,63,0,0,0,2,2,2,0,1,1,0,1,0,63,0,0,0,0,0,0,0,2,0,0,1,0,0,0,0,0,0,0],#[63,63,63,63,63,63,63,0,63,63,0,63,0,63,0,0,63,63,0,63,0,63,0,0,63,0,0,0,0,0,0,0,63,0,2,2,0,0,2,0,0,0,0,2,0,0,0,0,1,1,0,63,0,1,0,0,1,0,0,0,0,0,0,0],#[63,63,63,63,63,63,63,0,63,63,0,63,0,63,0,0,63,63,0,63,0,63,0,0,63,0,0,0,0,0,0,0,63,0,0,0,2,2,2,0,0,0,0,0,0,2,0,0,1,1,0,1,0,63,0,0,1,0,0,0,0,0,0,0]] : Fin 10 → Array ℕ) w |>.getD v.val 0
private def partialColumn : Fin 10 → Fin 15 → Fin 64 :=
  ![![33,34,35,36,37,38,40,41,43,45,48,49,51,53,56],![3,5,9,17,34,36,40,48,3,5,9,17,34,36,40],![3,6,11,19,33,36,41,49,3,6,11,19,33,36,41],![5,6,13,21,33,34,41,49,5,6,13,21,33,34,41],![9,11,13,24,33,35,37,48,9,11,13,24,33,35,37],![17,19,21,24,33,35,37,40,17,19,21,24,33,35,37],![34,35,38,40,41,45,51,56,34,35,38,40,41,45,51],![36,37,38,40,41,43,53,56,36,37,38,40,41,43,53],![34,35,38,43,48,49,53,56,34,35,38,43,48,49,53],![36,37,38,45,48,49,51,56,36,37,38,45,48,49,51]]

end SixData

section SixCoverage

open GroupOptimization.Polyhedra (Mat)
open private bits encode Lift Lift.sub from GroupOptimization.Matroid.R10R12

private def accepts (w : Fin 10) (v : Fin 64) (i : Fin 6) : Bool :=
  (chartMask w v).testBit i

private def covered (w : Fin 10) (S : ℕ) : Bool :=
  (sixRecords w).any fun d ↦ S &&& (SixRecord.mask d) == (SixRecord.mask d)

private theorem maskThree_bit (a b c z : Fin 64) :
    (maskThree a b c).testBit z = true ↔ a = z ∨ b = z ∨ c = z := by
  simp [maskThree,valueMask,Nat.testBit_or,Nat.testBit_two_pow,Fin.ext_iff,or_assoc]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem single_cover (w : Fin 10) :
    ∀ v : Fin 64, chartMask w v = 0 → covered w (maskThree v v v) = true := by
  fin_cases w <;> decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem chart_choices (w : Fin 10) :
    (∀ v : Fin 64, chartMask w v ≠ 0 → (∀ i, accepts w v i = true) ∨ ∃ a, partialColumn w a = v) ∧
    (∀ a, ∃ i j : Fin 6, ∀ k, accepts w (partialColumn w a) k = true → k = i ∨ k = j) := by
  fin_cases w <;> decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 64000000 in
private theorem triple_cover (w : Fin 10) :
    ∀ a b c : Fin 15, let u := partialColumn w a; let v := partialColumn w b; let z := partialColumn w c
      (¬ ∃ i, accepts w u i = true ∧ accepts w v i = true ∧ accepts w z i = true) →
        covered w (maskThree u v z) = true := by
  fin_cases w <;> decide

/-- Unless some stored obstruction occurs, a single graph chart accepts
every column. A partially accepted column leaves at most two charts. -/
private theorem six_cover (w : Fin 10) (S : Set (Fin 64))
    (hbad : ∀ d ∈ sixRecords w, ¬ ∀ i, (SixRecord.extra d) i ∈ S) :
    ∃ i, ∀ v ∈ S, accepts w v i = true := by
  classical
  have miss (a b c : Fin 64) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
      covered w (maskThree a b c) ≠ true := by
    intro h
    obtain ⟨d,hd,hsub⟩ := List.any_eq_true.mp h
    have hcheck := List.all_eq_true.mp (records_valid w) d hd
    obtain ⟨hm,_⟩ := Bool.and_eq_true_iff.mp hcheck
    have hmask := eq_of_beq hm
    have hne := eq_of_beq hsub
    apply hbad d hd
    intro i
    have hh : (SixRecord.mask d).testBit ((SixRecord.extra d) i) = true := by
      rw [hmask,maskThree_bit]; fin_cases i <;> simp
    have h := congrArg (fun n : ℕ ↦ n.testBit ((SixRecord.extra d) i)) hne
    simp only [Nat.testBit_and,hh,Bool.and_true] at h
    rcases (maskThree_bit ..).mp h with he|he|he
    · exact he ▸ ha
    · exact he ▸ hb
    · exact he ▸ hc
  by_contra! hall
  have part (i : Fin 6) : ∃ a, partialColumn w a ∈ S ∧ accepts w (partialColumn w a) i ≠ true := by
    obtain ⟨v,hv,hi⟩ := hall i
    have hn : chartMask w v ≠ 0 := fun hz ↦ miss v v v hv hv hv (single_cover w v hz)
    obtain ⟨a,rfl⟩ := ((chart_choices w).1 v hn).resolve_left (fun h ↦ hi (h i))
    exact ⟨a,hv,hi⟩
  obtain ⟨a,ha,_⟩ := part 0
  obtain ⟨i,j,hij⟩ := (chart_choices w).2 a
  obtain ⟨b,hb,hib⟩ := part i
  obtain ⟨c,hc,hjc⟩ := part j
  apply miss _ _ _ ha hb hc (triple_cover w a b c ?_)
  rintro ⟨k,hk,hb,hc⟩
  rcases hij k hk with rfl | rfl
  · exact hib hb
  · exact hjc hc

end SixCoverage

section SixAtlas

open GroupOptimization.Polyhedra (Mat)
open private bits encode Lift Lift.sub from GroupOptimization.Matroid.R10R12

private def chartEnds : ℕ → Fin 7 × Fin 7
  | 3 => (0,1)
  | 5 => (0,2)
  | 9 => (0,3)
  | 17 => (0,4)
  | 33 => (0,5)
  | 65 => (0,6)
  | 6 => (1,2)
  | 10 => (1,3)
  | 18 => (1,4)
  | 34 => (1,5)
  | 66 => (1,6)
  | 12 => (2,3)
  | 20 => (2,4)
  | 36 => (2,5)
  | 68 => (2,6)
  | 24 => (3,4)
  | 40 => (3,5)
  | 72 => (3,6)
  | 48 => (4,5)
  | 80 => (4,6)
  | 96 => (5,6)
  | _ => (0,0)

private def chartPair (w : Fin 10) (i : Fin 6) (v : Fin 64) : Fin 7 × Fin 7 :=
  chartEnds ((List.finRange 6).foldl
    (fun z (j : Fin 6) ↦ if v.val.testBit j then z ^^^ chartColumns w i j else z) 0)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem charts_valid (w : Fin 10) : ∀ i : Fin 6,
    (bitColumns (chartBack w i) : Mat F 6 7) * (bitColumns (chartColumns w i) : Mat F 7 6) = 1 ∧
    ∀ v : Fin 64, accepts w v i = true →
      (bitColumns (chartColumns w i) : Mat F 7 6) *ᵥ bits v =
        endCol (chartPair w i v).1 (chartPair w i v).2 := by
  fin_cases w <;> decide

/-- A six-row TU representation containing a coextension of the fixed K₃,₃
chart either fits a graph on seven vertices or contains an exceptional minor.
The test also applies in the presence of loops or parallel elements. -/
private theorem chart_six {P : Matrix (Fin 6) α F} (w : Fin 10)
    (hP : Represents P M) (ht : Lift P)
    (hid : ∀ i : Fin 6, Pi.single i 1 ∈ P.col '' M.E)
    (hseed : ∀ j, (sixSeed w).col j ∈ P.col '' M.E) : Graphic M ∨ HasExceptional M := by
  classical
  by_cases he : HasExceptional M
  · exact Or.inr he
  let S : Set (Fin 64) := {v | bits v ∈ P.col '' M.E}
  have hbad (d : SixRecord) (hd : d ∈ sixRecords w) : ¬ ∀ i, (SixRecord.extra d) i ∈ S := by
    intro h
    have checks := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (records_valid w) d hd)
    let B := sixBlock w (SixRecord.extra d)
    have hcols (j : Fin 7) : B.col j ∈ P.col '' M.E := by
      induction j using Fin.addCases (m := 4) (n := 3) with
      | left j =>
        have hh : B.col (Fin.castAdd 3 j) = (sixSeed w).col j := by
          ext i; simp only [B,sixBlock,Matrix.col_apply,Fin.addCases_left]
        exact hh ▸ hseed j
      | right j =>
        have hh : B.col (Fin.natAdd 4 j) = bits ((SixRecord.extra d) j) := by
          ext i; simp only [B,sixBlock,Matrix.col_apply,Fin.addCases_right]
        exact hh ▸ h j
    choose f hf hval using hcols
    have e : P.submatrix id f = B := ext fun i j ↦ congrFun (hval j) i
    have htB : Lift B := e ▸ Lift.sub ht id f
    apply he (SixCert.sound (B := B) (SixRecord.cert d) checks.2 htB hP ?_)
    intro j
    induction j using Fin.addCases (m := 6) (n := 7) with
    | left j =>
      have heq : (tableau B).col (Fin.castAdd 7 j) = Pi.single j 1 := by
        ext k; by_cases hh : k = j <;> simp [tableau,Matrix.col,hh,Matrix.one_apply]
      exact heq ▸ hid j
    | right j => exact ⟨f j,hf j,(hval j).trans (by ext k; simp only [Matrix.col_apply,tableau,Fin.addCases_right])⟩
  obtain ⟨i,hi⟩ := six_cover w S hbad
  let U : Mat F 7 6 := bitColumns (chartColumns w i)
  refine Or.inl ((graphic_iff_endpoint_rep M).mpr ⟨7,U * P,fun X hX ↦ (hP X hX).trans ?_,?_⟩)
  · exact (U.mulVecLin.linearIndepOn_iff_of_injOn (inj_of_left_inverse_matrix (charts_valid w i).1).injOn).symm
  intro j hj
  obtain ⟨v,hv⟩ := encode (P.col j)
  have ok := (charts_valid w i).2 v (hi v ⟨j,hj,hv⟩)
  exact ⟨_,_,(congrArg U.mulVec hv).trans ok⟩

end SixAtlas

section SixNormalization

open GroupOptimization.Splitter
open GroupOptimization.Polyhedra (Mat)
open private small_indep standardize display_base basisLabels otherLabels coordinates_agree indexed_indep
  Lift Lift.sub Lift.transpose appendCol bits encode from GroupOptimization.Matroid.R10R12
open private rank_of_identity from GroupOptimization.Matroid.Sums

private def addBasisLabel {n : ℕ} (b : Fin n ↪ α) (f : α) (hf : f ∉ range b) : Fin (n+1) ↪ α where
  toFun := Fin.lastCases f b
  inj' := by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · rename_i j; simp [show f ≠ b j from fun e ↦ hf ⟨j,e.symm⟩]
    · rename_i i; simp [show b i ≠ f from fun e ↦ hf ⟨i,e⟩]
    · intro e; simp only [Fin.lastCases_castSucc] at e; rw [b.injective e]

@[simp] private theorem addBasis_cast {n : ℕ} (b : Fin n ↪ α) (f : α) (hf : f ∉ range b) (i : Fin n) :
    addBasisLabel b f hf i.castSucc = b i := by
  change Fin.lastCases (motive := fun _ ↦ α) f b i.castSucc = _
  rw [Fin.lastCases_castSucc]

@[simp] private theorem addBasis_last {n : ℕ} (b : Fin n ↪ α) (f : α) (hf : f ∉ range b) :
    addBasisLabel b f hf (Fin.last n) = f := by
  change Fin.lastCases (motive := fun _ ↦ α) f b (Fin.last n) = _
  rw [Fin.lastCases_last]

private theorem addBasis_range {n : ℕ} (b : Fin n ↪ α) (f : α) (hf : f ∉ range b) :
    range (addBasisLabel b f hf) = range b ∪ {f} := by
  ext z; constructor
  · rintro ⟨j,rfl⟩; induction j using Fin.lastCases with
    | last => exact Or.inr (addBasis_last ..)
    | cast j => exact Or.inl ⟨j,(addBasis_cast ..).symm⟩
  · rintro (⟨i,rfl⟩|rfl)
    · exact ⟨i.castSucc,addBasis_cast ..⟩
    · exact ⟨Fin.last n,addBasis_last ..⟩

private def dropSix : (Fin 6 → F) →ₗ[F] (Fin 5 → F) where
  toFun v i := v i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dropSix_ker : LinearMap.ker dropSix = span F {Pi.single (Fin.last 5) 1} := by
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_span_singleton]; refine ⟨z (Fin.last 5),?_⟩
    ext i; induction i using Fin.lastCases with
    | last => simp
    | cast i => have h := congrFun (LinearMap.mem_ker.mp hz) i; simpa [dropSix,Pi.single_apply,(by decide : ∀ i : Fin 5, i.castSucc ≠ (5 : Fin 6)) i] using h.symm
  · apply span_le.mpr; rintro _ rfl; ext i; simp [dropSix,Pi.single_apply,(by decide : ∀ i : Fin 5, i.castSucc ≠ (5 : Fin 6)) i]

/-- Standardize the host at the five tree edges of K₃,₃ and the element f
whose contraction leaves that minor at full rank. Regularity forces one
of the ten extra-row patterns. -/
private theorem six_normalize {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K)
    (hr : Regular M) (hc : KConnected 3 M) (hs : rank M M.E ≤ 6)
    {f : α} (hf : f ∈ M.E) (hk : HasMinorCopy (M.contract {f}) K) :
    ∃ (w : Fin 10) (P : Matrix (Fin 6) α F),
      Represents P M ∧ Lift P ∧ (∀ i : Fin 6, Pi.single i 1 ∈ P.col '' M.E) ∧
        ∀ j, (sixSeed w).col j ∈ P.col '' M.E := by
  classical
  let H := M.contract {f}
  obtain ⟨l,hm⟩ := (full_minor_iff hK.1).mp hk
  let N := K.mapEmbedding l
  let u : Fin 5 ⊕ Fin 4 ↪ α := (finSumFinEquiv.trans threeOrder).toEmbedding.trans l
  have hd : Displays threeBlock u N := three_display hK l
  have hN : rank N N.E = 5 := (full_rank l).trans (rank_of_identity hK.1 (three_rep hK) ![0,1,2,3,6] (by decide))
  have hn : 4 ≤ M.E.ncard := (show 4 ≤ N.E.ncard by change 4 ≤ (K.mapEmbedding l).E.ncard; rw [full_card hK.1 l]; decide).trans
    (ncard_le_ncard (hm.subset.trans sdiff_subset))
  have hIf := small_indep hc hn (singleton_subset_iff.mpr hf) (by simp)
  have hH : rank H H.E ≤ 5 := by
    have h := rank_contract M (singleton_subset_iff.mpr hf) (Subset.rfl (s := H.E))
    rw [indep_iff_rank.mp hIf,ncard_singleton] at h
    change rank H H.E + 1 = _ at h
    have h' := rank_mono M (union_subset (show H.E ⊆ M.E from sdiff_subset) (singleton_subset_iff.mpr hf))
    omega
  have hle : rank H H.E ≤ rank N N.E := hN.symm ▸ hH
  have hres := restriction_of_rank_le hm hle (fun j hj ↦
    hIf.isNonloop.contractElem_indep_iff.mpr ⟨Ne.symm hj.2,small_indep hc hn (pair_subset hf hj.1) (ncard_pair (Ne.symm hj.2)).le⟩)
  have hBN := display_base hd
  have hi := hBN.indep.of_isMinor hm
  have hBH := hi.isBase_of_eRk_ge (toFinite _) (by
    rw [hi.eRk_eq_encard,hBN.encard_eq_eRank,← Matroid.eRk_ground,← Matroid.eRk_ground,← cast_rank,← cast_rank]
    exact_mod_cast hle)
  obtain ⟨hbase,hdis⟩ := hIf.contract_isBase_iff.mp hBH
  have hoff := disjoint_singleton_right.mp hdis
  let b := addBasisLabel (basisLabels u) f hoff
  have hb : M.IsBase (range b) := by change M.IsBase (range (addBasisLabel (basisLabels u) f hoff)); rw [addBasis_range]; exact hbase
  obtain ⟨P,hT,hid,hP⟩ := standardize hr b hb
  have old (i : Fin 5) : b i.castSucc = basisLabels u i := addBasis_cast ..
  have new : b (Fin.last 5) = f := addBasis_last ..
  have hrep : Represents (P.submatrix Fin.castSucc id) H := contracted_by hP (singleton_subset_iff.mpr hf) dropSix (by
    rw [image_singleton,← new,hid,dropSix_ker])
  have hE (j) : u j ∈ N.E := hd.1.symm ▸ mem_range_self _
  have he := coordinates_agree (B := threeBlock) (l := u) (P.submatrix Fin.castSucc id) (fun i ↦ by
    ext k; change P k.castSucc (basisLabels u i) = _
    rw [← old,show P k.castSucc (b i.castSucc) = (P.col (b i.castSucc)) k.castSucc from rfl,hid]
    simp [Pi.single_apply]) (fun S ↦ by
    have hS : u '' S ⊆ N.E := hd.1.symm ▸ image_subset_range ..
    rw [← indexed_indep,← hrep _ (hS.trans hm.subset),← hd.2,hres.indep_iff,and_iff_left hS])
  let v (j : Fin 4) := P (Fin.last 5) (otherLabels u j)
  have hrw : (P.submatrix id (otherLabels u)).transpose = appendCol threeBlock.transpose v := by
    ext j i; induction i using Fin.lastCases with
    | last => change v j = Fin.lastCases (v j) _ (Fin.last 5); rw [Fin.lastCases_last]
    | cast i => simpa [appendCol] using congrFun (congrFun he i) j
  have hrpt := threeDual_maximal v (hrw ▸ Lift.transpose (Lift.sub hT id (otherLabels u)))
  obtain ⟨t,hv⟩ := encode v
  have matchRow : ∀ t : Fin 16, Repeated threeBlock.transpose (bits (n := 4) t) →
      ∃ w, bits (n := 4) t = bits (sixRow w) := by decide
  obtain ⟨w,hw⟩ := matchRow t (hv ▸ hrpt)
  refine ⟨w,P,hP,hT,fun i ↦ ⟨b i,hb.subset_ground (mem_range_self _),hid i⟩,fun j ↦ ?_⟩
  refine ⟨otherLabels u j,(hm.subset (hE (.inr j))).1,?_⟩
  ext i; induction i using Fin.lastCases with
  | last => change v j = Fin.lastCases (bits (sixRow w) j) (threeBlock.col j) (Fin.last 5); rw [Fin.lastCases_last]; exact congrFun (hv.trans hw) j
  | cast i => simpa [sixSeed] using congrFun (congrFun he i) j

/-- The six-row classification on a minimal mixed matroid. -/
theorem MinimalMixed.exceptional_of_rank_six (hm : MinimalMixed M) (hr : Regular M)
    (hs : rank M M.E ≤ 6) : HasExceptional M := by
  obtain ⟨K,hK,_⟩ := existsUnique_cycleMatroid k33
  obtain ⟨x,r,A,hx,hco,hA,he,hc,hk,_,hz⟩ := hm.ordinary_graft hr hK
  rcases four_or_ten hm hr hx.mem_ground hco hA he hc hK hk hz with ⟨R,l,hR,eq⟩|⟨j,a,b,hj,_,_,_,_,_,_,hcopy⟩
  · exact Or.inl ⟨R,hR,(full_minor_iff hR.1).mpr ⟨l,eq ▸ Matroid.IsMinor.refl⟩⟩
  have e : ((M.delete {x}).contract {j}) = (M.contract {j}).delete {x} :=
    (Matroid.contract_delete_comm M (disjoint_singleton_left.mpr hj.2)).symm
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp (e ▸ hcopy)
  obtain ⟨w,P,hP,ht,hi,hb⟩ := six_normalize hK hr hm.1 hs hj.1 ((full_minor_iff hK.1).mpr ⟨l,
    hl.trans (show ((M.contract {j}).delete {x}).IsMinor (M.contract {j}) from ⟨∅,{x},by simp⟩)⟩)
  exact (chart_six w hP ht hi hb).resolve_left hm.2.1

end SixNormalization

section DualReduction

open GroupOptimization.Splitter
open private display_dual dual_minor from GroupOptimization.Matroid.SplitterTheorem
open private conn_dual ten_display tenBlock model_display cols units from GroupOptimization.Matroid.R10R12

private theorem HasExceptional.of_minor {N : Matroid α} (hN : HasExceptional N) (h : N.IsMinor M) : HasExceptional M := by
  rcases hN with ⟨R,hR,l,hl⟩ | ⟨R,hR,l,hl⟩
  · exact Or.inl ⟨R,hR,l,hl.trans h⟩
  · exact Or.inr ⟨R,hR,l,hl.trans h⟩

private theorem HasExceptional.dual (h : HasExceptional M) : HasExceptional M.dual := by
  rcases h with ⟨R,hR,h⟩|⟨R,hR,h⟩
  · obtain ⟨l,hl⟩ := (full_minor_iff hR.1).mp h
    have hd := display_dual (ten_display hR l)
    rw [show tenBlock.transpose = tenBlock by decide] at hd
    have hrep : Represents (tableau tenBlock) R := (by decide : tenBinary = tableau tenBlock) ▸ hR.2
    have eq := model_minor_self hR.1 hrep hd
    exact Or.inl ⟨R,hR,(full_minor_iff hR.1).mpr ⟨_,eq ▸ dual_minor hl⟩⟩
  · obtain ⟨l,hl⟩ := (full_minor_iff hR.1).mp h
    have hD := model_display hR.1 hR.2 l (@finSumFinEquiv 6 6) (Equiv.refl (Fin 6)) r12Block (by
      rintro (i|j)
      · intro k; have h := (by decide : ∀ k i : Fin 6, tableau r12Block k ((@finSumFinEquiv 6 6) (.inl i)) =
          if k = i then 1 else 0) k i
        by_cases eq : k = i <;> simpa [cols,units,Pi.single_apply,eq] using h
      · decide +revert)
    have hd := display_dual hD
    rw [show r12Block.transpose = r12Block by decide] at hd
    have eq := model_minor_self hR.1 hR.2 hd
    exact Or.inr ⟨R,hR,(full_minor_iff hR.1).mpr ⟨_,eq ▸ dual_minor hl⟩⟩

theorem MinimalMixed.dual (hm : MinimalMixed M) : MinimalMixed M.dual := by
  refine ⟨conn_dual.mpr hm.1,hm.2.2.1,by simpa [Cographic] using hm.2.1,?_⟩
  intro N hN hc
  have hp : N.dual.IsStrictMinor M := Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨by simpa using dual_minor hN.isMinor,
    fun he ↦ hN.ne (by simpa using congrArg Matroid.dual he)⟩
  rcases hm.2.2.2 _ hp (conn_dual.mpr hc) with hg|hcg
  · exact Or.inr hg
  · exact Or.inl (by simpa [Cographic] using hcg)

private theorem r12_of_large_minimal
    (h : ∀ (α : Type) [Fintype α] (M : Matroid α), MinimalMixed M → Regular M →
      7 ≤ rank M M.E → 7 ≤ rank M.dual M.E → HasExceptional M) : R12MinorTheorem := by
  apply r12_of_exceptional_minors
  intro α _ M hr hc hg hcg
  obtain ⟨N,hN,hm⟩ := exists_minimalMixed hc hg hcg
  have hreg := regular_minor hr hN
  have hex : HasExceptional N := by
    by_cases h₁ : rank N N.E ≤ 6
    · exact hm.exceptional_of_rank_six hreg h₁
    by_cases h₂ : rank N.dual N.E ≤ 6
    · simpa using (HasExceptional.dual (hm.dual.exceptional_of_rank_six (regular_dual hreg) h₂))
    exact h α N hm hreg (by omega) (by omega)
  rcases HasExceptional.of_minor hex hN with ⟨R,hR,hc⟩ | ⟨R,hR,hc⟩
  · obtain ⟨l,hl⟩ := (full_minor_iff hR.1).mp hc; exact Or.inl ⟨R,l,hR,hl⟩
  · obtain ⟨l,hl⟩ := (full_minor_iff hR.1).mp hc; exact Or.inr ⟨R,l,hR,hl⟩

end DualReduction

section RootedConfigurations

open GroupOptimization.Splitter
open private Lift Cert Cert.direct Cert.dual Cert.test Cert.sound lift_display model_display cols units from GroupOptimization.Matroid.R10R12
open private stdCols from GroupOptimization.Matroid.SplitterTheorem
open private restriction_of_display atomV Ends activeV active_degree internalEdges endpoint_quotient shore_zero_at
  end_right endCol_left avoiding other_end atVertex from GroupOptimization.Matroid.TutteGraphic

variable {r : ℕ} {A : Matrix (Fin r) α F}

/-- A TU host admitting the columns of a numbered tableau also admits a TU
signing on that tableau, independently of the ambient row dimension. -/
private theorem lift_of_columns {s n : ℕ} {B : Mat F s n} (hr : Regular M) (hA : Represents A M)
    (T : (Fin s → F) →ₗ[F] (Fin r → F)) (hi : Function.Injective T)
    (hd : Function.Injective (tableau B).col) (hp : ∀ j, T ((tableau B).col j) ∈ A.col '' M.E) : Lift B := by
  obtain ⟨K,hK,_⟩ := exists_column_matroid (tableau B) univ
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp (restriction_of_display hK.2 hA T hi hd (fun j _ ↦ hp j))
  apply lift_display (regular_minor hr hl) (l := finSumFinEquiv.toEmbedding.trans l)
  apply model_display hK.1 hK.2 l finSumFinEquiv (Equiv.refl (Fin s)) B
  intro j i
  have h := congrFun (tableau_col_std B (finSumFinEquiv j)).symm i
  cases j with
  | inl j => simpa [stdCols,cols,units,Pi.single_apply,eq_comm] using h
  | inr j => simpa [stdCols,cols] using h

/-- Contract the graph away from three protected vertices. Every other
active component has a spoke to each of the protected vertices. -/
private theorem spokes_at (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M) (hs : 4 ≤ M.E.ncard)
    (p : Fin 3 ↪ Fin r) (hp : ∀ i, p i ∈ activeV M A)
    (w : Fin r) (hwact : w ∈ activeV M A) (hwp : w ∉ range p) :
    let S := internalEdges M A p
    ∃ (π : Fin r → Fin r) (L : (Fin r → F) →ₗ[F] (Fin r → F)), LinearMap.ker L = span F (A.col '' S) ∧
      (∀ u, L (atomV u) = atomV (π u)) ∧ (∀ u, (∀ j ∈ S, A u j = 0) → π u = u) ∧
      (∀ u, (∀ j ∈ S, A u j = 0) → ∀ v, π v = u → v = u) ∧ (∀ i, p i ≠ π w) ∧
      ∀ i, ∃ e ∈ M.E \ S, L (A.col e) = endCol (p i) (π w) := by
  classical
  intro S
  obtain ⟨π,L,hker,hatom,hmem⟩ := endpoint_quotient (S := S) (fun j hj ↦ he j hj.1)
  have fixed {u v} (hz : ∀ j ∈ S, A u j = 0) (hv : π v = u) : v = u := by
    by_contra hn; have eq := shore_zero_at hz (hmem v); rw [hv] at eq; exact end_right hn eq
  have fix {u} (hz : ∀ j ∈ S, A u j = 0) : π u = u := by
    by_contra hn; have eq := shore_zero_at hz (hmem u); rw [endCol_left (Ne.symm hn)] at eq; exact one_ne_zero eq
  have hzp (i) (j) (hj : j ∈ S) : A (p i) j = 0 := hj.2 i
  have hne (i) : p i ≠ π w := fun eq ↦ hwp ⟨i,(fixed (hzp i) eq.symm).symm⟩
  have maps (a b) : L (endCol a b) = endCol (π a) (π b) := by change L (atomV b - atomV a) = _; rw [map_sub,hatom,hatom]; rfl
  refine ⟨π,L,hker,hatom,fun _ h ↦ fix h,fun _ h _ hv ↦ fixed h hv,hne,?_⟩
  intro i
  let b := i+1; let d := i+2
  have hib : i ≠ b := (by decide : ∀ i : Fin 3, i ≠ i+1) i
  have hid : i ≠ d := (by decide : ∀ i : Fin 3, i ≠ i+2) i
  have hwa (j) : w ≠ p j := fun eq ↦ hwp ⟨j,eq.symm⟩
  have hpw := span_avoiding_two_vertices hA he hc (p.injective.ne hib) (p.injective.ne hid) (hwa b) (hwa d)
    (le_trans (by decide : 2 ≤ 3) (active_degree hc hs hA (hp i))) (le_trans (by decide : 2 ≤ 3) (active_degree hc hs hA hwact))
  let ℓ := (LinearMap.proj (π w)).comp L
  have hnon : ℓ (endCol (p i) w) ≠ 0 := by change L _ (π w) ≠ 0; rw [maps,fix (hzp i)]; exact end_right (hne i)
  obtain ⟨e,heE,hval⟩ : ∃ e ∈ avoiding M A (p b) (p d), ℓ (A.col e) ≠ 0 := by
    by_contra! hh; have hle : span F (A.col '' avoiding M A (p b) (p d)) ≤ LinearMap.ker ℓ := span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact hh j hj)
    exact hnon (hle hpw)
  have heS : e ∉ S := fun hh ↦ hval (congrFun (show A.col e ∈ LinearMap.ker L from hker.symm ▸ subset_span (mem_image_of_mem A.col hh)) _)
  have hpi : A (p i) e ≠ 0 := by
    intro h; apply heS; refine ⟨heE.1,fun j ↦ ?_⟩
    rcases (by decide : ∀ i j : Fin 3, j=i ∨ j=i+1 ∨ j=i+2) i j with h'|h'|h'
    · exact h' ▸ h
    · exact h' ▸ heE.2.1
    · exact h' ▸ heE.2.2
  obtain ⟨v,hv,heq⟩ := other_end he heE.1 hpi
  have hsame : π v = π w := by by_contra hh; apply hval; change L _ (π w) = 0; rw [heq,maps,fix (hzp i)]; simp [endCol,hne i,hh]
  exact ⟨e,⟨heE.1,heS⟩,by rw [heq,maps,fix (hzp i),hsame]⟩

end RootedConfigurations

section ColoredStar

open private Lift Cert Cert.dual Cert.test Cert.sound from GroupOptimization.Matroid.R10R12
open private Ends end_right endCol_left ends_symm atomV activeV neighbours neighbour_active
  rank_lt_active internalEdges other_end supportV pushV pushV_at pushV_endCol from GroupOptimization.Matroid.TutteGraphic

variable {r : ℕ} {A : Matrix (Fin r) α F}

private theorem marked_quad (z : Fin r → F) (g : Fin 4 ↪ Fin r)
    (hc : (supportV z).ncard = 4) (hz : ∀ i, z (g i) ≠ 0) :
    z = endCol (g 0) (g 1) + endCol (g 2) (g 3) := by
  have eq : range g = supportV z := eq_of_subset_of_ncard_le (by rintro _ ⟨i,rfl⟩; exact hz i)
    (by rw [hc,ncard_range_of_injective g.injective]; simp)
  funext u
  by_cases hu : u ∈ range g
  · obtain ⟨i,rfl⟩ := hu
    have hone := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (hz i)
    rw [hone]; fin_cases i <;> simp [endCol,g.injective.eq_iff]
  have off (i : Fin 4) : g i ≠ u := fun h ↦ hu ⟨i,h⟩
  have hzero : z u = 0 := not_not.mp (fun hn ↦ hu (eq.symm ▸ hn))
  simp [hzero,endCol,off]

private theorem pushV_injective {n : ℕ} (e : Fin n ↪ Fin r) : Function.Injective (pushV e) :=
  fun a b eq ↦ funext fun i ↦ (pushV_at e a i).symm.trans ((congrFun eq (e i)).trans (pushV_at e b i))

/-- K₂,₃ together with the graft on one hub and its three neighbors
is the dual Fano configuration. -/
private theorem no_star_display (hr : Regular M) (hA : Represents A M) (g : Fin 5 ↪ Fin r)
    (h₀ : ∀ i : Fin 3, endCol (g 0) (g i.succ.succ) ∈ A.col '' M.E)
    (h₁ : ∀ i : Fin 3, endCol (g 1) (g i.succ.succ) ∈ A.col '' M.E)
    (hx : endCol (g 0) (g 2) + endCol (g 3) (g 4) ∈ A.col '' M.E) : False := by
  let U : Mat F 5 4 := bitColumns ![5,9,17,6]
  let B : Mat F 4 3 := bitColumns ![11,13,7]
  let D : Mat F 5 7 := bitColumns ![5,9,17,6,10,18,29]
  have cols : U * tableau B = D := by decide
  have cases' : ∀ j, (∃ i : Fin 3, D.col j = endCol 0 i.succ.succ) ∨
      (∃ i : Fin 3, D.col j = endCol 1 i.succ.succ) ∨ D.col j = endCol 0 2 + endCol 3 4 := by decide
  have hl := lift_of_columns hr hA ((pushV g).comp U.mulVecLin) ((pushV_injective g).comp
    (inj_of_left_inverse_matrix (U := U) (V := bitColumns ![0,9,1,2,4]) (by decide)))
    (B := B) (by intro i j; exact (by decide : ∀ i j, (tableau B).col i = (tableau B).col j → i = j) i j)
    (by intro j
        change pushV g ((U * tableau B).col j) ∈ _
        rw [cols]
        rcases cases' j with ⟨i,h⟩|⟨i,h⟩|h
        · rw [h,pushV_endCol]; exact h₀ i
        · rw [h,pushV_endCol]; exact h₁ i
        · rw [h,map_add,pushV_endCol,pushV_endCol]; exact hx)
  let c : Cert 4 3 := Cert.dual [] ![0,1,2] ![3,2,1,0]
  exact Bool.noConfusion ((by decide : Cert.test B c = true).symm.trans (Cert.sound hl c))

/-- All four colored vertices cannot be a cubic vertex and its three
neighbors. Contract off the leaves, retaining a second hub. -/
private theorem no_colored_cubic (hr : Regular M) {x : α} (hx : x ∈ M.E)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hc : KConnected 3 (M.delete {x}))
    (hn : 4 ≤ (M.delete {x}).E.ncard) (hrank : 5 ≤ rank (M.delete {x}) (M.delete {x}).E)
    (hfour : (supportV (A.col x)).ncard = 4) (v : Fin r) (p : Fin 3 ↪ Fin r)
    (hp : range p = neighbours (M.delete {x}) A v)
    (hv : A v x ≠ 0) (hpz : ∀ i, A (p i) x ≠ 0) : False := by
  let N := M.delete {x}
  let hN := represents_delete hA {x}
  have hnb (i) : p i ∈ neighbours N A v := hp ▸ mem_range_self _
  have hact (i) := neighbour_active (hnb i)
  have hoff : v ∉ range p := fun ⟨i,h⟩ ↦ (hnb i).1 h.symm
  let q : Fin 4 ↪ Fin r := ⟨Fin.cons v p,Fin.cons_injective_iff.mpr ⟨hoff,p.injective⟩⟩
  have hcq : ∀ i, A (q i) x ≠ 0 := Fin.cases hv hpz
  have hquad := marked_quad (A.col x) q hfour hcq
  have hmore : ¬ activeV N A ⊆ range q := by
    have h : rank N N.E < (activeV N A).ncard := rank_lt_active hN he (hact 0)
    change 5 ≤ rank N N.E at hrank
    intro hsub
    have hh := (ncard_le_ncard hsub).trans_eq (ncard_range_of_injective q.injective)
    simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    omega
  obtain ⟨w,hw,hwq⟩ := not_subset.mp hmore
  have hwp : w ∉ range p := fun ⟨i,h⟩ ↦ hwq ⟨i.succ,by simpa [q] using h⟩
  have hwv : w ≠ v := fun e ↦ hwq ⟨0,e.symm⟩
  let S := internalEdges N A p
  obtain ⟨π,L,hker,hat,fix,rigid,hoffh,spoke⟩ := spokes_at hN he hc hn p hact w hw hwp
  have zp (i : Fin 3) (j) (hj : j ∈ S) : A (p i) j = 0 := hj.2 i
  have zv (j) (hj : j ∈ S) : A v j = 0 := by
    by_contra hi
    obtain ⟨u,hu,e⟩ := other_end he hj.1 hi
    obtain ⟨i,rfl⟩ := hp.symm ▸ (show u ∈ neighbours N A v from ⟨hu,j,hj.1,e⟩)
    exact end_right hu ((congrFun e (p i)).symm.trans (zp i j hj))
  have hvh : π w ≠ v := fun h ↦ hwv (rigid v zv w h)
  let q' : Fin 4 ↪ Fin r := ⟨Fin.cons (π w) p,Fin.cons_injective_iff.mpr ⟨fun ⟨i,h⟩ ↦ hoffh i h,p.injective⟩⟩
  have hvq : v ∉ range q' := by
    change v ∉ range (Fin.cons (π w) p); rw [Fin.range_cons]; exact fun h ↦ h.elim (Ne.symm hvh) hoff
  let g : Fin 5 ↪ Fin r := ⟨Fin.cons v q',Fin.cons_injective_iff.mpr ⟨hvq,q'.injective⟩⟩
  have gg (i : Fin 3) : g i.succ.succ = p i := by simp [g,q']
  have gh : g 1 = π w := rfl
  have gv : g 0 = v := rfl
  let P : Matrix (Fin r) α F := fun i j ↦ L (A.col j) i
  have hP : Represents P (M.contract S) := contracted_by hA (S := S) (fun _ h ↦ h.1.1) L hker
  have mapE (a b) : L (endCol a b) = endCol (π a) (π b) := by
    change L (atomV b - atomV a) = _; rw [map_sub,hat,hat]; rfl
  apply no_star_display (regular_minor hr (show (M.contract S).IsMinor M from ⟨S,∅,by simp⟩)) hP g
  · intro i; obtain ⟨j,hj,heq⟩ := (hnb i).2
    refine ⟨j,⟨hj.1,fun h ↦ end_right (hnb i).1 ((congrFun heq _).symm.trans (zp i j h))⟩,?_⟩
    change L (A.col j) = _; rw [heq,mapE,fix v zv,fix (p i) (zp i),gv,gg]
  · intro i; obtain ⟨j,hj,h⟩ := spoke i
    exact ⟨j,⟨hj.1.1,hj.2⟩,h.trans ((ends_symm ..).trans (by rw [gh,gg]))⟩
  · refine ⟨x,⟨hx,fun h ↦ h.1.2 rfl⟩,?_⟩
    change L (A.col x) = _
    change A.col x = endCol v (p 0) + endCol (p 1) (p 2) at hquad
    rw [hquad,map_add,mapE,mapE,fix v zv,fix (p 0) (zp 0),fix (p 1) (zp 1),fix (p 2) (zp 2)]
    rfl

end ColoredStar

section VertexGraph

open private end_chain ends_symm Ends other_end end_right endCol_left activeV active_degree atVertex
  avoiding neighbours from GroupOptimization.Matroid.TutteGraphic

variable {r : ℕ} {A : Matrix (Fin r) α F}

/-- The simple graph of the incidence columns on a selected set of labels. -/
private def edgeGraph (A : Matrix (Fin r) α F) (S : Set α) : SimpleGraph (Fin r) where
  Adj u v := u ≠ v ∧ endCol u v ∈ A.col '' S
  symm := ⟨fun u v h ↦ ⟨h.1.symm,ends_symm u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem graph_span {S : Set α} (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b) (a b : Fin r) :
    (edgeGraph A S).Reachable a b ↔ endCol a b ∈ span F (A.col '' S) := by
  classical
  let G := edgeGraph A S
  constructor
  · rintro ⟨p⟩
    induction p with
    | @nil u => rw [show endCol u u = 0 by ext k; simp [endCol]]; exact zero_mem _
    | cons h _ ih => exact end_chain .. ▸ add_mem (subset_span h.2) ih
  intro hm; by_contra h
  let c (v : Fin r) : F := if G.Reachable a v then 1 else 0
  let l := dotProductEquiv F (Fin r) c
  have grad (u v : Fin r) : l (endCol u v) = c v - c u := by
    change c ⬝ᵥ endCol u v = _
    simp only [dotProduct,endCol,mul_sub,Finset.sum_sub_distrib,mul_ite]; simp
  have hk : span F (A.col '' S) ≤ LinearMap.ker l := by
    apply span_le.mpr; rintro _ ⟨j,hj,rfl⟩
    obtain ⟨u,v,hjv⟩ := he j hj
    change l (A.col j) = 0
    rw [hjv,grad,sub_eq_zero]
    by_cases huv : u = v
    · rw [huv]
    have hv : G.Adj u v := ⟨huv,j,hj,hjv⟩
    have iff' : G.Reachable a v ↔ G.Reachable a u := ⟨fun p ↦ p.trans hv.reachable.symm,fun p ↦ p.trans hv.reachable⟩
    simp [c,iff']
  have val := hk hm
  change l (endCol a b) = 0 at val
  simpa [grad,c,show ¬ G.Reachable a b from h] using val

/-- A cut of the vertices met by two active vertices has an ordinary edge
crossing it even after avoiding two specified other vertices. -/
private theorem cross_away (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) {a b i k : Fin r} (ha : a ∈ activeV M A) (hb : b ∈ activeV M A)
    (hai : a ≠ i) (hak : a ≠ k) (hbi : b ≠ i) (hbk : b ≠ k)
    (U : Set (Fin r)) (hUa : a ∈ U) (hUb : b ∉ U) :
    ∃ u ∈ U, ∃ v ∉ U, u ≠ i ∧ u ≠ k ∧ v ≠ i ∧ v ≠ k ∧ v ∈ neighbours M A u := by
  let S := avoiding M A i k
  have hR := (graph_span (A := A) (S := S) (fun j hj ↦ he j hj.1) a b).mpr
    (span_avoiding_two_vertices hA he hc hai hak hbi hbk
      ((by decide : 2 ≤ 3).trans (active_degree hc hn hA ha)) ((by decide : 2 ≤ 3).trans (active_degree hc hn hA hb)))
  have cross {a b} (p : (edgeGraph A S).Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
      ∃ u ∈ U, ∃ v ∉ U, (edgeGraph A S).Adj u v := by
    induction p with
    | nil => exact (hb ha).elim
    | @cons a b c edge p ih => by_cases hbU : b ∈ U; exact ih hbU hb; exact ⟨a,ha,b,hbU,edge⟩
  obtain ⟨u,hu,v,hv,huv,j,hj,hcol⟩ := cross hR.some hUa hUb
  have hnzu : A u j ≠ 0 := by change A.col j u ≠ 0; rw [hcol,endCol_left huv]; exact one_ne_zero
  have hnzv : A v j ≠ 0 := by change A.col j v ≠ 0; rw [hcol]; exact end_right huv
  exact ⟨u,hu,v,hv,fun e ↦ hnzu (e ▸ hj.2.1),fun e ↦ hnzu (e ▸ hj.2.2),
    fun e ↦ hnzv (e ▸ hj.2.1),fun e ↦ hnzv (e ▸ hj.2.2),huv,j,hj.1,hcol⟩

/-- When a minor avoids the star of a vertex, every edge at that vertex
may individually be deleted or contracted while retaining the minor. -/
private theorem copies_off_star {β : Type} {K : Matroid β} {v : Fin r} {j : α}
    (hA : Represents A M) (he : Ends M A) (hj : j ∈ atVertex M A v)
    (hk : HasMinorCopy (M.delete (atVertex M A v)) K) :
    HasMinorCopy (M.delete {j}) K ∧ HasMinorCopy (M.contract {j}) K := by
  let S := atVertex M A v
  obtain ⟨l,hl⟩ := hk
  have hd : M.delete S = (M.delete {j}).delete S := by rw [Matroid.delete_delete,union_eq_right.mpr (singleton_subset_iff.mpr hj)]
  obtain ⟨u,hvu,heq⟩ := other_end he hj.1 hj.2
  let T := mergeVertices v u
  let B : Matrix (Fin r) α F := fun i k ↦ T (A.col k) i
  have hB : Represents B (M.contract {j}) := graft_contract_rep hA hj.1 hvu heq
  have hsame : M.delete S = (M.contract {j}).delete S := by
    apply Matroid.ext_indep
    · simp only [Matroid.delete_ground,Matroid.contract_ground,sdiff_sdiff]
      rw [union_eq_right.mpr (singleton_subset_iff.mpr (show j ∈ S from hj))]
    intro X hX
    have h₁ := represents_delete hA S
    have h₂ := represents_delete hB S
    have hX' : X ⊆ ((M.contract {j}).delete S).E := fun k hk ↦ ⟨⟨(hX hk).1,fun e ↦ (hX hk).2 (e ▸ hj)⟩,(hX hk).2⟩
    rw [h₁ X hX,h₂ X hX']
    have eq : EqOn A.col B.col X := fun k hk ↦ by
      change A.col k = mergeVertices v u (A.col k)
      have hz : A.col k v = 0 := not_not.mp (fun hn ↦ (hX hk).2 ⟨(hX hk).1,hn⟩)
      simp [mergeVertices,Matrix.col_apply] at hz ⊢; simp [hz]
    exact ⟨fun h ↦ h.congr eq,fun h ↦ h.congr eq.symm⟩
  exact ⟨⟨l,hl.trans (hd ▸ (show ((M.delete {j}).delete S).IsMinor (M.delete {j}) from ⟨∅,S,by simp⟩))⟩,
    ⟨l,hl.trans (hsame ▸ (show ((M.contract {j}).delete S).IsMinor (M.contract {j}) from ⟨∅,S,by simp⟩))⟩⟩

end VertexGraph

section ExteriorVertices

open private Ends supportV atVertex neighbours neighbour_active activeV active_degree card_neighbours
  neighbour_symm neighbour_star endCol_inj_left ends_symm rank_lt_active from GroupOptimization.Matroid.TutteGraphic

variable {r : ℕ} {A : Matrix (Fin r) α F} {x : α} {K : Matroid (Fin 9)}

private theorem three_neighbours {u v : Fin r} (hv : v ∈ neighbours (M.delete {x}) A u)
    (h : ∀ j ∈ (M.delete {x}).E, A.col j = endCol u v →
      A v x ≠ 0 ∧ ∃ (p q : α) (a b : Fin r), p ≠ q ∧ p ≠ j ∧ q ≠ j ∧ a ≠ b ∧
        A a x ≠ 0 ∧ A b x ≠ 0 ∧ A.col p = endCol v a ∧ A.col q = endCol v b ∧
        atVertex (M.delete {x}) A v = {j,p,q}) :
    A v x ≠ 0 ∧ ∃ a b, a ≠ b ∧ A a x ≠ 0 ∧ A b x ≠ 0 ∧
      neighbours (M.delete {x}) A v = {u,a,b} := by
  obtain ⟨hne,j,hj,hjcol⟩ := hv
  obtain ⟨hvc,p,q,a,b,_,_,_,hab,ha,hb,hp,hq,hstar⟩ := h j hj hjcol
  refine ⟨hvc,a,b,hab,ha,hb,?_⟩
  have hp' : p ∈ atVertex (M.delete {x}) A v := hstar ▸ (by simp : p ∈ ({j,p,q} : Set _))
  have hq' : q ∈ atVertex (M.delete {x}) A v := hstar ▸ (by simp : q ∈ ({j,p,q} : Set _))
  have hne' {e t} (h : e ∈ atVertex (M.delete {x}) A v) (hh : A.col e = endCol v t) : v ≠ t := by
    rintro rfl; exact h.2 (by change A.col e v = 0; rw [hh]; simp [endCol])
  ext w; constructor
  · intro hw; obtain ⟨e,he',eq⟩ := neighbour_star hw; rw [hstar] at he'
    rcases he' with h|h|h
    · obtain rfl : e = j := h; exact Or.inl (endCol_inj_left v (eq.symm.trans (hjcol.trans (ends_symm ..))))
    · obtain rfl : e = p := h; exact Or.inr (Or.inl (endCol_inj_left v (eq.symm.trans hp)))
    obtain rfl : e = q := h; exact Or.inr (Or.inr (endCol_inj_left v (eq.symm.trans hq)))
  rintro (h|h|h)
  · obtain rfl : w = u := h; exact ⟨hne.symm,j,hj,hjcol.trans (ends_symm ..)⟩
  · obtain rfl : w = a := h; exact ⟨hne' hp' hp,p,hp'.1,hp⟩
  obtain rfl : w = b := h; exact ⟨hne' hq' hq,q,hq'.1,hq⟩

/-- If removing a vertex star preserves K₃,₃, the vertex is colored cubic.
Precisely two of its neighbors are colored. -/
private theorem exterior_vertex (hm : MinimalMixed M) (hr : Regular M) (hx : x ∈ M.E) (hnc : ¬ M.IsColoop x)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hc : KConnected 3 (M.delete {x}))
    (hfour : (supportV (A.col x)).ncard = 4) (hrank : 5 ≤ rank (M.delete {x}) (M.delete {x}).E)
    (hK : IsCycleMatroid k33 K) {v : Fin r} (hv : v ∈ activeV (M.delete {x}) A)
    (havoid : HasMinorCopy ((M.delete {x}).delete (atVertex (M.delete {x}) A v)) K) :
    A v x ≠ 0 ∧ ∃ u a b, A u x = 0 ∧ a ≠ b ∧ A a x ≠ 0 ∧ A b x ≠ 0 ∧
      neighbours (M.delete {x}) A v = {u,a,b} := by
  classical
  let N := M.delete {x}; let C := supportV (A.col x); let D := activeV N A
  let V := neighbours N A v
  have hd := represents_delete hA {x}
  have hN : 4 ≤ N.E.ncard := by
    have h₁ := copy_size hK.1 havoid
    have h₂ := ncard_le_ncard (sdiff_subset : (N.delete (atVertex N A v)).E ⊆ N.E)
    exact (show 4 ≤ 9 by decide).trans (h₁.trans h₂)
  have hdeg : 3 ≤ V.ncard := by change 3 ≤ (neighbours N A v).ncard; rw [card_neighbours hd he hc hN]; exact active_degree hc hN hd hv
  have results (u t : Fin r) (hu : A u x = 0) (ht : t ∈ neighbours N A u) (hvt : v = t ∨ v = u) :
      A t x ≠ 0 ∧ ∃ a b, a ≠ b ∧ A a x ≠ 0 ∧ A b x ≠ 0 ∧ neighbours N A t = {u,a,b} := by
    apply three_neighbours ht
    intro j hj hcol
    have hju : A u j ≠ 0 := by change A.col j u ≠ 0; rw [hcol,GraphicMatroids.endCol]; simp [ht.1,Ne.symm ht.1]
    have hjt : A t j ≠ 0 := by change A.col j t ≠ 0; rw [hcol,GraphicMatroids.endCol]; simp [ht.1,Ne.symm ht.1]
    have hs : j ∈ atVertex N A v := ⟨hj,hvt.elim (fun e ↦ e ▸ hjt) (fun e ↦ e ▸ hju)⟩
    have hk := copies_off_star hd he hs havoid
    have cut := noLargeTwoCut_delete_or_contract hc hj
    have hn := cut.resolve_right (fun h ↦ (contract_colors hm hA hx hnc he hc hfour.ge hj ht.1 hcol hK hk.2 h).1 hu)
    exact uncoloured_neighbour hm hx hc hA he hfour.ge hj ht.1 hcol hu hK hk.1 hn
  have hvc : A v x ≠ 0 := by
    intro hzero
    have around (w) (hw : w ∈ V) := results v w hzero hw (Or.inr rfl)
    have sub : V ⊆ C := fun w hw ↦ (around w hw).1
    have rem : (C \ V).ncard ≤ 1 := by have h := ncard_sdiff_add_ncard_of_subset sub; change C.ncard = 4 at hfour; omega
    have hp : ∃ p ∈ C, C \ V ⊆ {p} := by
      by_cases h : (C \ V).Nonempty
      · obtain ⟨p,hp⟩ := h
        exact ⟨p,hp.1,fun t ht ↦ (ncard_le_one_iff_subsingleton.mp rem) ht hp⟩
      · obtain ⟨p,hp⟩ := (ncard_pos C.toFinite).mp (by change C.ncard = 4 at hfour; omega)
        exact ⟨p,hp,fun _ h' ↦ (h ⟨_,h'⟩).elim⟩
    obtain ⟨p,hp,hrem⟩ := hp
    have out : ¬ D ⊆ insert v C := by
      intro hsub
      have h := ncard_le_ncard hsub
      rw [ncard_insert_of_notMem (fun h ↦ h hzero : v ∉ C)] at h
      have h' : rank N N.E < D.ncard := rank_lt_active hd he hv
      change C.ncard = 4 at hfour; change 5 ≤ rank N N.E at hrank; omega
    obtain ⟨w,hw,hwu⟩ := not_subset.mp out
    have hvp : v ≠ p := fun eq ↦ hp (eq ▸ hzero)
    have hwp : w ≠ p := fun eq ↦ hwu (Or.inr (eq ▸ hp))
    obtain ⟨s,hs,t,ht,_,_,htp,_,hst⟩ := cross_away hd he hc hN hv hw hvp hvp hwp hwp
      (insert v V) (mem_insert ..) (fun h ↦ hwu ((insert_subset_insert sub) h))
    rcases hs with h | h
    · subst s; exact ht (Or.inr hst)
    obtain ⟨_,a,b,_,ha,hb,eq⟩ := around s h
    rw [eq] at hst
    rcases hst with eq|eq|eq
    · exact ht (Or.inl eq)
    · exact htp (hrem ⟨eq ▸ ha,fun h ↦ ht (Or.inr h)⟩)
    · exact htp (hrem ⟨eq ▸ hb,fun h ↦ ht (Or.inr h)⟩)
  refine ⟨hvc,?_⟩
  by_cases all : V ⊆ C
  · have vl : v ∉ V := fun h ↦ h.1 rfl
    have hle := ncard_le_ncard (show insert v V ⊆ C from insert_subset hvc all)
    rw [ncard_insert_of_notMem vl] at hle
    have hv3 : V.ncard = 3 := by change C.ncard = 4 at hfour; omega
    let e := (Fintype.equivFinOfCardEq (show Fintype.card V = 3 by rwa [← Nat.card_eq_fintype_card])).symm
    let p := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
    have hp : range p = V := by ext w; exact ⟨fun ⟨i,h⟩ ↦ h ▸ (e i).2,fun h ↦ ⟨e.symm ⟨w,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
    exact (no_colored_cubic hr hx hA he hc hN hrank hfour v p hp hvc (fun i ↦ all ((e i).2))).elim
  obtain ⟨u,hu,hu'⟩ := not_subset.mp all
  have hz := not_not.mp hu'
  obtain ⟨_,a,b,hab,ha,hb,eq⟩ := results u v hz (neighbour_symm.mp hu) (Or.inl rfl)
  exact ⟨u,a,b,hz,hab,ha,hb,eq⟩

end ExteriorVertices

section GraphModels

open GroupOptimization.Polyhedra (Digraph)
open private Ends atVertex active_stars_inj other_end endCol_left end_right ends_symm
  SeriesFamily.belongs_ends endpoint_quotient atomV ker_contract_rep from GroupOptimization.Matroid.TutteGraphic
open private indexed_indep from GroupOptimization.Matroid.R10R12

variable {r : ℕ} {A : Matrix (Fin r) α F} {K : Matroid (Fin 9)}

/-- Recover K₃,₃'s six vertices in any endpoint representation of its
labelled cycle matroid. The six stars are intrinsic nonseparating cocircuits. -/
private theorem k33_vertices {B : Matrix (Fin r) (Fin 9) F} (hK : IsCycleMatroid k33 K)
    (hB : Represents B K) (he : Ends K B) : ∃ g : Fin 6 ↪ Fin r,
      ∀ j, B.col j = endCol (g (k33.tail j)) (g (k33.head j)) := by
  let D := k33.incidence.map (fun z ↦ (z : F))
  have endD : ∀ j, D.col j = endCol (k33.tail j) (k33.head j) := by decide
  have hd : Represents D K := hK.2
  have de : Ends K D := fun j _ ↦ ⟨_,_,endD j⟩
  have hn : 4 ≤ K.E.ncard := by simp [hK.1,Nat.card_eq_fintype_card]
  have hc := three_connected hK
  choose t h hh using fun j ↦ he j (hK.1 ▸ mem_univ _)
  have hact (i : Fin 6) : (atVertex K D i).Nonempty := by
    let j := (![0,3,6,0,1,2] : Fin 6 → Fin 9) i
    have hj := (by decide : ∀ i, D i ((![0,3,6,0,1,2] : Fin 6 → Fin 9) i) ≠ 0) i
    exact ⟨j,hK.1 ▸ mem_univ _,hj⟩
  choose f hf using fun i ↦ nonseparating_cocircuit_is_star hB t h (fun j _ ↦ hh j)
    (active_star_cocircuit hd de hc hn (hact i)) (delete_vertex_star_connected hd de hc hn i)
  let g : Fin 6 ↪ Fin r := ⟨f,fun i j eq ↦ active_stars_inj hd de hc hn (hact i)
    ((hf i).trans ((congrArg (atVertex K B) eq).trans (hf j).symm))⟩
  refine ⟨g,fun j ↦ ?_⟩
  have act (i) (hi : D i j ≠ 0) : B (g i) j ≠ 0 := by
    have hz : j ∈ atVertex K D i := ⟨hK.1 ▸ mem_univ _,hi⟩
    rw [hf i] at hz; exact hz.2
  have diff := (by decide : ∀ j, k33.tail j ≠ k33.head j) j
  obtain ⟨v,hv,e⟩ := other_end he (hK.1 ▸ mem_univ j)
    (act _ ((by decide : ∀ j, D (k33.tail j) j ≠ 0) j))
  have hv' := (SeriesFamily.belongs_ends hv).mp (e ▸ act _ ((by decide : ∀ j, D (k33.head j) j ≠ 0) j) :
    endCol (g (k33.tail j)) v (g (k33.head j)) ≠ 0)
  rwa [← hv'.resolve_left (g.injective.ne diff.symm)] at e

private abbrev leftCorner (i : Fin 3) : Fin 6 := Fin.castAdd 3 i
private abbrev rightCorner (i : Fin 3) : Fin 6 := Fin.natAdd 3 i
private def gridEdge : Fin 3 → Fin 3 → Fin 9 := ![![0,1,2],![3,4,5],![6,7,8]]

/-- Six disjoint connected sets and their nine contacts in the original
graph. The vertex map is constant along each contracted edge. -/
private theorem k33_contacts (hA : Represents A M) (he : Ends M A) (hK : IsCycleMatroid k33 K)
    (hk : HasMinorCopy M K) :
    ∃ (C : Set α) (π : Fin r → Fin r) (g : Fin 6 ↪ Fin r) (s t : Fin 3 → Fin 3 → Fin r),
      C ⊆ M.E ∧ (∀ u, (edgeGraph A C).Reachable u (π u)) ∧
      (∀ u v, (edgeGraph A C).Reachable u v → π u = π v) ∧
      (∀ i j, π (s i j) = g (leftCorner i) ∧ π (t i j) = g (rightCorner j) ∧
        (edgeGraph A M.E).Adj (s i j) (t i j)) := by
  classical
  obtain ⟨l,hl⟩ := (full_minor_iff hK.1).mp hk
  obtain ⟨C,D,hC,_,_,eq⟩ := hl.exists_eq_contract_delete_disjoint
  obtain ⟨π,L,hker,hat,hm⟩ := endpoint_quotient (S := C) (fun j hj ↦ he j (hC hj))
  let H := K.mapEmbedding l
  let B : Matrix (Fin r) α F := fun i j ↦ L (A.col j) i
  have hcB : Represents B (M.contract C) := ker_contract_rep hA C hC L hker
  have hB : Represents B H := by change Represents B (K.mapEmbedding l); rw [eq]; exact represents_delete hcB D
  have hE (j) : l j ∈ H.E := by change l j ∈ l '' K.E; exact ⟨j,hK.1 ▸ mem_univ _,rfl⟩
  have orig (j) : l j ∈ M.E := hl.subset (hE j)
  have hK' : Represents (B.submatrix id l) K := by
    intro S hS
    have hsub : l '' S ⊆ H.E := image_mono hS
    rw [← Matroid.map_image_indep_iff (f := l) (hf := l.injective.injOn) hS,show K.map l l.injective.injOn = H from rfl,
      hB _ hsub,indexed_indep]
    rfl
  have maps (u v) : L (endCol u v) = endCol (π u) (π v) := by
    change L (atomV v - atomV u) = _; rw [map_sub,hat,hat]; rfl
  choose a b hab using fun j ↦ he (l j) (orig j)
  have ends (j) : (B.submatrix id l).col j = endCol (π (a j)) (π (b j)) :=
    (congrArg L (hab j)).trans (maps ..)
  obtain ⟨g,hg⟩ := k33_vertices hK hK' (fun j _ ↦ ⟨_,_,ends j⟩)
  have pick (i j : Fin 3) : ∃ a b, π a = g (leftCorner i) ∧ π b = g (rightCorner j) ∧
      (edgeGraph A M.E).Adj a b := by
    let k := gridEdge i j
    have ht := (by decide : ∀ i j, k33.tail (gridEdge i j) = leftCorner i) i j
    have hh := (by decide : ∀ i j, k33.head (gridEdge i j) = rightCorner j) i j
    have eq' := (ends k).symm.trans (hg k)
    rw [show k33.tail k = _ from ht,show k33.head k = _ from hh] at eq'
    have hd : g (leftCorner i) ≠ g (rightCorner j) := g.injective.ne ((by decide : ∀ i j, leftCorner i ≠ rightCorner j) i j)
    have hne : π (a k) ≠ π (b k) := by rintro h; have hz := congrFun eq' (g (leftCorner i)); rw [h,endCol_left hd] at hz; simpa [endCol] using hz
    have left := (SeriesFamily.belongs_ends hne).mp (eq'.symm ▸ (show endCol (g (leftCorner i)) (g (rightCorner j)) (g (leftCorner i)) ≠ 0 by rw [endCol_left hd]; decide))
    have right := (SeriesFamily.belongs_ends hne).mp (eq'.symm ▸ end_right hd)
    have ab : (edgeGraph A M.E).Adj (a k) (b k) := ⟨fun e ↦ hne (congrArg π e),l k,orig k,hab k⟩
    rcases left with h|h
    · exact ⟨_,_,h.symm,(right.resolve_left (fun h' ↦ hd (h.trans h'.symm))).symm,ab⟩
    · exact ⟨_,_,h.symm,(right.resolve_right (fun h' ↦ hd (h.trans h'.symm))).symm,ab.symm⟩
  choose s t hs using pick
  have endpoint (j) (hj : j ∈ C) := he j (hC hj)
  refine ⟨C,π,g,s,t,hC,fun u ↦ (graph_span endpoint ..).mpr (hm u),?_,hs⟩
  intro u v h
  have hz : L (endCol u v) = 0 := LinearMap.mem_ker.mp (by rw [hker]; exact (graph_span endpoint ..).mp h)
  rw [maps] at hz
  by_contra hn
  exact end_right hn (congrFun hz _)

end GraphModels

section Subdivisions

open SimpleGraph

/-- Paths run from each of the three left corners to each of the three
right corners. Only the internal vertices are stored in the lists. -/
private structure Grid {V : Type} (G : SimpleGraph V) where
  corner : Fin 6 ↪ V
  inside : Fin 3 → Fin 3 → List V
  chain : ∀ i j, List.IsChain G.Adj (corner (leftCorner i) :: inside i j ++ [corner (rightCorner j)])
  nodup : ∀ i j, (inside i j).Nodup
  off : ∀ i j z, z ∈ inside i j → z ∉ range corner
  unique : ∀ i j k l z, z ∈ inside i j → z ∈ inside k l → i = k ∧ j = l

private def Grid.vertices {V : Type} {G : SimpleGraph V} (T : Grid G) : Set V :=
  range T.corner ∪ {z | ∃ i j, z ∈ T.inside i j}

private theorem geodesic_at {V : Type} {G : SimpleGraph V} {a b z : V} {p : G.Walk a b}
    (hp : p.length = G.dist a b) (hz : z ∈ p.support) :
    G.dist a z + G.dist z b = G.dist a b := by
  classical
  rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hz),
    ← length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hz),← Walk.length_append,p.take_spec]; exact hp

/-- Shortest paths from a median to three prescribed vertices are disjoint
away from the median. If two met again, moving their common start to the
meeting point would strictly lower the sum of the three distances. -/
private theorem three_arms {V : Type} [Fintype V] (G : SimpleGraph V) (t : Fin 3 → V)
    (hr : ∀ i, G.Reachable (t 0) (t i)) :
    ∃ (u : V) (p : ∀ i, G.Walk u (t i)), (∀ i, (p i).IsPath) ∧
      ∀ i j z, z ∈ (p i).support.tail → z ∈ (p j).support.tail → i = j := by
  classical
  let S := Finset.univ.filter (G.Reachable (t 0))
  let d (z : V) := ∑ i, G.dist z (t i)
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image S d ⟨t 0,by simp [S,Reachable.refl]⟩
  have hu' : G.Reachable (t 0) u := (Finset.mem_filter.mp hu).2
  choose p hp using fun i ↦ (hu'.symm.trans (hr i)).exists_walk_length_eq_dist
  have path (i) := (p i).isPath_of_length_eq_dist (hp i)
  refine ⟨u,p,path,?_⟩
  intro i j z hi hj
  by_contra hne
  have hni := (path i).support_nodup
  have off : u ∉ (p i).support.tail := (List.nodup_cons.mp ((p i).cons_tail_support.symm ▸ hni)).1
  have h₁ := (p i).support.tail_subset hi; have h₂ := (p j).support.tail_subset hj
  have hru := (p i).reachable_of_mem_support (p i).start_mem_support h₁
  have hpos := hru.pos_dist_of_ne (fun e ↦ off (e ▸ hi))
  have hi' := geodesic_at (hp i) h₁; have hj' := geodesic_at (hp j) h₂
  have tri (k : Fin 3) := hru.symm.dist_triangle_left (t k)
  rw [show G.dist z u = G.dist u z from G.dist_comm] at tri
  have hm := hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu'.trans hru⟩)
  simp only [d,Fin.sum_univ_three] at hm
  have h₀ := tri 0; have h₁ := tri 1; have h₂ := tri 2
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl|rfl|rfl <;> first | exact hne rfl | omega

private theorem arms_chain {V : Type} {G H : SimpleGraph V} (hle : G ≤ H)
    {u v a b : V} (p : G.Walk u a) (q : G.Walk v b) (hab : H.Adj a b) :
    List.IsChain H.Adj (u :: (p.support.tail ++ q.support.tail.reverse) ++ [v]) := by
  have eq : u :: (p.support.tail ++ q.support.tail.reverse) ++ [v] = p.support ++ q.support.reverse := calc
    _ = (u :: p.support.tail) ++ (v :: q.support.tail).reverse := by simp only [List.reverse_cons, List.cons_append, List.append_assoc]
    _ = _ := by rw [p.cons_tail_support,q.cons_tail_support]
  rw [eq,List.isChain_append]
  refine ⟨p.isChain_adj_support.imp hle,?_,?_⟩
  · rw [← q.support_reverse]; exact q.reverse.isChain_adj_support.imp hle
  · intro x hx y hy
    have xx : x = a := by simpa [List.getLast?_eq_some_getLast, p.getLast_support] using hx.symm
    have yy : y = b := by simpa [List.getLast?_eq_some_getLast, q.getLast_support] using hy.symm
    simpa [xx,yy] using hab

private theorem grid_from_bags {V W : Type} [Fintype V] {G H : SimpleGraph V}
    (leG : H ≤ G) (π : V → W) (g : Fin 6 ↪ W) (s t : Fin 3 → Fin 3 → V)
    (join : ∀ k {a b}, π a = g k → π b = g k → H.Reachable a b)
    (same : ∀ u v, H.Reachable u v → π u = π v)
    (touch : ∀ i j, π (s i j) = g (leftCorner i) ∧ π (t i j) = g (rightCorner j) ∧
      G.Adj (s i j) (t i j)) : ∃ T : Grid G, ∀ k, π (T.corner k) = g k := by
  classical
  choose a p hp hpi using fun i ↦ three_arms H (s i) (fun j ↦ join _ (touch i 0).1 (touch i j).1)
  choose b q hq hqi using fun j ↦ three_arms H (fun i ↦ t i j) (fun i ↦ join _ (touch 0 j).2.1 (touch i j).2.1)
  have left (i j) {z} (hz : z ∈ (p i j).support) : π z = g (leftCorner i) :=
    (same _ _ ((p i j).reachable_of_mem_support hz (p i j).end_mem_support)).trans (touch i j).1
  have right (i j) {z} (hz : z ∈ (q j i).support) : π z = g (rightCorner j) :=
    (same _ _ ((q j i).reachable_of_mem_support hz (q j i).end_mem_support)).trans (touch i j).2.1
  let f (k : Fin 6) : V := Fin.addCases a b k
  have fl (i) : f (leftCorner i) = a i := by simp [f,leftCorner]
  have fr (j) : f (rightCorner j) = b j := Fin.addCases_right ..
  have maps (k) : π (f k) = g k := by
    induction k using Fin.addCases (m := 3) (n := 3) with
    | left i => exact fl i ▸ left i 0 (p i 0).start_mem_support
    | right j => exact fr j ▸ right 0 j (q j 0).start_mem_support
  let center : Fin 6 ↪ V := ⟨f,fun i j h ↦ g.injective ((maps i).symm.trans ((congrArg π h).trans (maps j)))⟩
  have neq (i j : Fin 3) := (by decide : ∀ i j, leftCorner i ≠ rightCorner j) i j
  let P (i j) := (p i j).support.tail
  let Q (i j) := (q j i).support.tail
  have pnod (i j) : a i ∉ P i j ∧ (P i j).Nodup := List.nodup_cons.mp ((p i j).cons_tail_support.symm ▸ (hp i j).support_nodup)
  have qnod (i j) : b j ∉ Q i j ∧ (Q i j).Nodup := List.nodup_cons.mp ((q j i).cons_tail_support.symm ▸ (hq j i).support_nodup)
  have pl (i j z) (h : z ∈ P i j) := left i j ((p i j).support.tail_subset h)
  have qr (i j z) (h : z ∈ Q i j) := right i j ((q j i).support.tail_subset h)
  have no (i j k l z) (hc : z ∈ P i j) (hd : z ∈ Q k l) : False :=
    neq i l (g.injective ((pl i j z hc).symm.trans (qr k l z hd)))
  refine ⟨⟨center,fun i j ↦ P i j ++ (Q i j).reverse,?_,?_,?_,?_⟩,maps⟩
  · intro i j; change List.IsChain _ (f (leftCorner i) :: _ ++ [f (rightCorner j)])
    rw [fl,fr]; exact arms_chain leG (p i j) (q j i) (touch i j).2.2
  · intro i j; refine List.nodup_append.mpr ⟨(pnod i j).2,List.nodup_reverse.mpr (qnod i j).2,?_⟩
    rintro z hz _ hw rfl; exact no i j i j z hz (List.mem_reverse.mp hw)
  · rintro i j _ hm ⟨k,rfl⟩
    simp only [List.mem_append,List.mem_reverse] at hm
    rcases hm with h|h
    · have e := g.injective ((maps k).symm.trans (pl i j _ h)); subst k
      exact (pnod i j).1 (fl i ▸ h)
    · have e := g.injective ((maps k).symm.trans (qr i j _ h)); subst k
      exact (qnod i j).1 (fr j ▸ h)
  · intro i j k l z h₁ h₂
    simp only [List.mem_append,List.mem_reverse] at h₁ h₂
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · have hik := Fin.castAdd_injective 3 3 (g.injective ((pl i j z h₁).symm.trans (pl k l z h₂))); subst k
      exact ⟨rfl,hpi i j l z h₁ h₂⟩
    · exact (no i j k l z h₁ h₂).elim
    · exact (no k l i j z h₂ h₁).elim
    · have hjl := Fin.natAdd_injective 3 3 (g.injective ((qr i j z h₁).symm.trans (qr k l z h₂))); subst l
      exact ⟨hqi j i k z h₁ h₂,rfl⟩

private theorem grid_of_contacts {α : Type} {r : ℕ} {A : Matrix (Fin r) α F} {S C : Set α}
    (hC : C ⊆ S) (π : Fin r → Fin r) (g : Fin 6 ↪ Fin r) (s t : Fin 3 → Fin 3 → Fin r)
    (reach : ∀ u, (edgeGraph A C).Reachable u (π u))
    (same : ∀ u v, (edgeGraph A C).Reachable u v → π u = π v)
    (touch : ∀ i j, π (s i j) = g (leftCorner i) ∧ π (t i j) = g (rightCorner j) ∧
      (edgeGraph A S).Adj (s i j) (t i j)) : Nonempty (Grid (edgeGraph A S)) := by
  classical
  let G := edgeGraph A C
  have leG : G ≤ edgeGraph A S := fun _ _ h ↦ ⟨h.1,image_mono hC h.2⟩
  have join {a b} (h : π a = π b) : G.Reachable a b := (reach a).trans (h.symm ▸ (reach b).symm)
  obtain ⟨T,_⟩ := grid_from_bags leG π g s t (fun _ _ _ ha hb ↦ join (ha.trans hb.symm)) same touch
  exact ⟨T⟩

private theorem subdivision_of_minor {r : ℕ} {A : Matrix (Fin r) α F} {K : Matroid (Fin 9)}
    (hA : Represents A M) (he : ∀ j ∈ M.E, ∃ a b, A.col j = endCol a b)
    (hK : IsCycleMatroid k33 K) (hk : HasMinorCopy M K) : Nonempty (Grid (edgeGraph A M.E)) := by
  obtain ⟨C,π,g,s,t,hC,reach,same,touch⟩ := k33_contacts hA he hK hk
  exact grid_of_contacts hC π g s t reach same touch

end Subdivisions

section ContractionModels

open SimpleGraph
open private Ends ker_contract_rep atomV foldTips_atom ends_symm restriction_of_display pushV pushV_endCol
  from GroupOptimization.Matroid.TutteGraphic

variable {r : ℕ} {A : Matrix (Fin r) α F}

/-- Identify vertices inside connected fibres by contracting only ordinary edges.
The linear map on all columns also controls any distinguished graft column. -/
private theorem contract_fibres (hA : Represents A M) {S : Set α} (hS : S ⊆ M.E)
    (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b) (p : Fin r → Fin r)
    (hid : ∀ u, p (p u) = p u)
    (hr : ∀ u, (edgeGraph A S ⊓ SimpleGraph.fromRel (fun a b ↦ p a = p b)).Reachable u (p u)) :
    ∃ (C : Set α) (L : (Fin r → F) →ₗ[F] (Fin r → F)),
      C ⊆ S ∧ Represents (fun i j ↦ L (A.col j) i) (M.contract C) ∧
      (∀ u, L (atomV u) = atomV (p u)) ∧ (∀ u v, L (endCol u v) = endCol (p u) (p v)) ∧
      (∀ j ∈ C, L (A.col j) = 0) := by
  classical
  let U := Finset.univ.filter fun i ↦ p i ≠ i
  let L := foldTips U p
  let C := {j ∈ S | L (A.col j) = 0}
  have atom (u) : L (atomV u) = atomV (p u) := by
    rw [show L = foldTips U p from rfl,foldTips_atom]; by_cases h : p u = u <;> simp [U,h]
  have ends (u v) : L (endCol u v) = endCol (p u) (p v) := by
    change L (atomV v - atomV u) = _; rw [map_sub,atom,atom]; rfl
  have leG : edgeGraph A S ⊓ SimpleGraph.fromRel (fun a b ↦ p a = p b) ≤ edgeGraph A C := by
    intro u v h
    obtain ⟨hne,j,hj,eq⟩ := h.1
    have eq' : p u = p v := h.2.2.elim id Eq.symm
    exact ⟨hne,j,⟨hj,by rw [eq,ends,eq']; ext i; simp [endCol]⟩,eq⟩
  have hk : LinearMap.ker L = span F (A.col '' C) := by
    apply le_antisymm
    · rw [show L = foldTips U p from rfl,foldTips_ker _ _ (fun u _ ↦ by simp [U,hid])]
      apply span_le.mpr
      rintro _ ⟨u,_,rfl⟩
      exact (graph_span (S := C) (fun j hj ↦ he j hj.1) ..).mp ((hr u).mono leG)
    exact span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact hj.2)
  exact ⟨C,L,fun _ h ↦ h.1,ker_contract_rep hA C (fun j hj ↦ hS hj.1) L hk,atom,ends,fun _ h ↦ h.2⟩

/-- A family of paths sharing only their ends. Vertices in `fixed` survive
compression, including marked vertices that are outside all the paths. -/
private structure Paths {V : Type} (G : SimpleGraph V) (E : Type) where
  left : E → V
  right : E → V
  fixed : Set V
  left_mem : ∀ e, left e ∈ fixed
  right_mem : ∀ e, right e ∈ fixed
  inside : E → List V
  chain : ∀ e, List.IsChain G.Adj (left e :: inside e ++ [right e])
  off : ∀ e v, v ∈ inside e → v ∉ fixed
  unique : ∀ e f v, v ∈ inside e → v ∈ inside f → e = f

private theorem Paths.compress {E : Type} {S : Set α} (P : Paths (edgeGraph A S) E)
    (hA : Represents A M) (hS : S ⊆ M.E) (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b) :
    ∃ (C : Set α) (L : (Fin r → F) →ₗ[F] (Fin r → F)),
      C ⊆ S ∧ Represents (fun i j ↦ L (A.col j) i) (M.contract C) ∧
      (∀ u ∈ P.fixed, L (atomV u) = atomV u) ∧
      (∀ e, P.left e ≠ P.right e → endCol (P.left e) (P.right e) ∈
        (fun j ↦ L (A.col j)) '' ((M.contract C).E ∩ S)) := by
  classical
  let p (u : Fin r) := if h : ∃ e, u ∈ P.inside e then P.left h.choose else u
  have fix (u) (hu : u ∈ P.fixed) : p u = u := dif_neg (by rintro ⟨e,h⟩; exact P.off e u h hu)
  have val (e u) (hu : u ∈ P.inside e) : p u = P.left e := by
    have hex : ∃ d, u ∈ P.inside d := ⟨e,hu⟩
    rw [show p u = _ from dif_pos hex,P.unique _ _ _ hex.choose_spec hu]
  let G := edgeGraph A S
  let H := G ⊓ SimpleGraph.fromRel (fun a b ↦ p a = p b)
  have start (e) : List.IsChain H.Adj (P.left e :: P.inside e) := by
    have hc := (List.isChain_append.mp (show List.IsChain G.Adj ((P.left e :: P.inside e) ++ [P.right e]) from P.chain e)).1
    apply hc.imp_of_mem_imp
    intro a b ha hb hab
    have eq {u} (h : u ∈ P.left e :: P.inside e) : p u = P.left e := by
      rcases List.mem_cons.mp h with rfl|h
      · exact fix _ (P.left_mem _)
      exact val e u h
    exact ⟨hab,hab.ne,Or.inl ((eq ha).trans (eq hb).symm)⟩
  have allReach {u : Fin r} {l : List (Fin r)} (hc : List.IsChain H.Adj (u :: l)) :
      ∀ z ∈ u :: l, H.Reachable u z := by
    induction l generalizing u with
    | nil => simp
    | cons v tail ih =>
      obtain ⟨h₁,h₂⟩ := List.isChain_cons_cons.mp hc
      intro z hz; rcases List.mem_cons.mp hz with rfl|h
      · exact Reachable.refl _
      exact h₁.reachable.trans (ih h₂ z h)
  have idp (u) : p (p u) = p u := by
    by_cases h : ∃ e, u ∈ P.inside e
    · rw [val _ _ h.choose_spec]; exact fix _ (P.left_mem _)
    simp only [p,dif_neg h]
  have reach (u) : H.Reachable u (p u) := by
    by_cases h : ∃ e, u ∈ P.inside e
    · rw [val _ _ h.choose_spec]; exact (allReach (start h.choose) u (List.mem_cons_of_mem _ h.choose_spec)).symm
    rw [show p u = u from dif_neg h]
  obtain ⟨C,L,hC,hL,hat,hend,hzero⟩ := contract_fibres hA hS he p idp reach
  refine ⟨C,L,hC,hL,fun u hu ↦ (hat u).trans (congrArg atomV (fix u hu)),?_⟩
  intro e hne
  let k := P.left e :: P.inside e
  let a := k.getLast (List.cons_ne_nil _ _)
  have ma : a ∈ k := List.getLast_mem ..
  have eq : p a = P.left e := by
    rcases List.mem_cons.mp ma with h|h
    · rw [h]; exact fix _ (P.left_mem _)
    exact val _ _ h
  have hlast := (List.isChain_append.mp (show List.IsChain G.Adj (k ++ [P.right e]) from P.chain e)).2.2
  have hadj : G.Adj a (P.right e) := hlast _ (by simp [a,List.getLast?_eq_some_getLast]) _ (by simp)
  obtain ⟨_,j,hj,hcol⟩ := hadj
  have eq' : L (A.col j) = endCol (P.left e) (P.right e) := by rw [hcol,hend,eq,fix _ (P.right_mem _)]
  have nz : endCol (P.left e) (P.right e) ≠ 0 := fun hz ↦ by
    have h := congrFun hz (P.left e); simp [endCol,hne,hne.symm] at h
  exact ⟨j,⟨⟨hS hj,fun hm ↦ nz (eq'.symm.trans (hzero j hm))⟩,hj⟩,eq'⟩

private def Grid.paths {V : Type} {G : SimpleGraph V} (T : Grid G) : Paths G (Fin 3 × Fin 3) where
  left e := T.corner (leftCorner e.1)
  right e := T.corner (rightCorner e.2)
  fixed := range T.corner
  left_mem _ := mem_range_self _
  right_mem _ := mem_range_self _
  inside e := T.inside e.1 e.2
  chain e := T.chain e.1 e.2
  off e := T.off e.1 e.2
  unique e f z he hf := Prod.ext (T.unique _ _ _ _ z he hf).1 (T.unique _ _ _ _ z he hf).2

private theorem Grid.minor {S : Set α} (T : Grid (edgeGraph A S)) (hA : Represents A M)
    (hS : S ⊆ M.E) (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b)
    {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) : HasMinorCopy M K := by
  obtain ⟨C,L,_,hL,_,hcols⟩ := T.paths.compress hA hS he
  let D := k33.incidence.map (fun z ↦ (z : F))
  have hD : ∀ j, D.col j = endCol (k33.tail j) (k33.head j) := by decide
  have h : HasMinorCopy (M.contract C) K := by
    apply restriction_of_display hK.2 hL (pushV T.corner) (pushV_injective _) (by decide)
    intro j _
    rw [show (k33.incidence.map (fun z ↦ (z : F))).col j = _ from hD j,pushV_endCol]
    obtain ⟨i,k,hl,hr⟩ := (by decide : ∀ j : Fin 9, ∃ i k, k33.tail j = leftCorner i ∧ k33.head j = rightCorner k) j
    rw [hl,hr]
    obtain ⟨b,hb,hb'⟩ := hcols (i,k) (T.corner.injective.ne ((by decide : ∀ i k, leftCorner i ≠ rightCorner k) i k))
    exact ⟨b,hb.1,hb'⟩
  obtain ⟨l,hl⟩ := h
  exact ⟨l,hl.trans ⟨C,∅,by simp⟩⟩

end ContractionModels

section ShortSubdivisions

open SimpleGraph
open private atVertex SeriesFamily.belongs_ends from GroupOptimization.Matroid.TutteGraphic

variable {V : Type} {G H : SimpleGraph V}

private def Grid.line (T : Grid G) (i j) := T.corner (leftCorner i) :: T.inside i j ++ [T.corner (rightCorner j)]

private theorem Grid.line_mem (T : Grid G) {i j z} (h : z ∈ T.line i j) : z ∈ T.vertices := by
  change z ∈ T.corner (leftCorner i) :: (T.inside i j ++ [T.corner (rightCorner j)]) at h
  rw [List.mem_cons,List.mem_append,List.mem_singleton] at h
  rcases h with rfl|h|rfl
  · exact Or.inl (mem_range_self _)
  · exact Or.inr ⟨i,j,h⟩
  exact Or.inl (mem_range_self _)

private theorem Grid.line_nodup (T : Grid G) (i j) : (T.line i j).Nodup := by
  have off (z) (h : z ∈ T.inside i j) (k) : z ≠ T.corner k := fun eq ↦ T.off _ _ _ h ⟨k,eq.symm⟩
  have diff := T.corner.injective.ne ((by decide : ∀ i j, leftCorner i ≠ rightCorner j) i j)
  change (T.corner (leftCorner i) :: (T.inside i j ++ [T.corner (rightCorner j)])).Nodup
  refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨T.nodup _ _,by simp,?_⟩⟩
  · rw [List.mem_append,List.mem_singleton,not_or]; exact ⟨fun h ↦ off _ h _ rfl,diff⟩
  rintro u hu v hv h; exact off _ hu _ (h.trans (List.mem_singleton.mp hv))

private def Grid.on (T : Grid G) (h : ∀ u ∈ T.vertices, ∀ v ∈ T.vertices, G.Adj u v → H.Adj u v) : Grid H where
  corner := T.corner
  inside := T.inside
  chain i j := (T.chain i j).imp_of_mem_imp fun u v hu hv ↦ h _ (T.line_mem hu) _ (T.line_mem hv)
  nodup := T.nodup
  off := T.off
  unique := T.unique

private theorem Grid.avoids {r : ℕ} {A : Matrix (Fin r) α F} (T : Grid (edgeGraph A M.E))
    (hA : Represents A M) (he : ∀ j ∈ M.E, ∃ a b, A.col j = endCol a b)
    {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) {w} (hw : w ∉ T.vertices) :
    HasMinorCopy (M.delete (atVertex M A w)) K := by
  let N := M.delete (atVertex M A w)
  have f (u) (hu : u ∈ T.vertices) (v) (hv : v ∈ T.vertices) (h : (edgeGraph A M.E).Adj u v) :
      (edgeGraph A N.E).Adj u v := by
    obtain ⟨hne,j,hj,eq⟩ := h
    refine ⟨hne,j,⟨hj,fun h ↦ ?_⟩,eq⟩
    have hh : endCol u v w ≠ 0 := eq ▸ h.2
    exact hw (((SeriesFamily.belongs_ends hne).mp hh).elim (fun e ↦ e ▸ hu) (fun e ↦ e ▸ hv))
  exact (T.on f).minor (represents_delete hA _) Subset.rfl (fun j hj ↦ he j hj.1) hK

private def Grid.weight (T : Grid G) := ∑ e : Fin 3 × Fin 3, (T.inside e.1 e.2).length

private theorem Grid.shortest (T : Grid G) (P : (Fin 6 ↪ V) → Prop) (hp : P T.corner) :
    ∃ U : Grid G, P U.corner ∧ ∀ U' : Grid G, P U'.corner → U.weight ≤ U'.weight := by
  classical
  have ex : ∃ k, ∃ U : Grid G, P U.corner ∧ U.weight = k := ⟨_,T,hp,rfl⟩
  obtain ⟨U,hU,eq⟩ := Nat.find_spec ex
  exact ⟨U,hU,fun U' h ↦ eq ▸ Nat.find_min' ex ⟨U',h,rfl⟩⟩

/-- Replace a contiguous interval of a line with a detour using fresh
internal vertices. The deleted interval disappears from the subdivision. -/
private theorem Grid.replaceInterval (T : Grid G) {i j : Fin 3} {pre mid post newseg : List V}
    (eq : T.inside i j = pre ++ mid ++ post) (hc : List.IsChain G.Adj
      (T.corner (leftCorner i) :: (pre ++ newseg ++ post) ++ [T.corner (rightCorner j)]))
    (hn : newseg.Nodup) (hf : ∀ z ∈ newseg, z ∉ T.vertices) :
    ∃ U : Grid G, U.corner = T.corner ∧ U.weight + mid.length = T.weight + newseg.length ∧
      (∀ z ∈ mid, z ∉ U.vertices) := by
  classical
  let d (k l : Fin 3) := if (k,l) = (i,j) then pre ++ newseg ++ post else T.inside k l
  have old (z : V) (hz : z ∈ pre ∨ z ∈ post) : z ∈ T.inside i j := by rw [eq]; simp only [List.mem_append]; tauto
  have oldV (z : V) (hz : z ∈ T.inside i j) : z ∈ T.vertices := Or.inr ⟨i,j,hz⟩
  have nod := T.nodup i j; rw [eq] at nod
  have together : (pre ++ post).Nodup := nod.sublist ((List.prefix_append pre mid).sublist.append_right post)
  have fresh (z) (hz : z ∈ newseg) : z ∉ pre ∧ z ∉ post := by
    constructor <;> intro h <;> apply hf z hz <;> apply oldV <;> apply old <;> tauto
  have mixn : (pre ++ newseg ++ post).Nodup := by
    simp only [List.nodup_append,List.mem_append] at together ⊢
    exact ⟨⟨together.1,hn,fun a ha b hb e ↦ (fresh b hb).1 (e ▸ ha)⟩,together.2.1,
      fun a ha b hb e ↦ ha.elim (fun h ↦ together.2.2 a h b hb e) (fun h ↦ (fresh a h).2 (e ▸ hb))⟩
  have which (k l z) (h : z ∈ d k l) : z ∈ T.inside k l ∨ ((k,l) = (i,j) ∧ z ∈ newseg) := by
    by_cases hkl : (k,l) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkl
      simp only [d,if_true,List.mem_append] at h
      rcases h with (h|h)|h
      · exact Or.inl (old _ (Or.inl h))
      · exact Or.inr ⟨rfl,h⟩
      exact Or.inl (old _ (Or.inr h))
    exact Or.inl (by simpa only [d,if_neg hkl] using h)
  let U : Grid G := {
    corner := T.corner, inside := d
    chain := fun k l ↦ by
      by_cases h : (k,l) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simpa [d] using hc
      simpa only [d,if_neg h] using T.chain k l
    nodup := fun k l ↦ by
      by_cases h : (k,l) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simpa [d] using mixn
      simpa only [d,if_neg h] using T.nodup k l
    off := fun k l z hz ↦ (which k l z hz).elim (T.off k l z) (fun hh hr ↦ hf _ hh.2 (Or.inl hr))
    unique := fun k l k' l' z hz hw ↦ by
      rcases which _ _ _ hz with h|⟨h,hz'⟩ <;> rcases which _ _ _ hw with h'|⟨h',hw'⟩
      · exact T.unique _ _ _ _ z h h'
      · exact (hf _ hw' (Or.inr ⟨_,_,h⟩)).elim
      · exact (hf _ hz' (Or.inr ⟨_,_,h'⟩)).elim
      exact Prod.mk.inj (h.trans h'.symm) }
  refine ⟨U,rfl,?_,?_⟩
  · unfold Grid.weight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i,j)),← Finset.add_sum_erase _ (fun e : Fin 3 × Fin 3 ↦ (T.inside e.1 e.2).length) (Finset.mem_univ (i,j))]
    have hs : ∀ e ∈ Finset.univ.erase (i,j), (U.inside e.1 e.2).length = (T.inside e.1 e.2).length := by
      intro e he; change (d e.1 e.2).length = _; exact congrArg List.length (if_neg (Finset.mem_erase.mp he).1)
    rw [Finset.sum_congr rfl hs]; simp only [U,d,if_true,eq,List.length_append]; omega
  intro z hz hv
  have hm : z ∈ T.inside i j := by rw [eq]; simp [hz]
  rcases hv with hv|⟨k,l,hv⟩
  · exact T.off _ _ _ hm hv
  rcases which k l z hv with h|⟨_,h⟩
  · obtain ⟨rfl,rfl⟩ := T.unique i j k l z hm h
    change z ∈ d i j at hv; simp only [d,if_true,List.mem_append] at hv
    simp only [List.nodup_append,List.mem_append] at nod
    rcases hv with (h'|h')|h'
    · exact nod.1.2.2 z h' z hz rfl
    · exact hf _ h' (oldV z hm)
    exact nod.2.2 z (Or.inr hz) z h' rfl
  exact hf _ h (oldV z hm)

end ShortSubdivisions

section RoutedGraphs

open SimpleGraph
open GroupOptimization.Polyhedra (Digraph)

variable {V : Type} {G : SimpleGraph V} {n m : ℕ}

/-- A subdivision of a finite labelled graph. Edge orientation just sets
the order of each path's list. The named vertices may include isolates. -/
private structure Drawing (G : SimpleGraph V) (D : Digraph n m) where
  point : Fin n ↪ V
  inside : Fin m → List V
  chain : ∀ e, List.IsChain G.Adj (point (D.tail e) :: inside e ++ [point (D.head e)])
  nodup : ∀ e, (inside e).Nodup
  off : ∀ e z, z ∈ inside e → z ∉ range point
  unique : ∀ e f z, z ∈ inside e → z ∈ inside f → e = f

private def Drawing.vertices {D : Digraph n m} (T : Drawing G D) := range T.point ∪ {z | ∃ e, z ∈ T.inside e}

private def edgeIJ : Fin 9 → Fin 3 × Fin 3 := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

private def Grid.drawing (T : Grid G) : Drawing G k33 where
  point := T.corner
  inside e := T.inside (edgeIJ e).1 (edgeIJ e).2
  chain e := by
    rw [(by decide : ∀ e, k33.tail e = leftCorner (edgeIJ e).1) e,
      (by decide : ∀ e, k33.head e = rightCorner (edgeIJ e).2) e]
    exact T.chain _ _
  nodup _ := T.nodup _ _
  off _ := T.off _ _
  unique e f z h h' := (by decide : Function.Injective edgeIJ) (Prod.ext (T.unique _ _ _ _ z h h').1 (T.unique _ _ _ _ z h h').2)

private theorem Grid.drawing_vertices (T : Grid G) : T.drawing.vertices = T.vertices := by
  ext z; change (_ ∨ _) ↔ (_ ∨ _); apply or_congr_right
  constructor
  · rintro ⟨e,h⟩; exact ⟨_,_,h⟩
  rintro ⟨i,j,h⟩; exact ⟨gridEdge i j,by change z ∈ T.inside _ _; rwa [(by decide : ∀ i j, edgeIJ (gridEdge i j) = (i,j))]⟩

private def splitEdge (D : Digraph n m) (e : Fin m) : Digraph (n+1) (m+1) where
  tail := Fin.lastCases (Fin.last n) (fun f ↦ (D.tail f).castSucc)
  head := Fin.lastCases (D.head e).castSucc (fun f ↦ if f = e then Fin.last n else (D.head f).castSucc)

private def appendArc (D : Digraph n m) (a b : Fin n) : Digraph n (m+1) where
  tail := Fin.lastCases a D.tail
  head := Fin.lastCases b D.head

variable [Fintype V]

/-- Split one routed edge at an actual internal vertex, keeping the other
edge labels and retaining the original orientation on both pieces. -/
private theorem Drawing.split {D : Digraph n m} (T : Drawing G D) {e : Fin m} {z : V}
    (hz : z ∈ T.inside e) :
    ∃ U : Drawing G (splitEdge D e), (∀ a, U.point a.castSucc = T.point a) ∧
      U.point (Fin.last n) = z ∧ U.vertices = T.vertices ∧
      ∀ k v, v ∈ U.inside k → v ∈ T.inside (Fin.lastCases e id k) := by
  classical
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hz
  let f := addBasisLabel T.point z (T.off e z hz)
  let I (k : Fin (m+1)) : List V := Fin.lastCases post (fun j ↦ if j = e then pre else T.inside j) k
  have hp : pre ++ z :: post = T.inside e := eq.symm
  have hc : List.IsChain G.Adj ((T.point (D.tail e) :: pre) ++ z :: (post ++ [T.point (D.head e)])) := by
    simpa only [eq,List.cons_append,List.append_assoc] using T.chain e
  have split := List.isChain_cons_split.mp hc
  have hn := T.nodup e; rw [eq,List.nodup_append,List.nodup_cons] at hn
  have inc₁ (v) (hv : v ∈ pre) : v ∈ T.inside e := by rw [eq]; exact List.mem_append_left _ hv
  have inc₂ (v) (hv : v ∈ post) : v ∈ T.inside e := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  have unk (k : Fin (m+1)) (v : V) (hv : v ∈ I k) :
      (∃ j, j ≠ e ∧ k = j.castSucc ∧ v ∈ T.inside j) ∨
      (k = e.castSucc ∧ v ∈ pre) ∨ (k = Fin.last m ∧ v ∈ post) := by
    induction k using Fin.lastCases with
    | last => exact Or.inr (Or.inr ⟨rfl,by simpa [I] using hv⟩)
    | cast j =>
      by_cases h : j = e
      · subst j; exact Or.inr (Or.inl ⟨rfl,by simpa [I] using hv⟩)
      exact Or.inl ⟨j,h,rfl,by simpa [I,h] using hv⟩
  have general (k v) (hv : v ∈ I k) : (∃ j, v ∈ T.inside j) ∧ v ≠ z := by
    rcases unk k v hv with ⟨j,hj,_,h⟩|⟨_,h⟩|⟨_,h⟩
    · exact ⟨⟨j,h⟩,fun eq ↦ hj (T.unique j e z (eq ▸ h) hz)⟩
    · exact ⟨⟨e,inc₁ _ h⟩,hn.2.2 v h z (List.mem_cons_self ..)⟩
    exact ⟨⟨e,inc₂ _ h⟩,fun eq ↦ hn.2.1.1 (eq ▸ h)⟩
  let U : Drawing G (splitEdge D e) := {
    point := f, inside := I
    chain := fun k ↦ by
      induction k using Fin.lastCases with
      | last => simpa [I,splitEdge,f] using split.2
      | cast j =>
        by_cases h : j = e
        · subst j; simpa [I,splitEdge,f] using split.1
        simpa [I,splitEdge,f,h] using T.chain j
    nodup := fun k ↦ by
      induction k using Fin.lastCases with
      | last => simpa [I] using hn.2.1.2
      | cast j => by_cases h : j = e <;> simp [I,h,hn.1,T.nodup]
    off := fun k v hv ↦ by
      obtain ⟨⟨j,hj⟩,hne⟩ := general k v hv
      exact fun hm ↦ ((addBasis_range T.point z (T.off e z hz)) ▸ hm : v ∈ range T.point ∪ {z}).elim (T.off _ _ hj) hne
    unique := fun k l v hk hl ↦ by
      rcases unk _ _ hk with ⟨a,ha,rfl,av⟩|⟨rfl,av⟩|⟨rfl,av⟩ <;>
        rcases unk _ _ hl with ⟨b,hb,rfl,bv⟩|⟨rfl,bv⟩|⟨rfl,bv⟩
      · exact congrArg Fin.castSucc (T.unique a b v av bv)
      · exact (ha (T.unique a e v av (inc₁ _ bv))).elim
      · exact (ha (T.unique a e v av (inc₂ _ bv))).elim
      · exact (hb (T.unique b e v bv (inc₁ _ av))).elim
      · rfl
      · exact (hn.2.2 v av v (List.mem_cons_of_mem _ bv) rfl).elim
      · exact (hb (T.unique b e v bv (inc₂ _ av))).elim
      · exact (hn.2.2 v bv v (List.mem_cons_of_mem _ av) rfl).elim
      rfl }
  refine ⟨U,fun a ↦ addBasis_cast T.point z (T.off e z hz) a,addBasis_last T.point z (T.off e z hz),?_,?_⟩
  swap
  · intro k v h; rcases unk k v h with ⟨j,_,rfl,hj⟩|⟨rfl,hj⟩|⟨rfl,hj⟩
    · simpa using hj
    · simpa using inc₁ v hj
    simpa using inc₂ v hj
  ext v; change (v ∈ range f ∨ ∃ k, v ∈ I k) ↔ (v ∈ range T.point ∨ ∃ j, v ∈ T.inside j)
  rw [show range f = _ from addBasis_range T.point z (T.off e z hz)]
  constructor
  · rintro (h|⟨k,h⟩)
    · exact h.elim Or.inl (fun eq ↦ Or.inr ⟨e,(eq : v = z) ▸ hz⟩)
    exact Or.inr (general k v h).1
  rintro (h|⟨j,h⟩)
  · exact Or.inl (Or.inl h)
  by_cases he : j = e
  · subst j; rw [eq,List.mem_append,List.mem_cons] at h
    rcases h with h|rfl|h
    · exact Or.inr ⟨e.castSucc,by simpa [I] using h⟩
    · exact Or.inl (Or.inr rfl)
    exact Or.inr ⟨Fin.last _,by simpa [I] using h⟩
  exact Or.inr ⟨j.castSucc,by simpa [I,he] using h⟩

private def Drawing.append {D : Digraph n m} (T : Drawing G D) (a b : Fin n) (l : List V)
    (hc : List.IsChain G.Adj (T.point a :: l ++ [T.point b])) (hn : l.Nodup)
    (hf : ∀ z ∈ l, z ∉ T.vertices) : Drawing G (appendArc D a b) where
  point := T.point
  inside := Fin.lastCases l T.inside
  chain e := by
    induction e using Fin.lastCases with
    | last => simpa [appendArc] using hc
    | cast i => simpa [appendArc] using T.chain i
  nodup e := by
    induction e using Fin.lastCases with
    | last => simpa using hn
    | cast i => simpa using T.nodup i
  off e z h := by
    induction e using Fin.lastCases with
    | last => exact fun hr ↦ hf z (by simpa using h) (Or.inl hr)
    | cast i => exact T.off i z (by simpa using h)
  unique e f z he hf' := by
    induction e using Fin.lastCases <;> induction f using Fin.lastCases
    · rfl
    · rename_i f; exact (hf _ (by simpa using he) (Or.inr ⟨f,by simpa using hf'⟩)).elim
    · rename_i e; exact (hf _ (by simpa using hf') (Or.inr ⟨e,by simpa using he⟩)).elim
    · rename_i e f; exact congrArg Fin.castSucc (T.unique _ _ _ (by simpa using he) (by simpa using hf'))

end RoutedGraphs

section DrawnBags

open SimpleGraph
open GroupOptimization.Polyhedra (Digraph)

variable {V : Type} {G : SimpleGraph V} {n m q : ℕ}

private def adjacentIn (D : Digraph n m) (a b : Fin n) : Prop :=
  ∃ e, (D.tail e = a ∧ D.head e = b) ∨ (D.tail e = b ∧ D.head e = a)

private def flipArcs (D : Digraph n m) (rev : Fin m → Bool) : Digraph n m where
  tail e := if rev e then D.head e else D.tail e
  head e := if rev e then D.tail e else D.head e

private def Drawing.flip {D : Digraph n m} (T : Drawing G D) (rev : Fin m → Bool) : Drawing G (flipArcs D rev) where
  point := T.point
  inside e := if rev e then (T.inside e).reverse else T.inside e
  chain e := by
    cases h : rev e with
    | false => simpa [flipArcs,h] using T.chain e
    | true =>
      have hc := (List.isChain_reverse.mpr ((T.chain e).imp (fun _ _ h ↦ h.symm) : List.IsChain (fun a b ↦ G.Adj b a) _))
      simpa [flipArcs,h,List.reverse_cons,List.append_assoc] using hc
  off e z h := T.off e z (by cases eq : rev e <;> simpa [eq] using h)
  nodup e := by cases eq : rev e <;> simp [eq,T.nodup]
  unique e f z h h' := T.unique e f z (by cases eq : rev e <;> simpa [eq] using h) (by cases eq : rev f <;> simpa [eq] using h')

private def Descends (D : Digraph n m) (b : Fin n → Fin q) (root : Fin q → Fin n) (d : Fin n → ℕ) : Prop :=
  (∀ k, b (root k) = k) ∧ ∀ u, u = root (b u) ∨ ∃ v, b v = b u ∧ d v < d u ∧ adjacentIn D u v

private def sameGraph (G : SimpleGraph V) {W : Type} (p : V → W) :=
  G ⊓ SimpleGraph.fromRel (fun u v ↦ p u = p v)

private theorem sameGraph_const {W : Type} (p : V → W) {a b : V} (h : (sameGraph G p).Reachable a b) :
    p a = p b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons e _ ih => exact (e.2.2.elim id Eq.symm).trans ih

private theorem reach_on_chain {W : Type} {p : V → W} {u : V} {l : List V} (hc : List.IsChain G.Adj (u :: l))
    (eq : ∀ v ∈ u :: l, p v = p u) : ∀ z ∈ u :: l, (sameGraph G p).Reachable u z := by
  have hh := hc.imp_of_mem_imp (S := (sameGraph G p).Adj) fun a b ha hb hab ↦
    ⟨hab,hab.ne,Or.inl ((eq a ha).trans (eq b hb).symm)⟩
  clear hc eq
  induction l generalizing u with
  | nil => simp
  | cons v l ih =>
    obtain ⟨e,h'⟩ := List.isChain_cons_cons.mp hh
    intro z hz; rcases List.mem_cons.mp hz with rfl|h
    · exact Reachable.refl _
    exact e.reachable.trans (ih h' z h)

/-- Lift a partition of a finite graph into connected branch sets through
an arbitrary subdivision. Interior vertices belong to the tail's bag. -/
private theorem Drawing.bags {D : Digraph n m} (T : Drawing G D) (b : Fin n → Fin q)
    (root : Fin q → Fin n) (d : Fin n → ℕ) (hd : Descends D b root d) :
    ∃ p : V → Option (Fin q),
      (∀ u, p (T.point u) = some (b u)) ∧
      (∀ k {z}, p z = some k → (sameGraph G p).Reachable z (T.point (root k))) ∧
      (∀ e, ∃ a c, p a = some (b (D.tail e)) ∧ p c = some (b (D.head e)) ∧ G.Adj a c) ∧
      (∀ z k, p z = some k → (∃ u, z = T.point u ∧ b u = k) ∨ (∃ e, b (D.tail e) = k)) := by
  classical
  let p (z : V) : Option (Fin q) := if h : ∃ u, T.point u = z then some (b h.choose) else
    if h : ∃ e, z ∈ T.inside e then some (b (D.tail h.choose)) else none
  have point (u) : p (T.point u) = some (b u) := by
    have h : ∃ v, T.point v = T.point u := ⟨u,rfl⟩
    simp only [p,dif_pos h,T.point.injective h.choose_spec]
  have inter (e z) (hz : z ∈ T.inside e) : p z = some (b (D.tail e)) := by
    have h : ∃ f, z ∈ T.inside f := ⟨e,hz⟩
    dsimp only [p]; rw [dif_neg (show ¬ ∃ u, T.point u = z from T.off e z hz),dif_pos h,T.unique _ _ _ h.choose_spec hz]
  let H := sameGraph G p
  have along (e) : ∀ z ∈ T.point (D.tail e) :: T.inside e, H.Reachable (T.point (D.tail e)) z := by
    have h := (List.isChain_append.mp (T.chain e)).1
    apply reach_on_chain h
    intro z hz; rcases List.mem_cons.mp hz with rfl|h
    · rfl
    exact (inter _ _ h).trans (point _).symm
  have edge (e) : ∃ a, H.Reachable (T.point (D.tail e)) a ∧ p a = some (b (D.tail e)) ∧ G.Adj a (T.point (D.head e)) := by
    let l := T.point (D.tail e) :: T.inside e
    let a := l.getLast (List.cons_ne_nil _ _)
    have ma : a ∈ l := List.getLast_mem ..
    have ra := along e a ma
    exact ⟨a,ra,(sameGraph_const p ra).symm.trans (point _),(List.isChain_append.mp (T.chain e)).2.2 _
      (by simp [a,l,List.getLast?_eq_some_getLast]) _ (by simp)⟩
  have conn (e) (he : b (D.tail e) = b (D.head e)) : H.Reachable (T.point (D.tail e)) (T.point (D.head e)) := by
    obtain ⟨a,ha,eq,hab⟩ := edge e
    exact ha.trans (show H.Adj a _ from ⟨hab,hab.ne,Or.inl (eq.trans ((congrArg some he).trans (point _).symm))⟩).reachable
  have join (u) : H.Reachable (T.point u) (T.point (root (b u))) := by
    induction hn : d u using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      rcases hd.2 u with eq|⟨v,bv,dv,e,he⟩
      · rw [← eq]
      have rv := ih _ (hn ▸ dv) v rfl
      rw [bv] at rv
      rcases he with ⟨eu,ev⟩|⟨ev,eu⟩
      · exact (eu ▸ ev ▸ conn e (by rw [eu,ev,bv])).trans rv
      exact (eu ▸ ev ▸ (conn e (by rw [eu,ev,bv])).symm).trans rv
  have describe (z k) (hz : p z = some k) :
      (∃ u, z = T.point u ∧ b u = k) ∨ ∃ e, z ∈ T.inside e ∧ b (D.tail e) = k := by
    by_cases hr : ∃ u, T.point u = z
    · obtain ⟨u,rfl⟩ := hr; exact Or.inl ⟨u,rfl,Option.some.inj ((point _).symm.trans hz)⟩
    by_cases hi : ∃ e, z ∈ T.inside e
    · obtain ⟨e,he⟩ := hi; exact Or.inr ⟨e,he,Option.some.inj ((inter _ _ he).symm.trans hz)⟩
    simp [p,hr,hi] at hz
  refine ⟨p,point,?_,?_,fun z k h ↦ (describe z k h).imp_right (fun ⟨e,_,eq⟩ ↦ ⟨e,eq⟩)⟩
  · intro k z h; rcases describe z k h with ⟨u,rfl,rfl⟩|⟨e,he,rfl⟩
    · exact join u
    exact (along e z (List.mem_cons_of_mem _ he)).symm.trans (join _)
  intro e; obtain ⟨a,_,eq,adj⟩ := edge e
  exact ⟨a,_,eq,point _,adj⟩

end DrawnBags

section BagMinors

open SimpleGraph
open GroupOptimization.Polyhedra (Digraph)
open private atomV ends_symm endCol_left from GroupOptimization.Matroid.TutteGraphic

variable {V : Type} {G : SimpleGraph V} {n m q : ℕ} {D : Digraph n m}

private def Crosses (D : Digraph n m) (b : Fin n → Fin q) (a c : Fin q) : Prop :=
  ∃ e, (b (D.tail e) = a ∧ b (D.head e) = c) ∨ (b (D.tail e) = c ∧ b (D.head e) = a)

private theorem Crosses.contacts {p : V → Option (Fin q)} {b : Fin n → Fin q}
    (hh : ∀ e, ∃ u v, p u = some (b (D.tail e)) ∧ p v = some (b (D.head e)) ∧ G.Adj u v)
    {a c} (h : Crosses D b a c) : ∃ u v, p u = some a ∧ p v = some c ∧ G.Adj u v := by
  obtain ⟨e,eq⟩ := h; obtain ⟨u,v,hu,hv,adj⟩ := hh e
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,v,hu,hv,adj⟩
  exact ⟨v,u,hv,hu,adj.symm⟩

private theorem Drawing.rootedGrid [Fintype V] (T : Drawing G D) (b : Fin n → Fin 6)
    (root : Fin 6 → Fin n) (d : Fin n → ℕ) (k : Fin 6) (u : Fin n)
    (hd : Descends D b root d) (honly : ∀ j, b j = k → j = u)
    (hloop : ∀ e, D.tail e ≠ D.head e)
    (hh : ∀ i j, Crosses D b (leftCorner i) (rightCorner j)) :
    ∃ Q : Grid G, Q.corner k = T.point u := by
  classical
  let rev (e) := decide (b (D.tail e) = k)
  let D' := flipArcs D rev
  have adj {v w} : adjacentIn D v w → adjacentIn D' v w := by
    rintro ⟨e,he⟩; refine ⟨e,?_⟩; cases eq : rev e <;> simp [D',flipArcs,eq] <;> tauto
  obtain ⟨p,hp,join,cross,desc⟩ := (T.flip rev).bags b root d ⟨hd.1,fun j ↦ (hd.2 j).imp_right
    (fun ⟨v,hb,hr,ha⟩ ↦ ⟨v,hb,hr,adj ha⟩)⟩
  have no (e) : b (D'.tail e) ≠ k := by
    by_cases h : b (D.tail e) = k
    · simpa [D',flipArcs,rev,h] using (show b (D.head e) ≠ k from fun h' ↦ hloop e ((honly _ h).trans (honly _ h').symm))
    simpa [D',flipArcs,rev,h] using h
  have cc (i j) : Crosses D' b (leftCorner i) (rightCorner j) := by
    obtain ⟨e,he⟩ := hh i j; refine ⟨e,?_⟩; cases eq : rev e <;> simp only [D',flipArcs,eq,Bool.false_eq_true,if_false,if_true] <;> tauto
  choose s t hs using fun i j ↦ Crosses.contacts cross (cc i j)
  let g : Fin 6 ↪ Option (Fin 6) := ⟨some,Option.some_injective _⟩
  obtain ⟨Q,hQ⟩ := grid_from_bags (G := G) (H := sameGraph G p) inf_le_left p g s t
    (fun l _ _ ha hb ↦ (join l ha).trans (join l hb).symm) (fun _ _ h ↦ sameGraph_const p h) hs
  refine ⟨Q,?_⟩
  rcases desc _ k (hQ k) with ⟨i,eq,hi⟩|⟨e,h⟩
  · exact eq.trans (congrArg T.point (honly i hi))
  exact (no e h).elim

private theorem reach_recode {B C : Type} (f : V → B) (g : V → C) {s : B}
    (hg : ∀ {u v}, f u = s → f v = s → g u = g v) {u v} (hu : f u = s)
    (h : (sameGraph G f).Reachable u v) : (sameGraph G g).Reachable u v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | cons e _ ih =>
    have hv := (e.2.2.elim id Eq.symm).symm.trans hu
    exact (show (sameGraph G g).Adj _ _ from ⟨e.1,e.1.ne,Or.inl (hg hu hv)⟩).reachable.trans (ih hv)

private theorem Drawing.contractBags {r : ℕ} {A : Matrix (Fin r) α F} {S : Set α}
    (T : Drawing (edgeGraph A S) D) (hA : Represents A M) (hS : S ⊆ M.E)
    (he : ∀ j ∈ S, ∃ a c, A.col j = endCol a c)
    (b : Fin n → Fin q) (root : Fin q → Fin n) (d : Fin n → ℕ) (hd : Descends D b root d) :
    ∃ (C : Set α) (L : (Fin r → F) →ₗ[F] (Fin r → F)) (g : Fin q ↪ Fin r),
      C ⊆ S ∧ Represents (fun i j ↦ L (A.col j) i) (M.contract C) ∧
      (∀ u, L (atomV (T.point u)) = atomV (g (b u))) ∧
      ∀ a c, a ≠ c → Crosses D b a c → endCol (g a) (g c) ∈ (fun j ↦ L (A.col j)) '' (M.contract C).E := by
  classical
  obtain ⟨p,hp,join,cross,_⟩ := T.bags b root d hd
  let g : Fin q ↪ Fin r := ⟨fun k ↦ T.point (root k),fun i j eq ↦
    (hd.1 i).symm.trans ((congrArg b (T.point.injective eq)).trans (hd.1 j))⟩
  let f (v) := (p v).elim v g
  have tagged {v k} (h : p v = some k) : f v = g k := by simp [f,h]
  have fp (u) : f (T.point u) = g (b u) := tagged (hp _)
  have fix (k) : f (g k) = g k := (fp (root k)).trans (congrArg g (hd.1 _))
  have idem (v) : f (f v) = f v := by cases eq : p v with
    | none => simp [f,eq]
    | some k => rw [tagged eq,fix]
  have reach (v) : (sameGraph (edgeGraph A S) f).Reachable v (f v) := by
    cases eq : p v with
    | none => simp [f,eq]
    | some k => rw [tagged eq]; exact reach_recode p f (fun a b ↦ (tagged a).trans (tagged b).symm) eq (join k eq)
  obtain ⟨C,L,hC,hL,atom,ends,zero⟩ := contract_fibres hA hS he f idem reach
  refine ⟨C,L,g,hC,hL,fun u ↦ (atom _).trans (congrArg atomV (fp u)),?_⟩
  intro a c hac hh
  obtain ⟨u,v,hu,hv,_,j,hj,eq⟩ := Crosses.contacts cross hh
  have hj' : L (A.col j) = endCol (g a) (g c) := by rw [eq,ends,tagged hu,tagged hv]
  refine ⟨j,⟨hS hj,fun h ↦ ?_⟩,hj'⟩
  have hz := congrFun (hj'.symm.trans (zero j h)) (g a)
  rw [endCol_left (g.injective.ne hac)] at hz; exact one_ne_zero hz

end BagMinors

section GridPins

open SimpleGraph
open GroupOptimization.Polyhedra (Digraph)

/-- Labels added to the grid remember the original line on which they lie. -/
private structure Subgrid (k : ℕ) where
  n : ℕ
  m : ℕ
  graph : Digraph n m
  tag : Fin n → Fin 6 ⊕ Fin 9
  origin : Fin m → Fin 9
  corner : Fin 6 → Fin n
  pin : Fin k → Fin n
  positive : 0 < m
  bound : n + m ≤ 15 + 2 * k

private def initialGrid : Subgrid 0 where
  n := 6; m := 9; graph := k33; tag := Sum.inl; origin := id; corner := id; pin := Fin.elim0
  positive := by decide
  bound := by decide

private def Subgrid.add {k} (P : Subgrid k) : (Fin P.n ⊕ Fin P.m) → Subgrid (k+1)
  | .inl j => {
      n := P.n, m := P.m, graph := P.graph, tag := P.tag, origin := P.origin,
      corner := P.corner, pin := Fin.lastCases j P.pin, positive := P.positive, bound := by have := P.bound; omega }
  | .inr e => {
      n := P.n+1, m := P.m+1, graph := splitEdge P.graph e,
      tag := Fin.lastCases (.inr (P.origin e)) P.tag, origin := Fin.lastCases (P.origin e) P.origin,
      corner := fun i ↦ (P.corner i).castSucc, pin := Fin.lastCases (Fin.last P.n) (fun i ↦ (P.pin i).castSucc),
      positive := by omega, bound := by have := P.bound; omega }

private def Subgrid.place {k} (P : Subgrid k) (a : ℕ) : Fin P.n ⊕ Fin P.m :=
  if h : a < P.n then .inl ⟨a,h⟩ else .inr ⟨(a-P.n) % P.m,Nat.mod_lt _ P.positive⟩

private def Subgrid.insert {k} (P : Subgrid k) (a : ℕ) : Subgrid (k+1) := P.add (P.place a)

private def OnOldLine (loc : Fin 6 ⊕ Fin 9) (e : Fin 9) : Prop :=
  match loc with
  | .inl c => k33.tail e = c ∨ k33.head e = c
  | .inr i => i = e

private instance (loc : Fin 6 ⊕ Fin 9) (e : Fin 9) : Decidable (OnOldLine loc e) :=
  match loc with
  | .inl _ => inferInstanceAs (Decidable (_ ∨ _))
  | .inr _ => inferInstanceAs (Decidable (_ = _))

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private def Grid.marks (T : Grid G) (z : V) : (Fin 6 ⊕ Fin 9) → Prop
  | .inl c => z = T.corner c
  | .inr e => z ∈ T.drawing.inside e

private structure Pinned (T : Grid G) (P : Subgrid k) where
  drawing : Drawing G P.graph
  all_vertices : drawing.vertices = T.vertices
  base : ∀ i, drawing.point (P.corner i) = T.corner i
  correct : ∀ u, T.marks (drawing.point u) (P.tag u)
  trace : ∀ e z, z ∈ drawing.inside e → z ∈ T.drawing.inside (P.origin e)

private def Grid.initial (T : Grid G) : Pinned T initialGrid where
  drawing := T.drawing
  all_vertices := T.drawing_vertices
  base _ := rfl
  correct _ := rfl
  trace _ _ h := h

private theorem Pinned.on_line {P : Subgrid k} {T : Grid G} (U : Pinned T P) (a : Fin P.n) (e : Fin 9)
    (he : OnOldLine (P.tag a) e) : U.drawing.point a ∈ T.line (edgeIJ e).1 (edgeIJ e).2 := by
  have h := U.correct a
  cases eq : P.tag a with
  | inl c =>
    rw [eq] at h he; change U.drawing.point a = T.corner c at h; rw [h]
    change k33.tail e = c ∨ k33.head e = c at he
    rcases he with rfl|rfl
    · rw [(by decide : ∀ e, k33.tail e = leftCorner (edgeIJ e).1)]; simp [Grid.line]
    · rw [(by decide : ∀ e, k33.head e = rightCorner (edgeIJ e).2)]; simp [Grid.line]
  | inr f =>
    rw [eq] at h he; obtain rfl : f = e := he
    change U.drawing.point a ∈ T.inside _ _ at h; simp [Grid.line,h]

private theorem Pinned.next [Fintype V] {T : Grid G} {P : Subgrid k} (U : Pinned T P) {z : V} (hz : z ∈ T.vertices) :
    ∃ a : Fin (15+2*k), ∃ Q : Pinned T (P.insert a),
      (∀ i, Q.drawing.point ((P.insert a).pin i.castSucc) = U.drawing.point (P.pin i)) ∧
      Q.drawing.point ((P.insert a).pin (Fin.last k)) = z := by
  classical
  rw [← U.all_vertices] at hz
  rcases hz with ⟨i,rfl⟩|⟨e,he⟩
  · let a : Fin (15+2*k) := ⟨i.val,by have := P.bound; have := i.isLt; omega⟩
    refine ⟨a,?_⟩
    have eq : P.place a = Sum.inl i := by simp [Subgrid.place,a,i.isLt]
    rw [show P.insert a = P.add (Sum.inl i) from congrArg P.add eq]
    let Q : Pinned T (P.add (.inl i)) := ⟨U.drawing,U.all_vertices,U.base,U.correct,U.trace⟩
    refine ⟨Q,fun j ↦ ?_,?_⟩ <;> simp only [Q,Subgrid.add,Fin.lastCases_castSucc,Fin.lastCases_last] <;> rfl
  let a : Fin (15+2*k) := ⟨P.n+e.val,by have := P.bound; have := e.isLt; omega⟩
  refine ⟨a,?_⟩
  have eq : P.place a = Sum.inr e := by simp [Subgrid.place,a,Nat.mod_eq_of_lt e.isLt]
  rw [show P.insert a = P.add (Sum.inr e) from congrArg P.add eq]
  obtain ⟨D,old,last,vert,sub⟩ := U.drawing.split he
  let Q : Pinned T (P.add (.inr e)) := {
    drawing := D, all_vertices := vert.trans U.all_vertices
    base := fun i ↦ (old _).trans (U.base i)
    correct := fun j ↦ by
      induction j using Fin.lastCases with
      | last => change T.marks (D.point (Fin.last P.n)) _; rw [last]; simpa only [Subgrid.add,Fin.lastCases_last,Grid.marks] using U.trace e z he
      | cast i => change T.marks (D.point i.castSucc) _; rw [old]; simpa only [Subgrid.add,Fin.lastCases_castSucc] using U.correct i
    trace := fun j z h ↦ by
      have hh := U.trace _ z (sub j z h)
      induction j using Fin.lastCases <;> simpa [Subgrid.add] using hh }
  refine ⟨Q,fun i ↦ ?_,?_⟩
  · change D.point (Fin.lastCases _ _ i.castSucc) = _; rw [Fin.lastCases_castSucc,old]
  change D.point (Fin.lastCases _ _ (Fin.last k)) = _; rw [Fin.lastCases_last,last]

end GridPins

section GraftObstructions

open GroupOptimization.Polyhedra (Digraph)
open private Lift Cert Cert.direct Cert.test Cert.sound from GroupOptimization.Matroid.R10R12
open private atomV pushV pushV_endCol restriction_of_display from GroupOptimization.Matroid.TutteGraphic

private def fourVector {n : ℕ} (t : Fin 4 → Fin n) : Fin n → F := endCol (t 0) (t 1) + endCol (t 2) (t 3)

private theorem push_four {n r : ℕ} (f : Fin n → Fin r) (t : Fin 4 → Fin n) :
    pushV f (fourVector t) = fourVector (f ∘ t) := by
  simp only [fourVector,map_add,pushV_endCol,Function.comp_apply]

private inductive GraftShape where
  | complete | theta | twelve
  deriving DecidableEq

private abbrev GraftShape.n : GraftShape → ℕ | .complete => 4 | .theta => 5 | .twelve => 7

private instance (s : GraftShape) : NeZero s.n := ⟨by cases s <;> decide⟩

private def GraftShape.edges : (s : GraftShape) → List (Fin s.n × Fin s.n)
  | .complete => [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  | .theta => [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
  | .twelve => [(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(0,6),(6,3),(6,1)]

private def GraftShape.mark : (s : GraftShape) → Fin 4 → Fin s.n
  | .complete => ![0,1,2,3]
  | .theta => ![0,2,3,4]
  | .twelve => ![0,2,3,6]

private theorem GraftShape.sound {r : ℕ} {A : Matrix (Fin r) α F} (s : GraftShape) (hr : Regular M)
    (hA : Represents A M) (g : Fin s.n ↪ Fin r)
    (he : ∀ e ∈ s.edges, endCol (g e.1) (g e.2) ∈ A.col '' M.E)
    (hz : pushV g (fourVector s.mark) ∈ A.col '' M.E) : HasExceptional M := by
  cases s with
  | theta =>
    exact (no_star_display hr hA g
      (fun i ↦ he (0,i.succ.succ) ((by decide : ∀ i : Fin 3, (0,i.succ.succ) ∈ GraftShape.theta.edges) i))
      (fun i ↦ he (1,i.succ.succ) ((by decide : ∀ i : Fin 3, (1,i.succ.succ) ∈ GraftShape.theta.edges) i))
      (by rw [push_four] at hz; exact hz)).elim
  | complete =>
    let B : Mat F 3 4 := bitColumns ![3,6,5,7]
    let U : Mat F 4 3 := bitColumns ![9,10,12]
    have cases' : ∀ j, (∃ e ∈ GraftShape.complete.edges, (U * tableau B).col j = endCol e.1 e.2) ∨
        (U * tableau B).col j = fourVector GraftShape.complete.mark := by unfold GraftShape.edges GraftShape.mark; decide
    have hl := lift_of_columns hr hA ((pushV g).comp U.mulVecLin) ((pushV_injective g).comp
      (inj_of_left_inverse_matrix (U := U) (V := bitColumns ![1,2,4,0]) (by decide)))
      (B := B) (by intro i j; exact (by decide : ∀ i j, (tableau B).col i = (tableau B).col j → i = j) i j)
      (by intro j; change pushV g ((U * tableau B).col j) ∈ _
          rcases cases' j with ⟨e,he',eq⟩|eq
          · rw [eq,pushV_endCol]; exact he e he'
          rw [eq]; exact hz)
    let c : Cert 3 4 := Cert.direct [] ![0,1,2] ![0,1,2,3]
    exact Bool.noConfusion ((by decide : Cert.test B c = true).symm.trans (Cert.sound hl c))
  | twelve =>
    let U : Mat F 7 6 := bitColumns ![65,66,17,33,77,72]
    have cases' : ∀ j, (∃ e ∈ GraftShape.twelve.edges, (U * tableau r12Block).col j = endCol e.1 e.2) ∨
        (U * tableau r12Block).col j = fourVector GraftShape.twelve.mark := by unfold GraftShape.edges GraftShape.mark; decide
    obtain ⟨R,hR,_⟩ := exists_column_matroid (tableau r12Block) univ
    refine Or.inr ⟨R,hR,restriction_of_display hR.2 hA ((pushV g).comp U.mulVecLin) ((pushV_injective g).comp
      (inj_of_left_inverse_matrix (U := U) (V := bitColumns ![1,2,49,32,5,9,0]) (by decide)))
      (by intro i j; exact (by decide : ∀ i j, (tableau r12Block).col i = (tableau r12Block).col j → i = j) i j) ?_⟩
    intro j _; change pushV g ((U * tableau r12Block).col j) ∈ _
    rcases cases' j with ⟨e,he',eq⟩|eq
    · rw [eq,pushV_endCol]; exact he e he'
    rw [eq]; exact hz

private def GraftShape.fits {n m : ℕ} (s : GraftShape) (D : Digraph n m) (t : Fin 4 → Fin n)
    (b : Fin n → Fin s.n) (root : Fin s.n → Fin n) (d : Fin n → ℕ) : Prop :=
  Descends D b root d ∧ (∀ e ∈ s.edges, Crosses D b e.1 e.2) ∧ fourVector (b ∘ t) = fourVector s.mark

private theorem Drawing.obstruction {n m r : ℕ} {D : Digraph n m} {A : Matrix (Fin r) α F} {S : Set α}
    (T : Drawing (edgeGraph A S) D) (hr : Regular M) (hA : Represents A M) (hS : S ⊆ M.E)
    (he : ∀ j ∈ S, ∃ a c, A.col j = endCol a c) {x : α} (hx : x ∈ M.E) (hxs : x ∉ S)
    (t : Fin 4 → Fin n) (hz : A.col x = fourVector (T.point ∘ t))
    (s : GraftShape) (b : Fin n → Fin s.n) (root : Fin s.n → Fin n) (d : Fin n → ℕ)
    (h : s.fits D t b root d) : HasExceptional M := by
  obtain ⟨C,L,g,hC,hL,atom,edges⟩ := T.contractBags hA hS he b root d h.1
  have hp : (M.contract C).IsMinor M := ⟨C,∅,by simp⟩
  apply HasExceptional.of_minor _ hp
  apply s.sound (regular_minor hr hp) hL g
  · intro e hm
    have hn : ∀ e ∈ s.edges, e.1 ≠ e.2 := by cases s <;> decide
    exact edges _ _ (hn _ hm) (h.2.1 _ hm)
  refine ⟨x,⟨hx,fun hh ↦ hxs (hC hh)⟩,?_⟩
  change L (A.col x) = pushV g (fourVector s.mark)
  rw [hz,← h.2.2,push_four]
  change L ((atomV _ - atomV _) + (atomV _ - atomV _)) = _
  simp only [Function.comp_apply,map_add,map_sub,atom]; rfl

end GraftObstructions

section AttachedStar

open SimpleGraph
open GroupOptimization.Polyhedra (Digraph)

private def pins3 (a : Fin 15) (b : Fin 17) (c : Fin 19) : Subgrid 3 :=
  ((initialGrid.insert a).insert b).insert c

private theorem Grid.pinThree {V : Type} [Fintype V] {G : SimpleGraph V} (T : Grid G)
    (p : Fin 3 → V) (hp : ∀ i, p i ∈ T.vertices) :
    ∃ a b c, ∃ U : Pinned T (pins3 a b c), ∀ i, U.drawing.point ((pins3 a b c).pin i) = p i := by
  obtain ⟨a,Q₁,_,q₁⟩ := T.initial.next (hp 0)
  obtain ⟨b,Q₂,old₂,q₂⟩ := Q₁.next (hp 1)
  obtain ⟨c,Q₃,old₃,q₃⟩ := Q₂.next (hp 2)
  refine ⟨a,b,c,Q₃,fun i ↦ ?_⟩
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · exact (old₃ 0).trans ((old₂ 0).trans q₁)
  · exact (old₃ 1).trans q₂
  exact q₃

private def starGraph {n m : ℕ} (D : Digraph n m) (p : Fin 3 → Fin n) : Digraph (n+1) (m+3) where
  tail := Fin.addCases (fun e ↦ (D.tail e).castSucc) (fun _ ↦ Fin.last n)
  head := Fin.addCases (fun e ↦ (D.head e).castSucc) (fun i ↦ (p i).castSucc)

/-- Add three disjoint arms to a drawing. The centre and all internal
vertices of the arms are outside the previous drawing. -/
private def Drawing.star {n m : ℕ} {D : Digraph n m} {V : Type} [Fintype V] {G : SimpleGraph V}
    (T : Drawing G D) (p : Fin 3 → Fin n) (v : V) (hv : v ∉ T.vertices) (l : Fin 3 → List V)
    (hc : ∀ i, List.IsChain G.Adj (v :: l i ++ [T.point (p i)])) (hn : ∀ i, (l i).Nodup)
    (ho : ∀ i z, z ∈ l i → z ∉ T.vertices ∧ z ≠ v)
    (hu : ∀ i j z, z ∈ l i → z ∈ l j → i = j) : Drawing G (starGraph D p) where
  point := addBasisLabel T.point v (fun h ↦ hv (Or.inl h))
  inside := Fin.addCases T.inside l
  chain e := by
    induction e using Fin.addCases with
    | left e => simpa only [starGraph,Fin.addCases_left,addBasis_cast] using T.chain e
    | right i => simpa only [starGraph,Fin.addCases_right,addBasis_cast,addBasis_last] using hc i
  nodup e := by
    induction e using Fin.addCases with
    | left e => simpa only [Fin.addCases_left] using T.nodup e
    | right i => simpa only [Fin.addCases_right] using hn i
  off e z hz := by
    rw [addBasis_range]
    induction e using Fin.addCases with
    | left e =>
      rw [Fin.addCases_left] at hz
      rintro (h|rfl)
      · exact T.off _ _ hz h
      exact hv (Or.inr ⟨e,hz⟩)
    | right i =>
      rw [Fin.addCases_right] at hz
      exact fun h ↦ h.elim (fun hh ↦ (ho i z hz).1 (Or.inl hh)) (ho i z hz).2
  unique e f z he hf := by
    induction e using Fin.addCases <;> induction f using Fin.addCases
    · rename_i e f; rw [Fin.addCases_left] at he hf; exact congrArg _ (T.unique e f z he hf)
    · rename_i e i; rw [Fin.addCases_left] at he; rw [Fin.addCases_right] at hf
      exact ((ho i z hf).1 (Or.inr ⟨e,he⟩)).elim
    · rename_i i e; rw [Fin.addCases_right] at he; rw [Fin.addCases_left] at hf
      exact ((ho i z he).1 (Or.inr ⟨e,hf⟩)).elim
    · rename_i i j; rw [Fin.addCases_right] at he hf; exact congrArg _ (hu i j z he hf)

private def twinGraph (P : Subgrid 3) (v : Fin 6) : Digraph (P.n+1) (P.m+3+1+1) :=
  appendArc (appendArc (starGraph P.graph P.pin) (P.corner v).castSucc (P.pin 0).castSucc)
    (P.corner v).castSucc (P.pin 1).castSucc

private def twinMarks (P : Subgrid 3) (v : Fin 6) : Fin 4 → Fin (P.n+1) :=
  ![(P.corner v).castSucc,(P.pin 0).castSucc,(P.pin 1).castSucc,Fin.last P.n]

private def Drawing.link {n m : ℕ} {D : Digraph n m} {V : Type} {G : SimpleGraph V}
    (T : Drawing G D) (a b : Fin n) (h : G.Adj (T.point a) (T.point b)) : Drawing G (appendArc D a b) :=
  T.append a b [] (by simpa using h) (by simp) (by simp)

end AttachedStar

section GridSymmetry

open SimpleGraph

private def rotCorner (swap : Bool) (a b : Fin 3) (c : Fin 6) : Fin 6 :=
  Fin.addCases (fun i ↦ if swap then rightCorner (i+a) else leftCorner (i+a))
    (fun j ↦ if swap then leftCorner (j+b) else rightCorner (j+b)) c

private def rotLine (swap : Bool) (a b : Fin 3) (ij : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if swap then (ij.2+b,ij.1+a) else (ij.1+a,ij.2+b)

private theorem rotCorner_bij (s : Bool) (a b : Fin 3) : Function.Bijective (rotCorner s a b) :=
  (by decide : ∀ s a b, Function.Bijective (rotCorner s a b)) s a b

private theorem rotLine_bij (s : Bool) (a b : Fin 3) : Function.Bijective (rotLine s a b) :=
  (by decide : ∀ s a b, Function.Bijective (rotLine s a b)) s a b

private def Grid.rotate {V : Type} {G : SimpleGraph V} (T : Grid G) (s : Bool) (a b : Fin 3) : Grid G where
  corner := (⟨rotCorner s a b,(rotCorner_bij s a b).1⟩ : Fin 6 ↪ Fin 6).trans T.corner
  inside i j := let e := rotLine s a b (i,j); if s then (T.inside e.1 e.2).reverse else T.inside e.1 e.2
  chain i j := by
    cases s with
    | false => simpa only [rotCorner,leftCorner,rightCorner,Fin.addCases_left,Fin.addCases_right,rotLine,
        Bool.false_eq_true,if_false,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk] using T.chain (i+a) (j+b)
    | true =>
      have hc := List.isChain_reverse.mpr ((T.chain (j+b) (i+a)).imp (fun _ _ h ↦ h.symm) : List.IsChain (fun a b ↦ G.Adj b a) _)
      simpa only [rotCorner,leftCorner,rightCorner,Fin.addCases_left,Fin.addCases_right,rotLine,if_true,
        Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.cons_append,List.append_nil,List.append_assoc] using hc
  nodup i j := by cases s <;> simp [T.nodup]
  off i j z h := by
    rintro ⟨k,rfl⟩
    have hi : T.corner (rotCorner s a b k) ∈ T.inside (rotLine s a b (i,j)).1 (rotLine s a b (i,j)).2 := by
      cases s <;> simpa using h
    exact T.off _ _ _ hi (mem_range_self _)
  unique i j k l z h h' := by
    have a₁ : z ∈ T.inside (rotLine s a b (i,j)).1 (rotLine s a b (i,j)).2 := by cases s <;> simpa using h
    have a₂ : z ∈ T.inside (rotLine s a b (k,l)).1 (rotLine s a b (k,l)).2 := by cases s <;> simpa using h'
    have eq := T.unique _ _ _ _ z a₁ a₂
    exact Prod.mk.inj ((rotLine_bij s a b).1 (Prod.ext eq.1 eq.2))

private theorem Grid.rotate_line {V : Type} {G : SimpleGraph V} (T : Grid G) (s : Bool) (a b i j : Fin 3) (z : V) :
    z ∈ (T.rotate s a b).line i j ↔ z ∈ T.line (rotLine s a b (i,j)).1 (rotLine s a b (i,j)).2 := by
  cases s <;> simp only [Grid.rotate,Grid.line,rotCorner,rotLine,leftCorner,rightCorner,Fin.addCases_left,Fin.addCases_right,
    Bool.false_eq_true,if_false,if_true,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    List.mem_append,List.mem_cons,List.mem_reverse,List.not_mem_nil,or_false] <;> tauto

private theorem Grid.vertices_iff_line {V : Type} {G : SimpleGraph V} (T : Grid G) (z : V) :
    z ∈ T.vertices ↔ ∃ i j, z ∈ T.line i j := by
  constructor
  · rintro (⟨k,rfl⟩|⟨i,j,h⟩)
    · induction k using Fin.addCases (m := 3) (n := 3) with
      | left i => exact ⟨i,0,by simp [Grid.line,leftCorner]⟩
      | right j => exact ⟨0,j,by simp [Grid.line,rightCorner]⟩
    exact ⟨i,j,by simp [Grid.line,h]⟩
  rintro ⟨i,j,h⟩; exact T.line_mem h

private theorem Grid.rotate_vertices {V : Type} {G : SimpleGraph V} (T : Grid G) (s : Bool) (a b : Fin 3) :
    (T.rotate s a b).vertices = T.vertices := by
  ext z; rw [Grid.vertices_iff_line,Grid.vertices_iff_line]
  constructor
  · rintro ⟨i,j,h⟩; exact ⟨_,_,(T.rotate_line s a b i j z).mp h⟩
  rintro ⟨i,j,h⟩; obtain ⟨⟨k,l⟩,eq⟩ := (rotLine_bij s a b).2 (i,j)
  exact ⟨k,l,(T.rotate_line s a b k l z).mpr (by rw [eq]; exact h)⟩

/-- Normalize the first pinned place to vertex 0 or line 0. -/
private theorem Grid.firstPin {V : Type} [Fintype V] {G : SimpleGraph V} (T : Grid G) {z : V} (hz : z ∈ T.vertices) :
    ∃ (s : Bool) (i j : Fin 3) (a : Fin 15), (a = 0 ∨ a = 6) ∧
      ∃ Q : Pinned (T.rotate s i j) (initialGrid.insert a),
        Q.drawing.point ((initialGrid.insert a).pin 0) = z := by
  rcases hz with ⟨c,rfl⟩|⟨i,j,h⟩
  · obtain ⟨s,a,b,eq⟩ := (by decide : ∀ c, ∃ s a b, rotCorner s a b 0 = c) c
    refine ⟨s,a,b,0,Or.inl rfl,?_⟩
    let H := T.rotate s a b
    let Q : Pinned H (initialGrid.insert 0) := ⟨H.drawing,H.drawing_vertices,fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ h ↦ h⟩
    exact ⟨Q,congrArg T.corner eq⟩
  let H := T.rotate false i j
  have hi : z ∈ H.drawing.inside 0 := by simpa [H,Grid.drawing,edgeIJ,Grid.rotate,rotLine] using h
  obtain ⟨D,old,last,vert,sub⟩ := H.drawing.split hi
  let Q : Pinned H (initialGrid.insert 6) := {
    drawing := D, all_vertices := vert.trans H.drawing_vertices
    base := fun c ↦ old c
    correct := by
      change ∀ u : Fin (6+1), H.marks (D.point u) (Fin.lastCases (.inr 0) Sum.inl u)
      intro u; induction u using Fin.lastCases with
      | last => rw [Fin.lastCases_last,last]; exact hi
      | cast c => rw [Fin.lastCases_castSucc,old]; rfl
    trace := fun e w hw ↦ sub e w hw }
  exact ⟨false,i,j,6,Or.inr rfl,Q,last⟩

end GridSymmetry

section SpatialCertificates

set_option maxRecDepth 16000

open GroupOptimization.Polyhedra (Digraph)

/-- Packed data for a partition into connected vertex sets. Each parent
arc decreases distance to the group's named root. -/
private def digit (word start width i : ℕ) := (word >>> (start+width*i)) % 2^width
private def readFin (k : ℕ) [NeZero k] (word start width i : ℕ) : Fin k := Fin.ofNat k (digit word start width i)

private def groups {n : ℕ} (q word : ℕ) [NeZero q] (i : Fin n) : Fin q := readFin q word 0 4 i
private def roots {q : ℕ} (n word : ℕ) [NeZero n] (i : Fin q) : Fin n := readFin n word 64 4 i
private def distance {n : ℕ} (word : ℕ) (i : Fin n) := digit word 96 4 i

private def descentAt {n m q : ℕ} [NeZero n] [NeZero m] [NeZero q]
    (D : Digraph n m) (word : ℕ) (i : Fin n) : Prop :=
  let b := groups (n := n) q word
  let e := readFin m word 160 5 i
  let u := D.tail e; let v := D.head e
  i = roots n word (b i) ∨
    (u = i ∧ b v = b i ∧ distance word v < distance word i) ∨
    (v = i ∧ b u = b i ∧ distance word u < distance word i)

private instance {n m q : ℕ} [NeZero n] [NeZero m] [NeZero q] (D : Digraph n m) (w : ℕ) (i : Fin n) :
    Decidable (descentAt (q := q) D w i) := inferInstanceAs (Decidable (_ ∨ (_ ∨ _)))

private def connectedCode {n m : ℕ} [NeZero n] [NeZero m] (q : ℕ) [NeZero q] (D : Digraph n m) (word : ℕ) : Prop :=
  (∀ i : Fin q, groups q word (roots n word i) = i) ∧ ∀ i, descentAt (q := q) D word i

private instance {n m : ℕ} [NeZero n] [NeZero m] (q : ℕ) [NeZero q] (D : Digraph n m) (w : ℕ) :
    Decidable (connectedCode q D w) := inferInstanceAs (Decidable (_ ∧ _))

private theorem code_descends {n m q : ℕ} [NeZero n] [NeZero m] [NeZero q] {D : Digraph n m} {w : ℕ}
    (h : connectedCode q D w) : Descends D (groups q w) (roots n w) (distance w) := by
  refine ⟨h.1,fun i ↦ ?_⟩
  let e := readFin m w 160 5 i
  rcases h.2 i with h|⟨eq,hv,hd⟩|⟨eq,hu,hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨D.head e,hv,hd,e,Or.inl ⟨eq,rfl⟩⟩
  exact Or.inr ⟨D.tail e,hu,hd,e,Or.inr ⟨rfl,eq⟩⟩

private def crossesAt {n m q : ℕ} [NeZero m] [NeZero q] (D : Digraph n m) (w j : ℕ) (a c : Fin q) : Prop :=
  let e := readFin m w 240 5 j
  let u := groups q w (D.tail e); let v := groups q w (D.head e)
  (u = a ∧ v = c) ∨ (u = c ∧ v = a)

private instance {n m q : ℕ} [NeZero m] [NeZero q] (D : Digraph n m) (w j : ℕ) (a c : Fin q) :
    Decidable (crossesAt D w j a c) := inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem code_crosses {n m q : ℕ} [NeZero m] [NeZero q] {D : Digraph n m} {w j : ℕ} {a c : Fin q}
    (h : crossesAt D w j a c) : Crosses D (groups q w) a c := ⟨_,h⟩

private def rootCode (P : Subgrid 3) (w : ℕ) : Prop :=
  let D := starGraph P.graph P.pin
  let b := groups (n := P.n+1) 6 w
  connectedCode 6 D w ∧ (∀ j, b j = b (Fin.last P.n) → j = Fin.last P.n) ∧
    (∀ e, D.tail e ≠ D.head e) ∧ ∀ e : Fin 9, crossesAt D w e (k33.tail e) (k33.head e)

private instance (P : Subgrid 3) (w : ℕ) : Decidable (rootCode P w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def shapeOf (w : ℕ) : GraftShape :=
  if w >>> 320 = 1 then .complete else if w >>> 320 = 2 then .theta else .twelve

private def shapeWitness (s : GraftShape) {n m : ℕ} [NeZero n] [NeZero m]
    (D : Digraph n m) (t : Fin 4 → Fin n) (w : ℕ) : Prop :=
  connectedCode s.n D w ∧
    (∀ j : Fin s.edges.length, crossesAt (q := s.n) D w j.val (s.edges.get j).1 (s.edges.get j).2) ∧
    fourVector (n := s.n) (groups (n := n) s.n w ∘ t) = fourVector (n := s.n) s.mark

private instance (s : GraftShape) {n m : ℕ} [NeZero n] [NeZero m] (D : Digraph n m) (t : Fin 4 → Fin n) (w : ℕ) :
    Decidable (shapeWitness s D t w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private abbrev shapeCode {n m : ℕ} [NeZero n] [NeZero m] (D : Digraph n m) (t : Fin 4 → Fin n) (w : ℕ) : Prop :=
  shapeWitness (shapeOf w) D t w

private theorem shape_fits {n m : ℕ} [NeZero n] [NeZero m] {D : Digraph n m} {t : Fin 4 → Fin n} {w : ℕ}
    (h : shapeCode D t w) : (shapeOf w).fits D t (groups _ w) (roots n w) (distance w) := by
  refine ⟨code_descends h.1,?_,h.2.2⟩
  intro e he; obtain ⟨j,hj,hv⟩ := List.mem_iff_getElem.mp he
  subst e; exact code_crosses (h.2.1 ⟨j,hj⟩)

private def needRoot (P : Subgrid 3) : Prop := Function.Injective P.pin ∧ ¬∃ e, ∀ i, OnOldLine (P.tag (P.pin i)) e
private instance (P : Subgrid 3) : Decidable (needRoot P) := inferInstanceAs (Decidable (_ ∧ ¬∃ _, ∀ _, _))

private def needTwin (P : Subgrid 3) : Prop :=
  Function.Injective (![P.corner 0,P.pin 0,P.pin 1,P.pin 2] : Fin 4 → Fin P.n) ∧
    ∃ i j : Fin 3, i ≠ j ∧ OnOldLine (P.tag (P.pin 0)) (gridEdge 0 i) ∧ OnOldLine (P.tag (P.pin 1)) (gridEdge 0 j)

private instance (P : Subgrid 3) : Decidable (needTwin P) := inferInstanceAs (Decidable (_ ∧ ∃ _ _, _))

end SpatialCertificates

section SpatialData

private def branchWords : Array ℕ := #[
  0,15987482892564465298223158636527098103033931964529452249436463854948891526435976774160,15987482892564465298223158636527385445947844318690394439504054537920820040021386207760,16220841527347026166107330049522041508053931465158643805835638805231164754901282730512,21806299916416324903854499197008063486466460691806636057201992879351020739829392749072,
  15989380088052340952491854533784322495094840857903160769431253993198090388975014650384,16281551782959047102705598323916181037536837442338441959032622857918668017660236804624,23749028096000994874999083539792682386698468683931452555032065915278683024913345032720,15989380088052340952491854529076208850640917930864047283962128582276491484981298987536,16110796893816449019424320899821954216152738549263753359842283461910761863922633146896,
  17932048980278070023411316439038278624976665151834081516817774200066573492418524742160,15985585812870445728335436561294208264695617915735682727255523401621297881676520882704,15985585812870445728335436561294351936152574092816153822289318743107262138469225599504,16160134977138399929700223642064969194605284237182944054964093371197311905232143331856,19863690309740285338827094158381749456109749396584244029312538990267729550416933040656,
  15987483008358321382604132458551288985299570632028920152216518198384532487422837264912,16220845232750420866298491916459108724088190214362742208161077423884815167991080628752,21806418489324955309971678501166368356341757388709060527142612026195391835500868547088,15987483008358321382604132449135492710762593309193435694375438316872131256873800434192,15987492271725460367899766336383568839641891761751156301422478077504440751040180257296,
  15987720150557079406172359925651341371291217188039925637854424334055357185195320279568,15985585812870445728335436561294495607609530269896624917323114084593226395261930316304,15987482892564465298223158636527241774490888141609923344470259196434855783228681490960,15977996812573749693012695963284133556894048252907740510358593474876577221610606703125,15977996816079174269533010473080848579293447590232814814596565865169726114649936769556,
  15977996814441307040483448213777157919799344842769246419569157065732765277555040465429,15977996817946731617003762723573872942198744180094320723807129456025914170594387309076,15987483008358321382604132449135780053676505663354377884443028999844059770459209867792,15987492271725460367899766336383856182555804115912098491490068760476369264625589690896,15987720150557079406172359925651628714205129542200867827922015017027285698780729713168,
  15989380088052340952491854529076352522097874107944518378995923923762455741774003704336,16110796893816449019424320899822097887609694726344224454876078803396726120715337863696,17932048980278070023411316439038422296433621328914552611851569541552537749211229458960,16160134977138399929700223642069566681227881903758019096045544298748168122598694203920,16220841527347026166107330049517444021431333798583568764754187877680308537534731858448,
  15977996812518977434004566049067051334371017778917088509555449287174807429370535490069,15977996816133946528541140387296398306275612175365103600594259476316662701201244303891,15977996814386534781475318299560075697276314368778594418766012878030995485314952475157,15977996818001503876011892637789422669180908765226609509804823067172850757145694843411,16220845580126688578247078177761008633694490294992757883356935929781986435340688306704,
  16220845232750420866298491908617329041477436926141751242237160415434823272717308015120,16221082374949178889866719383563902268159390614029293829914229828592460339922819232272,16287243195729239668343057680258904277421033129171481187553304621587298356033441837584,16281551782959047102705598320773032683220899393844142978351553806443730271001388331536,18224220675184776173625060229165827023709976423855229855405282820208223417322605457936,
  19863690309740285338827094158528869028032874726986645343918968671895128506146559898128,21806299916416324903854499196860943914543335361404234742595563197723621784099765891600,15977996814271689722264723303917135236033441948541298788092807671011322970727586738708,15977996814381234240280983132349767185538637007664239574893645469860029349518965486099,15977996816139247069735475554410159598938738538402804697303371261867511026672003723796,
  15977996816248791587751735382842791548443933597525745484104209060716217405463399248403,21806418836701223021920264762610790351248585133166402475863449286169105841213552210448,21806427752692094295267312379145911454064160025914169085988796928428663311640543113744,21806418489324955309971678495036386192878201955274343190545590375847531539706180547088,23754719508771187440636542895992883541282136706937165510027768924870770624923474080272,
  23870444901765102941931549905683481878747153399050586020904256385335884057716746105360,23749028096000994874999083538076287380928673162568774656627934713752791401007429202448,15987483008358321382604132458551432656756526809109391247250313539870496744215558758928,15989380088052340952491854533784178823637884680822689674397458651712126132182293156368,15977996814441307040483448213777157919799344842769246419569157065732765277555023688213,
  15977996817946731617003762723573872942198744180094320723807129456025914170594353754644,15977996816308864387954200952314842209019070820883318403112558246640646246483352629781,15977996819814288964474515462111557231418470158208392707350530636933795139522951131668,15989380203846197036872828492335332450563829961769186723885246367594651309117422182928,15989391319886763819227589205366707167696429986374030011040725484341559624490143719952,
  15989676631594644566333112934490582457794826554302561535051850036647398678153852625424,15991277283540216606760550718218520266725526165541431308016385465892811364221253325328,16173402492186378707159250322200039047316697917388884773795074208124677196671517725200,19876615067991674748599474632299185846197232065018341121842672943008307046056222528016,16220845232750420866298491916463706210710787880937817249242528351435671385357648278032,
  16281551782959047102705598323911583550914239775763366917951171930367811800293669155344,15977996814386534781475318299560075697276314368778594418766012878030995485314969252373,15977996818001503876011892637789422669180908765226609509804823067172850757145678066195,15977996816254092128946071038097759986496040346892666402309414058938876454243029758485,15977996819869061223482645376327106958400634743340681493348224248080731726074275443219,
  16281555893634754133503444309883256015261677958009590878889219914671602891764565946896,16281555488362441802896760377601622367947446582250959934808577105388902419780888310288,16281851916110889332357044769540058492084997064098019360313849445622806233105042649616,16349850588931324793487146033556656845066862600164187794844773234184272541005812675088,16342262038571068039303866935699941357431236809135455760501214670777573501854005932560,
  20227599823022526181142790799563793053809496597926050188666170819074225627976699032080,21806418489324955309971678501313487928264882719111461841749041707822790791230512181776,23749028096000994874999083539645562814775343353529051240425636233651284069183701398032,15977996816139247069735475554410159598938738538402804697303371261867511026672037278228,15977996816248791587751735382842791548443933597525745484104209060716217405463416025619,
  15977996818006804417206228292947843888158464516516876680846772442775391995600097784340,15977996818116348935222488121380475837663659575639817467647610241624098374391744967187,23749147074181937611722946963123517103564874811128253816028822254298881319966202933776,23749157784950192063471023693656444290289797349288150773442327232944245607642970731024,23749146668909625281116263081058697339344089546055938257609510773835024403694801400336,
  25699344825945921600326947317681115479677068192874890461952326520707903832224618000912,25873881484231826946542367773589104889539168043007296507726125370714227069810799555088,25691756275585664846143668270041213875134888512532473813270099286120048348785087361552,15989380088052340952491854524368382549100907357987205216556378770199724901633256325648,15989380088052340952491854524368669892014819712148147406623969453171653415218665759248,
  16281552130335314814654184585213483460520539856393382593147030436264983067643276833296,23749028443377262586947669801089984809682171097986393189146473493624998074896385061392,15991277283540216606760550909670266867476245639633418230820780236594173783071215854096,16342262385947335751252453347652282916317875221845685240613625817097736349304927433232,25691756622961932558092254631919263636228608478383714181246157857697910378886808744464,
  15991277283540216606760550708802723992188548842705946850175305584380410133672216494608,16173402492186378707159250312784242772779720594553400315953994326612275966122480894480,19876615067991674748599474622883389571660254742182856664001593061495905815507185697296,15989389351419479937787488411616458677980205810544925823603418530832034395799636148752,15989389351419479937787488411616746020894118164705868013671009213803962909385045582352,
  16281551782959047102705598316069803868303486487542375952027254921917819905019896541712,23749037359368133860294717417625105912497745990734159799271821135884555545323375964688,15991286546907355592056184796918342996355544092191138837867819997226483277237595677200,16342262038571068039303867078508603324100821852994678599493850302750573186681547141648,25691765538952803831439302248454384739044183371131480791371505499957467849313799647760,
  15991286546907355592056184596050800121067847295263667457222345345012719627838596317712,16173411755553517692454884200032318901659019047111120923001034087244585460288860717584,19876624331358813733895108510131465700539553194740577271048632822128215309673565520400,15989617230251098976060082000884231209629531236833695160035364787382950829954776171024,15989617230251098976060082000884518552543443590994637350102955470354879343540185604624,
  16281788925157805126273825791016377094985440175429918539704324335075456972225407758864,23749028096000994874999083533515580651311787920094333903828614583303423773389013398032,15991514425738974630328778386186115528004869518479908174299766253777399711392735699472,16342499180769826062872094553455176550782775540882221187170919715908210253887058358800,25691756275585664846143668364344859477858225300491654895928298947376336077379437081104,
  15991514425738974630328778185318572652717172721552436793654291601563636061993736339984,16173639634385136730727477789300091433308344473399890259432980343795501894444000739856,19876852210190432772167702099399238232188878621029346607480579078679131743828705542672,15987483008358321382604132453843319012302603882070277761781188128948897840221843096080,15987483008358321382604132453843462683759560059150748856814983470434862097014547812880,
  16226536645520613431935951272806429450594983567770856477763210115104301723730853310992,21812109902095147875609137857513689082848550742117174796744744717414878391240641229328,15989380203846197036872828839145059659220985986636019681011794253857382464866829472272,16287246901132634368534220035245228906392318933223159125229805495937055005392235475472,23754838081679817846753722688342967909394988122514495788844429081487790695230796476944,
  15989380203846197036872828487627218806109907034730073238416120956673052405123706520080,15989391319886763819227589200658593523242507059334916525571600073419960720496428057104,15989676631594644566333112929782468813340903627263448049582724625725799774160136962576,16108899814122429449536598824589064377814424500469983837661343008583168219163177255440,16108899814122429449536598824589208049271380677550454932695138350069132475955881972240,
  16220845232750420866298491913320557856394849832443518268561459299960733638698799804944,21927835295089063376904144867204287420313567434230595307621232177879991824033913254416,16110797009610305103805295209890805024732806605035725756891949133491652843808163631632,16281555488362441802896760675759357312192185197895820916028054680793486920360181969424,23870563474673733348048729698033566246860004814627916299720916541952904128024068502032,
  16110797009610305103805294858372964171621727653129779314296275836307322784065040679440,16110808125650871886160055571404338888754327677734622601451754953054231099437762216464,16111093437358752633265579300528214178852724245663154125462879505360070153101471121936,17930151900584050453523594363805388786638351103040311994636833746738979847659068850704,17930151900584050453523594363805532458095307280120783089670629088224944104451773567504,
  18163514124976149937217953821713352196883926862454605145615188313725226785020016931344,21806418489324955309971678499597092922495087197748783943344910506296899167324596351504,17932049096071926107792290749107129433556733207606053913867439871647464472304055226896,18224224380588170873816222584152151652681262227906907793081783694557980066681399095824,23749146668909625281116263330426371749041524578146104935444594870369811471314751599120,
  17932049096071926107792290397589288580445654255700107471271766574463134412560932274704,17932060212112492890147051110620663297578254280304950758427245691210042727933653811728,17932345523820373637252574839744538587676650848233482282438370243515881781597362717200,4271974071841820591386720963827667562090494269028343368438892060855061756965797436604080952979746,4271974071841820407798363478062839718018697549492446618121143612531973566789534940073985837380114,
  4271974071841820591388588521175138314326863814486628633310123040562055071120423324909981275533602,4271974071841820591388588521175138314328433089920475303501081987917856987724448913771097284161826,4271974071841820591388588521175138314330345644355475932796313288085757960743075386085020390404386,4271974071841820591388588521175138314331571640788168643883002541085452390764245899107449862107426,4271974071841820591388588521175138314333140916222015314073961488441254307368271487968565870735650,
  4271974071841820407800231035410310470269190573855351914711006447669179915296264031936990517932562,4271974071841820407800231035410310470264482747553811904138130934829769950400060169160702772392466,4271974071841820407800231035410310470266052022987658574329089882185571867004085758021818781020690,4271974071841820591388588521175138314340987293391248665028754895992268105472526528467085633532194,4271974071841820650614374608714901521246956553706365631993823670200529002209374011115143593865506,
  4271974071841820467026017122950073677175159832720659257443819527019385457978558759086363395633682,4271974071841820650616242166062372273483326099164650896865054649907522316363999899421043916419362,4271974071841820650616242166062372273484907634562824494166880469233105944576550296127130426290466,4271974071841820650616242166062372273486464650032344237246972544619126149572051077143275933675810,4271974071841820650616242166062372273488033925466190907437934150430919636007822473618512502993186,
  4271974071841820467027884680297544429425652857083564554033682362156591806485287850949368076186130,4271974071841820650616242166062372273491172476333884247819852045142523469215873651340744520249634,4271974071841820467027884680297544429420945030782024543460806849317181841589083988173080330646034,4271974071841820650616242166062372273497449578069270928583686505337735350716103102978148274417954,4271974071841820467027884680297544429424083581649717883842724744028785674797135165895312347902482,
  4271974071841820711580777149509349163993546540847590897358526736783550905845805347927193756447522,4271974071841820706196444999974146076797495606010927377046204217786256976978015959497877481402930,6407961126352499424801096346832292980593524957078139613296810316721584086899812058630155688551744,4271974071841820711582644706856819916229916086305876162229777654910480993738524793338998787486498,4271974071841820711582644706856819916280132900188969608340463970296142325067343636894711063589666,
  4271974071841820711582644706856819916330742032930524721998890105598771522704639163555140312576802,4271974071841820711582644706856819916380566527955156500561879136363330105032914245832064586822434,4271974071841820711930020974568768502701496296864313670232375405745913128480105841411516251845410,4271974071841820706198312557321616829536033290300147103024339557417732936812890301379769758986802,4271974071841820706198312557321616829335166034767773318581615563523020170151581388069885140087346,
  4271974071841820706372000691177591122520739326163898626472206855907142347539586607637467110650418,4271974071841820711582644706856819916732084225136810623336662076415026865680679689809086034031394,6407961126414664888639678618001940884535883322010600662687802695224557378044569292754382296786240,4271974071841820713491346621925066388482371246225098773544815936636938950349247166811807400735522,4271974071841820708107014472389863301286320309938625629000237722781589667426905022883806043058738,
  6407961126354442095603833242365791980306296932591533432405718242510144963034295825424321728226624,4271974071841820713493214179272537140718740791683384038416066854763869038241966612223612431774498,4271974071841820713493214179272537140768971398026345277526478400466339231488493882363417392722722,4271974071841820713493214179272537140819174419449570930637439485535191700899604299335036983980834,4271974071841820713493214179272537140869391233332664376748168336216718149536356064716678231110434,
  4271974071841820708108882029737334054024857994227845354978373062413065627261779364765698320642610,4271974071841820713782694402365827629528752323620571038602715928652142222292637711847885607416610,4271974071841820708108882029737334053823990738695471570535649068518352860600470451455813701743154,4271974071841820713493214179272537141220908930514318499522951276268414910184121508693699678319394,4271974071841820708224674118974650249347995351470346370610291683955316087297565722575151383589426,
  6407961126416607559442415513535439884248655297523994481796710621013118254179053059548548336461120,4271974071841820591384968251539407404835547637907606393271191196829361142959340803252398674161954,4271974071841820407796610765774579560763750918371709642953442748506272952783078306722303558562322,4271974071841820591386835808886878157071917183365891658142422176536354457113966691558298996715810,4271974071841820591386835808886878157073486458799738328333381123892156373717992280419415005344034,
  4271974071841820591386835808886878157075399013234738957628612424060057346736618752733338111586594,4271974071841820591386835808886878157076625009667431668715301677059751776757789265755767583289634,4271974071841820591386835808886878157078194285101278338906260624415553693361814854616883591917858,4271974071841820407798478323122050313014243942734614939543305583643479301289807398585308239114770,4271974071841820407798478323122050313009536116433074928970430070804069336393603535809020493574674,
  4271974071841820407798478323122050313011105391866921599161389018159871252997629124670136502202898,4271974071841820591386835808886878157086040662270511689861054031966567491466069895115403354714402,4271974071841820652409151991893302550312305288798719285436061175920634375064018849848259093143842,4271974071841820468820794506128474706240508566363203286653801337881435476778650842320793812279826,4271974071841820652411019549240773302548675265271375418838533569238515279501757587109190253617442,
  4271974071841820652411019549240773302550244109690851220498251102983429605822670327015275424325922,4271974071841820652411019549240773302551813385124697890689210050339231522426695915876391432954146,4271974071841820468822662063475945458491001590726108583243664173018641825285379934183798492832274,4271974071841820652411019549240773302554951935992391231071130603506826925466492901212744010899746,4271974071841820652411019549240773302556521211426237901262089550862628842070518490073860019527970,
  4271974071841820652411019549240773302562798313161624582025924011057840723570747941711263773696290,4271974071841820468822662063475945458487863039858415242861747607535033776993201660268626755920402,4271974071841820468822662063475945458489432315292261913052706554890835693597227249129742764548626,4271974071841820711522881104890691066281761048343246943431891744450730623976601987564707132936482,4271974071841820706080652910736829881373924621002239469192934233120616413164346522952169263665682,
  6407961126350619359538773263567668347169386802836661570067952571432303309454310963199702816920896,4271974071841820711524748662238161818518130593801532208303142662577660711869321432976512163975458,4271974071841820711524748662238161818568347407684625654413828977963322043198140276532224440078626,4271974071841820711524748662238161818618956540426180768072255113265951240835435803192653689065762,4271974071841820711814228885331452307227708497972532316268419105694611233262354845489360787411234,
  4271974071841820711524748662238161818718997849333905992745930459416171154492529729025290239414562,4271974071841820706082520468084300634112462305291459195171069572752092372999220864834061541249554,4271974071841820706082520468084300633911595049759085410728345578857379606337911951524176922350098,4271974071841820706082520468084300633961811863642178856839031894243040937666730795079889198453266,4271974071841820711524748662238161819020298732632466669410027084082206583811476329446599410520354,
  6407961126412784823377355534737316251111745167769122619458944949935276600599068197323929425155392,4271974071841820713491346621925066388482380153808662004129216251146516346874455894103965251609378,4271974071841820708107014472389863301286324762257213593862887738487064054311496102716704965206578,6407961126354504701144247054634666346595025768586982893394986713541782954038676384823714908341568,4271974071841820713493214179272537140718750178171803789590735406582678623497450176556398688805666,
  4271974071841820713493214179272537140768966513150040715111153484659107766095994183071482558751522,4271974071841820713493214179272537140819183327033134161221839800044769097424813026627194834854690,4271974071841820708108882029737334054024862446546433319841023078118540014146370444598597242790450,4271974071841820713493214179272537140919616954799321053443254966111956877390383635564548358087458,4271974071841820713782694402365827629528761231204134269187116243161719618817846439140043458290466,
  4271974071841820713493214179272537141220917838097881730107351590777992306709330235985857529193250,4271974071841820708108882029737334053874212004897152981508985399609488578813880374844424899994162,4271974071841820708224674118974650249347999803788934335472941699660790474182156802408050305737266,6407961126416670164982829325804314250537384133519443942785979092044756245183433618947941516576064,4271974071841820650612621896426641363992009922585628656826122806174828388202917377763461315047714,
  4271974071841820467024264410661813519920213201599922282276118662993684843972102125734681116815890,4271974071841820650614489453774112116228379468043913921697353785881821702357543266069361637601570,4271974071841820650614489453774112116229961003442087518999179605207405330570093662775448147472674,4271974071841820650614489453774112116231518018911607262079271680593425535565594443791593654858018,4271974071841820650614489453774112116233087294345453932270233286405219022001365840266830224175394,
  4271974071841820467026131968009284272170706225962827578865981498130891192478831217597685797368338,4271974071841820650614489453774112116236225845213147272652151181116822855209417017989062241431842,4271974071841820467026131968009284272165998399661287568293105985291481227582627354821398051828242,4271974071841820650614489453774112116242502946948533953415985641312034736709646469626465995600162,4271974071841820467026131968009284272169136950528980908675023880003085060790678532543630069084690,
  4271974071841820652407399279605042393057358657677982310268360311894933761057562216496576814326050,4271974071841820468819041793840214548985561935242466311486100473855734862772194208969111533462034,4271974071841820652409266836952513145293728634150638443670832705212814665495300953757507974799650,4271974071841820652409266836952513145295297478570114245330550238957728991816213693663593145508130,4271974071841820652409266836952513145296866754003960915521509186313530908420239282524709154136354,
  4271974071841820468820909351187685301236054959605371608075963308992941211278923300832116214014482,4271974071841820652409266836952513145300005304871654255903429739481126311460036267861061732081954,4271974071841820652409266836952513145301574580305500926094388686836928228064061856722177740710178,4271974071841820652409266836952513145307851682040887606858223147032140109564291308359581494878498,4271974071841820468820909351187685301232916408737678267694046743509333162986745026916944477102610,
  4271974071841820468820909351187685301234485684171524937885005690865135079590770615778060485730834,4271974071841820713375554532687750193058800261216410865691545951971298386535577730266099184963874,4271974071841820707875430293915230910439178339921249813293697753450308539649040718150919668240914,6407961126350681965079187075836542713458020624108577345948002751931583408143293634563415985886528,4271974071841820713377422090035220945295169806674696130562796870098228474428297175677904216002850,
  4271974071841820713377422090035220945345400413017657369673208415800698667674824445817709176951074,4271974071841820713377422090035220945395603434440883022784169500869551137085934862789328768209186,4271974071841820713609006268509853336292962218341352284601438320882358713801601796186796274618658,4271974071841820707877297851262701663177716024210469539271833093081784499483915060032811945824786,4271974071841820713377422090035220945546253876090163361116270982322400248380324315282394567545122,
  4271974071841820707877297851262701662976848768678095754829109099187071732822606146722927326925330,4271974071841820713377422090035220945797337945505630591669681291602774346370452072147991462547746,4271974071841820707877297851262701663077282396444282647050481729958394395480243833834351879131666,6407961126412847428917769347006190617400378989041038395338995130434556699288050868687642594121024,4271974071841820713433450577306408290770594661304318050202581258813696065080515249562213600534818,
  4271974071841820707817534249296572812727397299735493824229712776822962644513903005979862025445906,6407961126352624635881923971370041713170887614345504850166128968252502176593175289393262037632320,4271974071841820713435318134653879043006964685667459835664100414249858341703509532014647037731106,4271974071841820713435318134653879043057181020645696761184518492326287484302053538529730907676962,4271974071841820713435318134653879043107397834528790207295204807711948815630872382085443183780130,
  4271974071841820707819401806644043565465934984024713550207848116454438604348777347861754303029778,4271974071841820713551110223891195238631402447303665007369889958444777159635900575030709836652834,4271974071841820713435318134653879043258048276178070545627306289164797926925261834578508983116066,4271974071841820713435318134653879043509132345593537776180716598445172024915389591444105878118690,4271974071841820707819401806644043565315284542375433211875810437945387169016287278107581960233490,
  4271974071841820707819401806644043565365501356258526657986496753331048500345106121663294236336658,6407961126414790099720506242539689617113245979277965899557121346755475467737932523517488645866816,15985585870770024041123091055862633611575001752196456876145966685772232701700830667280,15989380030158063180898535206328269616794673672703524825474052250941455734427020956176,15977996816248791587751735382940871263059350484460762446072915259891168421477373719061,
  15977996818001503876011892637790955164721774654084972724610273643727683962834424967700,15977996818116348935222488121478555552279076462574834429616316440799049390405702660629,15977996819869061223482645376328639453941500632199044708153674824635564931763022344724,15987483066257899695391787089646533405382304904856252352780899513496387266602694091280,15987494182298466477746547802677908122514904929461095639936378630243295581975415628304,
  15987779494006347224852071531801783412613301497389627163947503182549134635639124533776,15991277225645938835167231390762611059882315157422266459092979065122140966465981125136,16173402434292100935565930994744129840473486909269719924871667807354006798916245525008,19876615010097396977006155304843276639354021056899176272919266542237636648300950327824,15985585812875746269529771728406724404731790744077292027222560285001562303945558467088,
  15989380088052340952491854519660987261931765316351776758770568641007577871819348378128,15989380088052340952491854519660843590474809139271305339218219641094886831870623097360,16281551782974948726288603768758951810423491990349033883891469076438558916367478829584,23749028096016896498582088984635453159585123231942044479890912133798573923620587057680,15987483008363621923798467611540182549258755564678141346873499126269186201710325146128,
  16342262038586969662886872531197751266220827355801336531358064457271312198029129429520,25691756275601566469726673815464731986131560612339365471990596497871486227611010740752,15991277283540216606760550904962440565936235066756576163415030424517407199723173192208,15991277283540216606760550704095328705019406801070518392389495455188263103858308547088,16173402492186378707159250308076847485610578552917971858168184197420128936308572946960,
  19876615067991674748599474618175994284491112700547428206215782932303758785693277749776,15987482892569765839417493803639470571613148615790590454369705396843191691912292864528,15987483008358321382604132444428097423593451267558007236589628187679984227059892486672,15987483008358321382604132444427810080679538913397064722003483846281328930318462489104,16220845232766322489881497361301879496974844762373334133019923642404706066698339430928,
  21806418489340856933554683946009139129228411936719652452001458244715282734208127349264,15989380088057641493686189686772928716140113436391439774020644238110815589677059543568,16281555488378343426479766123740678952772180127825636780486519023237459348359721595408,23749146668925526904699268776838417955774849317116973444101142608788195038198282596880,15989380203846197036872828478211997217400754420217802713224561015404138791961755910672,
  15989391319886763819227589191243371934533354444822646000380040132151047107334477447696,15989676631594644566333112920367247224631751012751177524391164684456886160998186353168,15989380203846197036872828829729407056140964840882335546200294629703849298170744148496,15987483008358321382604132444427953752136495090477535817037279187767293187111167205904,15989380088052340952491854519660699919017852962190834244184424299608922575077918380560,
  15977996814441307040483448199653679015179313124138720217351907629502465527510979588629,15977996817946731617003762709450394037578712461463794521589880019795614420550292877844,15977996816308864387954200938191363304399039102252792200895308810410346496439308530197,15977996819814288964474515447988078326798438439577866505133281200703495389478890254868,15989380203846197036872828478211853545943798243137331293672212015491447752013030629904,
  15989391319886763819227589191243228263076398267742174580827691132238356067385752166928,15989676631594644566333112920367103553174794835670706104838815684544195121049461072400,15991277283540216606760550704095041362105494446909575877803351113789607807116878549520,16173402492186378707159250308076560142696666198757029343582039856021473639567142949392,19876615067991674748599474618175706941577200346386485691629638590905103488951847752208,
  15977996818001503876011892637887502383796325652161626471773529266347801773159652536853,16220845232766322489881497361306476983597442428948409174101374569955562284064890302992,4271974071841820711521128392602430909026814417222509968264190880425030009970145354213024854118690,16281551782974948726288603768754354323800894323773958842810018148887702699000927957520,4271974071841820706078900198448569724118977989881502494025233369094915799157889889600486984847890,
  15977996814386534781475318285436596792656282650148068216548763441800695735270908375573,6407961126288454014273099622804137623019378522272313372092516255560214100544949038124658520626496,15977996818001503876011892623666374778931745577837496917207513313827170560635718349331,15977996819869061223482644874257047842081590523412544598703617159067247184965488882197,4271974071841820711522995949949901661263183962680795233135441798551960097862864799624829885157666,
  15977996819869061223482644924473861725175036634098859984364948487886090740677764985365,4271974071841820711522995949949901661313400776563888679246128113937621429191683643180542161260834,15977996819869061223482645362204059068151471555951568900750914494735051529564315726355,4271974071841820711522995949949901661364009909305443792904554249240250626828979169840971410247970,16281555893650655757086449754726026788148332506020182803748066133191493790471807971856,
  4271974071841820711812476173043192149972761866851795341100718241668910619255898212137678508593442,16281555488378343426479765822444393140834101130261551859667423323908793318488130335248,4271974071841820711522995949949901661464051218213169017578229595390470540486073095673607960596770,16281851916126790955940050214382829264971651612108611285172695664142697131812284674576,4271974071841820706080767755796040476857515674170722220003368708726391758992764231482379262431762,
  16349850588947226417070151478399427617953517148174779719703619452704163439713071477264,4271974071841820706080767755796040476656648418638348435560644714831678992331455318172494643532306,16342262038586969662886872380542712130317891357146047685360060889297464400561264734736,4271974071841820706080767755796040476706865232521441881671331030217340323660274161728206919635474,20227599823038427804725796244406563826696151145936642113525017037594116526683957834256,
  4271974071841820711522995949949901661765352101511729694242326220056505969805019696094917131702562,15977996816254092128946071023974281081876008628262140200092164622708576704198968881685,6407961126350619478111681893973785526961736887204774421483508634063187391689706272248885128860992,15977996816248791587751735382844324043984799486384108698909659637271050611152146149908,21806418489340856933554683946156258701151537267122053766607887926342681689937754206736,
  4271974071841820713373801820399490035803853630095673890523845087945597772529121096914416906146082,23749028096016896498582088984488333587661997901539643165284482452171174967890960200208,4271974071841820707873677581626970753184231708800512838125996889424607925642584084799237389423122,15977996816139247069735475540286680694318706819772278495086121825637211276627942846996,6407961126288516619813513435073011989308012343544229147972566436059494199233931709488371689592128,
  15977996816248791587751735368719743658194770410136632891506899307370537208953439531539,15977996818116348935222487619213869502270064357635026825839747529990496022957714059796,4271974071841820713375669377746960788040223175553959155395096006072527860421840542326221937185058,15977996818116348935222488107257427947414496388250704875050300488278418177881768473107,4271974071841820713375669377746960788090453781896920394505507551774998053668367812466026898133282,
  15977996818116348935222487719647497268456956579007657597162410187628183134382266266132,4271974071841820713375669377746960788140656803320146047616468636843850523079478229437646489391394,23749147074197839235305952407966287876451529359138845740887668472818772218673444958736,4271974071841820713607253556221593179038015587220615309433737456856658099795145162835113995800866,23749157784966093687054029138499215063176451897298742698301173451464136506350212755984,
  4271974071841820707875545138974441505922769393089732564104132229056083885477458426681129667006994,23749146668925526904699268525901468112230744094066530182468356992354915302402043425296,4271974071841820713375669377746960788291307244969426385948570118296699634373867681930712288727330,25699344825961823223909952762523886252563722740885482386811172739227794730931876803088,4271974071841820707875545138974441505721902137557358779661408235161371118816149513371245048107538,
  25873881484247728570125373218431875662425822591017888432584971589234117968518058357264,4271974071841820713375669377746960788542391314384893616501980427577073732363995438796309183729954,25691756275601566469726673714883984648021543060543065738128945504639939247492346163728,4271974071841820707875545138974441505822335765323545671882780865932693781473787200482669600313874,15977996818006804417206228278824364983538432797886350478629523006545092245556003353108,
  6407961126350682083652095706242659893250370708476690197363558814562467490378688943612598297826624,15987483066257899695391786938996091756101966572797306195796905527039856599465597346320,15991277225645938835167231089461727761321638493304374145124991092209079632191787635216,15977996818116348935222487619310416721344615355711680573003003152610613833283210064405,15977996819869061223482644874160500623007039525335890851540361536447129374639992877588,
  15977996819983906282693257531998449028522911188864629171710098599059904550293355115029,15977996821736618570953414786848532930185335358488839450247456982896420091654432895508,15989380261745775349660487642943682677599758019603447257924031744413375540261641527824,15989393230459769929074376689832047909635713127803822150829806685865778209324996502032,15989735975043912385012832066885717884833234348920524788061966002517435414981566013968,
  15993174421133814489435936614223451459790256565996792230739924876191579921370632688144,16236008032662030623300870959514435582110832962840402012059003949611936739814119051792,21821181097811001702194325548570096697698028167077395476820567149814280342571928785424,15977996819869061223482645376425186673016051630275698455316930447255682742087981478421,16281555488378343426479766123745276439394777794400711821567969950788315565726540902928,
  4271974071841820774515645207338172128940757165996540141704001566659681902739435179139100158529826,16342262038586969662886872531193153779598229689226261490276613529720455980662310122000,4271974071841820774631437296575488324364323421585929646755428244239233314893592890689025961169426,15977996816254092128946071023974281081876008628262140200092164622708576704199237317141,6407961126350619478111681893973785526961736887204774421483508634063187391689706272248885397296448,
  15977996818116348935222487669527230604438061466397995958664334481429457388995486167573,6407961128403957834278825186623469876635122022486110836488940998912080757512165409236602910221632,15977996819869061223482645362204059068151471555951568900750914494735051529564047290899,15977996821736618570953397612794732131301316501845631301235398149472041848381233181205,4271974071841820774517512764685642881177126711454825406575571499505600370441651538245380525330722,
  15977996821736618570953399219732776390291592043807723642398000671675035631174068482581,4271974071841820774517512764685642882784064755713815682117533591846762972963854532028173360632098,15977996821736618570953415274892091375329767389104517499458009941184342246578487308819,4271974071841820774517512764685642884391444158688575333650702971209762251688410008567593044087074,16342266207158721312342820899114009875980110092253823369527136923402403452044602126864,
  4271974071841820774575408809304300983709726336736140187128773333595750336954916060812579132477730,16342265743990364363078040811768114100218754221135977048127483287775061203184918868496,4271974071841820774517512764685642887604878888490786508744100433604092657457390262591415402959138,16342621457288501398430383628772105048461955008490962237102815023676127295112008053264,4271974071841820774633304853922959094277011453893107942588921475204861348803505556013459284496914,
  16412457982149311542214249368183991671814097077029520674167444276395117427290757214736,4271974071841820774633304853922959086242321232598156564879451295865969274655953961706926876201490,16402972294198990599485152040030124217393032741847803740323934433316182966503488958992,4271974071841820774633304853922959087849259276857146840421413388207131877178156955489719711502866,22230978970876177812243539367438725196310528800966314645241974184735889604911949754896,
  4271974071841820774517512764685642898853445198303718437537494797625309936649347844463533481857314,15977996818121649476416840936662313389054304461415088798799260069157867421205087400469,6407961126412784941950264165143433448078245600155194040729539889181324377100004916121362935977280,15977996819983906282693257582215262911616357299550944557371429927878748106005631218197,6407961128466123298117407457793117797751630735436530455734972254030217742922464053109080448902464,
  15977996818116348935222488121382008333204525464498180682453060818178931580080743526932,23749146668925526904699268776985537527697974647519374758707572290415593993928177889808,4271974071841820774515645207338172128941042210120373144637067325824213945600667207986836466176290,25691756275601566469726673815317612414208435281936964157384166816244087271881115447824,4271974071841820774573541251956830226652680449670308543865775989939364742926466829295757546361362,
  15977996818006804417206228278824364983538432797886350478629523006545092245556540224020,6407961126350682083652095706242659893250370708476690197363558814562467490378688943612598566262080,15977996818116348935222488107257427947414496388250704875050300488278418177882036908563,15977996819869061223482644974594128389193931746708521622863024194084816486064545083924,6407961128405900505081562082156968876347893997999504655597848924700641633646649176030768949896512,
  15977996819983906282693240357751553791489790336068113528371528520395290686369700262420,4271974071841820774517512764685642881177411755578658409508637258670132413302883567093116832977186,15977996819983906282693258019945460254592792221403653473757395934727708894892181959187,4271974071841820774517512764685642882784365124793057343939182939675131028051978606199124536725794,15977996819983906282693243571627642309470341419992298210696733564801278251955370865172,
  4271974071841820774517512764685642884391287844096638960592561443352457618347289554658702503579938,25691875311678553825108639620744750335032408960317504651299828246269840902635410174480,4271974071841820774633304853922959081421796873364317143988474085093102661835876881664272004944162,25691887817224191455257746973349175532316732655437940881643347029891907540046246588944,4271974071841820774575408809304300996565368481977486839699269220904992776836379494620190869688850,
  25691874848510196875843861140336898818261328631161750671062777132845492436568562217488,4271974071841820774517512764685642889212101976873609787219128285109787302840825285221944545906978,27643970143136557383600366720698929677173404684685241685908086546158907740898733601296,4271974071841820774575408809304300988530678260682535461989799041566100702688827900313658461393426,27877318066714452574736202130898002086082641204385042192221053254297336315762116407824,
  4271974071841820774517512764685642898853730242427551440470560556789841979510579873311269789503778,27634484455186236440871270999483106481742615891465617093227179225282967062904300646928,4271974071841820774575408809304300991744554349200516013073723226248425907733233887879244131996178,15977996819874361764676998191512397290716728631039299077336618452994382962562390307348,6407961126412847547490677977412307814366879421427109816609590069680604475788987587485076104942912,
  15977996821736618570953414887282160696372227579861470221570119640534107203078985101844,6407961128468065968920144353326616797464402710949924274843880179818778619056947819903246488577344,15987483008363621923798467762190624198539093896737087503857493112725716868847421891088,15989380203846197036872828829729550727597921017962806641234089971189813554963717300752,15991277283540216606760550553444887055739068469011572235405501468731732436721211802128,
  15991277283540216606760550553444743384282112291931100815853152468819041396772486521360,16342262443859281993493556162178501614974382067420807513538160639674490422774396498448,25691756680873878800333357446445482334885115323958836454170692680274664452356277809680,15989380203851497578067163645324082343066058717656951542496811763490254461260665201168,16402972699471302930091842098767649088730287288231001495156830095545567147218684752400,
  27634484860458548771477959451425109179390122559714048780422451119385900199189737124368,15991277399334072691141529533677141649095712464768947703361216188563332495759761482256,15993174479028092261029256078206610754207686541703990321020435252714232725900056855056,16236008090556308394894190423497594876528262938547600102339514326134589544343543218704,21821181155705279473787645012553255992115458142784593567101077526336933147101352952336,
  15993174479028092261029264112896688377702108074774262974202037327279885207347276292624,15987494124404188706153228475221998915671693921341930791012972229472625184220143428112,15991288399580783389115311266476261772871668493616415522560980585478640752093933339152,15991288399580783389115311266476118101414712316535944103008631585565949712145208058384,16342262038586969662886872229896867967660150691662176569457517830391789950790718861840,
  25691767391642133252081434176978409521610037862118733411584197658920028740033045606928,15989391319892064360421924358355457060198658742261794829652290880237162776633386738192,16402972294198990599485158166486015441416055912472370551076187286262866675235007115792,27634495571226803223226036181958036366115045097873945737835956098031264486866504921616,15993185595068659043384024825928063094834708099379106261357516444026793522719997829648,
  15993185595068659043384016791237985471340286566308833608175914369461141041272778392080,16236019206596875177248951136528969593660862963152443389494993442881497859716264755728,21821192271745846256142405725584630709248058167389436854256556643083841462474074489360,15987779436112069453258752204345874205770090489270462315024096781778464237883852333584,15991573711288664136220834995600137062970065061544947046572105137784479805757642244624,
  15991573711288664136220834995599993391513108884464475627019756137871788765808916963856,16342558466335417192347156621835304091797701173509235994962790170625693764114873201168,25691756275601566469726673564380662570664330058886520895751381199810807536084876276240,15989676631599945107527448087479332350297055310190326353663415432543001830297095643664,16403268721947438128945442558424451565553606394319429976581459626496770488559161455120,
  27634484455186236440871275569360289415169337294641733222003139638922043282918335590928,15993470906776539790489548555051938384933104667307637785368640996332632576383706735120,15993470906776539790489540520361860761438683134237365132187038921766980094936487297552,16236304518304755924354474865652844883759259531080974913506117995187336913379973661200,21821477583453727003247929454708505999346454735317968378267681195389680516137783394832,
  15989380088057641493686189988073812014700790100509332087988632211023876923951253033488,15989380203846197036872828628862438866681092752276748870208555001860669459098852655632,15991277283540216606760550904962296894479278889676105068381235083031442942930200039952,15989380203846197036872828628862151523767180398115806355622410660462014162357422658064,16289144038738600180663045070946952791127467586774155009913524946221166807410482950672,
  23756735219285783658882547724044691794130136776065491673528148531771902497249043952144,15991277283545517147954885871207270159227754921429196126627950861788414516364496343568,16349854294350621117261331007536100264883372807584348991532194402092243531850476237328,25699463398870453630027149729024318638635144011820703999779906970883138244078208299536,15991277399334072691141529332810029788178884199082889932335681219234188399894896837136,
  15991290368048067270555418379698395020214839307283264825241456160686591068958251811344,15991633112632209726493873756752064995412360528399967462473615477338248274614821323280,15993174479028092261029256429724020592947896962368523153996168867013943232109045092880,15991277399334072691141542188314096517187176180958968513971295518922857972927917462032,16171505296703803594084889592055330795291961852356785553767320953255742756401517433360,
  16171505412492359137271528232843957647272264504124202335987243744092535291549117055504,16171505412492359137271528232843670304358352149963259821401099402693879994807687057936,16281555488378343426479765973090237303491841795745422975569966382814467768258676208144,23931271877571689005097968179952681203992236626197897719301947381778225734835225506320,16173402492191679248353585475188788939818926673276649592406639604020280348814760743440,
  16342265743990364363078051909679384777247747016555616957188635838685544492698669494800,25874000057156358976242570184932308048497243861953110045553705820889461481664389853712,16173402607980234791540228936791548568770055950930343398114369961466054232345161237008,16173415576694229370954117983679913800806011059130718291020144902918456901408516211216,16173758321278371826892573360733583776003532280247420928252304219570114107065085723152,
  16173402607980234791540241792295615297778347932806421979749984261154723805378181861904,19874717872509099635525113902154477594172495999986241901814919688139372605786222236176,19874717988297655178711752542943104446152798651753658684034842478976165140933821858320,19874717988297655178711752542942817103238886297592716169448698137577509844192391860752,20166893272829801568318689836954088999870101584536017403734922531111119894381369307664,
  23749146668925526904699268676404790189587957095723075024845921297184047013809513312784,19876615067996975289793809785287935738699460820906105940454238338903910198199465546256,20227603528441822504916975773543236473626006805346211385353591986982196618821362594320,25691874848510196875843870681384417034092964331478287351097679736295282760638677660176,19876615183785530832980453246890695367650590098559799746161968696349684081729866039824,
  19876628152499525412394342293779060599686545206760174639067743637802086750793221014032,19876970897083667868332797670832730574884066427876877276299902954453743956449790525968,19876615183785530832980466102394762096658882080435878327797582996038353654762886664720,15977996816308864387954200938191363304399039102252792200895308810410346496439040094741,15977996819814288964474515447988078326798438439577866505133281200703495389478353383956,
  15977996818176421735424970850879395611577334935405740799602404256859637213449185145365,15977996821681846311945285360676110633976734272730815103840376647152786106492793401876,15991290368048067270555418580565506881131667572969322596266991130015735164823116456464,15991633112632209726493873957619176856329188794086025233499150446667392370479685968400,16236008090556308394894190775015004715268473359212132935315247940434300050552531456528,
  21821181155705279473787645364070665830855668563449126400076811140636643653310341190160,4271974071841820711579024437221089006738599909726853922190825872757850291839348714575511477629730,4271974071841820706194692287685885919542548974890190401878503353760556362971559326146195202585138,6407961126290334079535422706068762256443516676513791415321374000849494877990450133555111392257344,4271974071841820711580891994568559758974969455185139187062076790884780379732068159987316508668706,
  4271974071841820711580891994568559759025186269068232633172763106270441711060887003543028784771874,4271974071841820711580891994568559759075795401809787746831189241573070908698182530203458033759010,4271974071841820711580891994568559759125619896834419525394178272337629491026457612480382308004642,4271974071841820711928268262280508345446549665743576695064674541720212514473649208059833973027618,4271974071841820706196559845033356672281086659179410127856638693392032322806433668028087480169010,
  4271974071841820706196559845033356672080219403647036343413914699497319556145124754718202861269554,4271974071841820706370247978889330965265792695043161651304505991881441733533129974285784831832626,4271974071841820711580891994568559759477137594016073648168961212389326251674223056457403755213602,6407961126352499543374004977238410160385875041446252464712366379352468169135207367679338000491840,4271974071841820713431697865018148133515648030183581075034880394787995451074058616210531321717026,
  4271974071841820707815781537008312655472450668614756849062011912797262030507446372628179746628114,6407961126290459290616250330606510989020879333781156652190692652380412967683813364318217741337920,4271974071841820713433565422365618885752018054546722860496399550224157727697052898662964758913314,4271974071841820713433565422365618885802234389524959786016817628300586870295596905178048628859170,4271974071841820713433565422365618885852451203408053232127503943686248201624415748733760904962338,
  4271974071841820707817649094355783408210988352903976575040147252428737990342320714510072024211986,4271974071841820713549357511602935081376455816182928032202189094419076545629443941679027557835042,4271974071841820713433565422365618886003101645057333570459605425139097312918805201226826704298274,4271974071841820713433565422365618886254185714472800801013015734419471410908932958092423599300898,4271974071841820707817649094355783408060337911254696236708109573919686555009830644755899681415698,
  4271974071841820707817649094355783408110554725137789682818795889305347886338649488311611957518866,6407961126352624754454832601776158892963237698713617701581685030883386258828570598442444349572416,6407961128402077769016502103358845243210983868244632793260083253622799980066664313806150038590784,6407961126352499543374004977238410160385875041446252464712366379352468169135207367679338268927296,6407961126414665007212587248408058081502383754396672083958397634470605154545506011551815807608128,
  6407961128464243232855084374528493164327492581195052412506114508740936965476962957678627577271616,4271974071841820774573541251956830226652836610208280329148102632666611624145604727282950881747234,4271974071841820774515645207338172128940899409484552554801791013312018847791329117124699903566354,6407961126352624754454832601776158892963237698713617701581685030883386258828570598442444618007872,6407961128405963110621975894425843242636622833994954116587117395732279624651029735430162130011456,
  4271974071841820774575408809304300978889206682461907766668967626520106879025257911515457222943010,4271974071841820774575408809304300980496144199925555869561634657853692694370024080172024083849506,4271974071841820774575408809304300982103082244184546145103596750194855296892227073954816919150882,4271974071841820774517512764685642898853587441791730850635284244277646881701241782449133226893842,4271974071841820774633304853922959083028743825206870650114836491943842660883288602739222690996514,
  4271974071841820774575408809304300986923896376961516971730163591952184981385762804518058961477922,4271974071841820774575408809304300996565524642515458624981595863632239658055517392607384205074722,4271974071841820774517512764685642892425835264755769748467776157279917410075893181925393653899794,4271974071841820774517512764685642894032773309014760024009738249621080012598096175708186489201170,6407961126414790218293414872945806814079746411664037320827716286001523244238869242314922156688704,
  6407961128468128574460558165595491163753131546945373735833148650850416610061328379302639668692288,4271974071841820713489593909636806231227424615104361798377115072611238336342790533460125121917730,4271974071841820708105261760101603144031373678817888653832536858755889053420448389532123764240946,6407961126292276750338159601602261256156288652027185234430281926638055754124933900349277431932224,4271974071841820713491461466984276983463794160562647063248365990738168424235509978871930152956706,
  4271974071841820713491461466984276983514024766905608302358777536440638617482037249011735113904930,4271974071841820713491461466984276983564227788328833955469738621509491086893147665983354705163042,4271974071841820713491461466984276983614444602211927401580467472191017535529899431364995952292642,4271974071841820708107129317449073896769911363107108379810672198387365013255322731414016041824818,4271974071841820713780941690077567472273805692499834063435015064626441608286181078496203328598818,
  4271974071841820708107129317449073896569044107574734595367948204492652246594013818104131422925362,4271974071841820713491461466984276983965962299393581524355250412242714296177664875342017399501602,4271974071841820708222921406686390092093048720349609395442590819929615473291109089223469104771634,6407961126354442214176741872771909160098647016959646283821274305141029045269691134473504040166720,4271974071841820713489593909636806231227433522687925028961515387120815732867999260752282972791586,
  4271974071841820708105261760101603144031378131136476618695186874461363440305039469365022686388786,6407961126292339355878573413871135622445017488022634695419550397669693745129314459748670612047168,4271974071841820713491461466984276983463803547051066814423034542556978009490993543204716409987874,4271974071841820713491461466984276983514019882029303739943452620633407152089537549719800279933730,4271974071841820713491461466984276983564236695912397186054138936019068483418356393275512556036898,
  4271974071841820708107129317449073896769915815425696344673322214092839400139913811246914963972658,4271974071841820713491461466984276983664670323678584078275554102086256263383927002212866079269666,4271974071841820713780941690077567472273814600083397294019415379136019004811389805788361179472674,4271974071841820713491461466984276983965971206977144754939650726752291692702873602634175250375458,4271974071841820708107129317449073896619265373776416006341284535583787964807423741492742621176370,
  4271974071841820708222921406686390092093053172668197360305240835635089860175700169056368026919474,6407961126354504819717155685040783526387375852955095744810542776172667036274071693872897220281664,6407961128402140374556915915627719609499617689516548569140133434122080078755646985169863207556416,6407961126354442214176741872771909160098647016959646283821274305141029045269691134473504308602176,6407961126416607678015324143941557081215155729910065903067305560259166030679989778345981847283008,
  6407961128464305838395498186797367530616126402466968188386164689240217064165945629042340746237248,6407961128404083045359652811161218609212484679753476073358259650442998847205528639999709259302208,6407961126354504819717155685040783526387375852955095744810542776172667036274071693872897488717120,6407961126416670283555737956210431447503884565905515364056574031290804021684370337745375027397952,6407961128466248509198235082330866530328993392703895692604290905561135832615827283872186797983040]

private def rootRows : Array ℕ := #[
  0,526741473074019572691329547670516470362883677467887399084497043456,1896058437638689367134314387757190043986490781720321105570056679424,2844100518205011140919172916953782823003301526240743390492963721216,4108156393461358548601535880568574131655398559983273047454623338496,
  5370927189026616529542875340734740571161743776572804681409029656576,6424049791886223159058107781679901242754153372633227686063819165696,1876903758323708446755553824652865558112342642310958229401915392,9059042519377133927920424440466805167589334019611786816210367483904,10323099160398514924702890962356316975331893433948200615236381937664,
  11376479256234616017146158222079429363257180537562215218363404406784,12429859352070717109588756807850535807672521016444918940726364278784,13483239429070914380970856205142622950068544913363279357564923916288,14536619524906993404465368385411504276853473248538463654940886192128,15589999620655764325600010400345245544350712228994008576324398542848,
  6424049791886223159058107781679901242754153372633227686063819165696,1876903758323708446755553824652865558112342642310958229401915392,31698999792707836712954723408256675441670130159361964265975164604416,33181447122661639048767492892262966877834094807601360573457804296501,34445503248957612004837053628807866879282867784483348770361768681793,
  35490242292831078746039215752243191571507526677371274752961866420224,37394941857782148082225670952470173000052681331892957308957930922329,40344406108547346281984113628656936013920676486480986642699716616565,0,2586795924083188945797471595374755004100253343369148879147008,
  46664686520328650321056994290466698137848949539892386128847349342621,50035502806917448263638071634680141582268896461329922432977390526909,51615624382110800646414223733660587528726112620231571536229915550173,52353041904491324115021171703888263478574442706265147476017271136747,53722410303630680526077992229841913766230295662596653845961659638263,
  55618468697320462028082003241794894547354782552322145332433654923779,56355963352576925365218791967266987885474644761510781204160594387473,57725331268529632718615052291794032031121436212564105985271569441309,3516033834048976448970404630560112896750202610273950571028480]

private def twinRows : Array ℕ := #[
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  16643379691464682611341239627428167252251601296769595055254541012992,17802097789979581904103484964501538436271170873715391901027296493568,0,18855477942324923944671323476745091661483554692105755045998698885120,20224872058751623108844886147831803060779409585513007665947020607488,
  0,0,0,0,0,
  0,0,18855477942324923944671323476745091661483554692105755045998698885120,0,0,
  0,21699604121347879525212855643748332418882450360630670592558240665600,0,22858322219862778817975100980821703602902019937521081058782216011776,23911702372208120858542939493065256828114403529293189599950432759808,
  0,25281096488634820022716502164151968227410258422700439124429924909056,0,0,0,
  0,0,0,23911702372208120858542939493065256828114403529293189599950432759808,0,
  0,0,0,26755828551231076439084471660068497585513299424204738762484036374528,27914546649745975731846716997141868769532869001326816367163321892864,
  0,28967926802091317772414555509385421994745252366168308514779930095616,30337320918518016936588118180472133394041107259558268438814970200064,0,0,
  0,0,0,0,0,
  28967926802091317772414555509385421994745252366168308514779930095616,30337320918518016936588118180472133394041107259558268438814970200064,0,0,0,
  0,37500279866738048017931329619476843107690824015994112370823191179264,40449744117503246217689772295663606121558819170587904904713127555072,0,0,
  46770024529284550256762652957473368245487072881178121795111577317376,50140840815873348199343730301686811689907019802624879782428613013504,0,0,0,
  0,0,0,0,0,
  0,0,59515949399302299127055568941319753209806630757821883753473908084736,0,60885343515728998291229131612406464609102485650565054189163619016704,
  0,62149398631173996659786759694130437778486889031099716184855591645184,0,63729469694751950503648595942291335348144776156562407651296047067136,0,
  0,0,0,0,0,
  0,0,0,0,64256159802317796233810208956619908053523051542687468286995304144896,
  65625553918744495397983771627706619452818906436092241436411137798144,0,0,66889608952567243899418084126346803804873796811182645383285280862208,67310961785778971742087703710914363639442981478659283001367117230080,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0,
  0,0,0,0,0]

end SpatialData

section SpatialCoverage

set_option Elab.async false

private def rootWord (a : Bool) (b : Fin 17) (c : Fin 19) : ℕ :=
  branchWords[digit rootRows[(if a then 17 else 0) + b.val]! 0 12 c]!

private def twinWord (a : Fin 15) (b : Fin 17) (c : Fin 19) : ℕ :=
  branchWords[digit twinRows[17*a.val+b.val]! 0 12 c]!

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 32000 in
private theorem root_table (a : Bool) (b : Fin 17) :
    ∀ c : Fin 19, let P := pins3 (if a then 6 else 0) b c
      needRoot P → rootCode P (rootWord a b c) := by
  cases a <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 256000000 in
set_option maxRecDepth 32000 in
private theorem twin_table (a : Fin 15) :
    ∀ (b : Fin 17) (c : Fin 19), let P := pins3 a b c
      needTwin P → shapeCode (twinGraph P 0) (twinMarks P 0) (twinWord a b c) := by
  fin_cases a <;> decide +kernel

end SpatialCoverage

section CornerNeighbours

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The vertex data furnished by the regular-graft reductions. -/
private structure ExteriorConditions (G : SimpleGraph V) where
  active : Set V
  color : Set V
  four : color.ncard = 4
  marked_active : color ⊆ active
  endpoint : ∀ {a b}, G.Adj a b → a ∈ active
  degree : ∀ u ∈ active, 3 ≤ (G.neighborSet u).ncard
  separated : ∀ {a b i k}, a ∈ active → b ∈ active → a ≠ i → a ≠ k → b ≠ i → b ≠ k →
    ∀ U : Set V, a ∈ U → b ∉ U → ∃ u ∈ U, ∃ v ∉ U, u ≠ i ∧ u ≠ k ∧ v ≠ i ∧ v ≠ k ∧ G.Adj u v
  exterior : ∀ (T : Grid G) (v), v ∈ active → v ∉ T.vertices →
    v ∈ color ∧ ∃ u a b, u ∉ color ∧ a ≠ b ∧ a ∈ color ∧ b ∈ color ∧ G.neighborSet v = {u,a,b}

private def Grid.first (T : Grid G) (i j : Fin 3) : V :=
  (T.inside i j ++ [T.corner (rightCorner j)]).head (by simp)

private theorem Grid.first_options (T : Grid G) (i j) :
    T.first i j ∈ T.inside i j ∨ T.first i j = T.corner (rightCorner j) := by
  have hh := List.head_mem (l := T.inside i j ++ [T.corner (rightCorner j)]) (by simp)
  exact (List.mem_append.mp hh).imp_right List.mem_singleton.mp

private theorem Grid.first_adj (T : Grid G) (i j) : G.Adj (T.corner (leftCorner i)) (T.first i j) := by
  have hs := T.chain i j
  cases eq : T.inside i j with
  | nil => simpa [Grid.first,eq] using hs
  | cons a l => rw [eq] at hs; simpa only [Grid.first,eq,List.cons_append,List.head_cons] using (List.rel_of_isChain_cons_cons hs)

private theorem Grid.first_inj (T : Grid G) (i) : Function.Injective (T.first i) := by
  intro j k eq
  rcases T.first_options i j with hj|hj <;> rcases T.first_options i k with hk|hk
  · exact (T.unique i j i k _ hj (eq ▸ hk)).2
  · exact (T.off _ _ _ hj ⟨_,(eq.trans hk).symm⟩).elim
  · exact (T.off _ _ _ hk ⟨_,hj.symm.trans eq⟩).elim
  exact Fin.natAdd_injective 3 3 (T.corner.injective (hj.symm.trans (eq.trans hk)))

private theorem Grid.first_line (T : Grid G) (i j) : T.first i j ∈ T.line i j := by
  rcases T.first_options i j with h|h <;> simp [Grid.line,h]

private theorem Grid.cubic_neighbours [Fintype V] (T : Grid G) (i : Fin 3)
    (h : (G.neighborSet (T.corner (leftCorner i))).ncard ≤ 3) :
    G.neighborSet (T.corner (leftCorner i)) = range (T.first i) := by
  apply Eq.symm; apply eq_of_subset_of_ncard_le
  · rintro _ ⟨j,rfl⟩; exact T.first_adj i j
  rwa [ncard_range_of_injective (T.first_inj i),Nat.card_eq_fintype_card,Fintype.card_fin]
  exact toFinite _

private theorem Pinned.line_iff {k : ℕ} {P : Subgrid k} {T : Grid G} (U : Pinned T P) (u : Fin P.n) (e : Fin 9) :
    OnOldLine (P.tag u) e ↔ U.drawing.point u ∈ T.line (edgeIJ e).1 (edgeIJ e).2 := by
  refine ⟨fun h ↦ U.on_line u e h,?_⟩
  intro h
  have hz := U.correct u
  change U.drawing.point u ∈ T.corner _ :: (T.inside _ _ ++ [T.corner _]) at h
  rw [List.mem_cons,List.mem_append,List.mem_singleton] at h
  have ht := (by decide : ∀ e, k33.tail e = leftCorner (edgeIJ e).1) e
  have hh := (by decide : ∀ e, k33.head e = rightCorner (edgeIJ e).2) e
  cases eq : P.tag u with
  | inl c =>
    rw [eq] at hz; change U.drawing.point u = T.corner c at hz; rw [hz] at h
    rcases h with h|h|h
    · exact Or.inl (ht.trans (T.corner.injective h).symm)
    · exact (T.off _ _ _ h (mem_range_self _)).elim
    exact Or.inr (hh.trans (T.corner.injective h).symm)
  | inr f =>
    rw [eq] at hz; change U.drawing.point u ∈ T.drawing.inside f at hz
    rcases h with h|h|h
    · exact (T.drawing.off _ _ hz ⟨_,h.symm⟩).elim
    · exact (by decide : Function.Injective edgeIJ) (Prod.ext (T.unique _ _ _ _ _ hz h).1 (T.unique _ _ _ _ _ hz h).2)
    exact (T.drawing.off _ _ hz ⟨_,h.symm⟩).elim

private theorem four_named [Fintype V] {C : Set V} (hC : C.ncard = 4) (f : Fin 4 ↪ V) (hf : ∀ i, f i ∈ C) :
    C = range f := (eq_of_subset_of_ncard_le (by rintro _ ⟨i,rfl⟩; exact hf i)
      (by rw [hC,ncard_range_of_injective f.injective,Nat.card_eq_fintype_card,Fintype.card_fin])).symm

private theorem distinct_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective (![a,b,c,d] : Fin 4 → V) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [*,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]

/-- Two nonadjacent exterior cubics have the same two colored neighbors. -/
private theorem common_colored [Fintype V] {C : Set V} (hC : C.ncard = 4) {v w u a b u' a' b' : V}
    (hv : v ∈ C) (hw : w ∈ C) (hvw : v ≠ w) (hn : ¬ G.Adj v w)
    (hab : a ≠ b) (ha : a ∈ C) (hb : b ∈ C) (nv : G.neighborSet v = {u,a,b})
    (hu' : u' ∉ C) (hab' : a' ≠ b') (ha' : a' ∈ C) (hb' : b' ∈ C) (nw : G.neighborSet w = {u',a',b'}) :
    G.neighborSet w = {u',a,b} ∧ Function.Injective (![v,a,b,w] : Fin 4 → V) := by
  have va : G.Adj v a := by change a ∈ G.neighborSet v; rw [nv]; simp
  have vb : G.Adj v b := by change b ∈ G.neighborSet v; rw [nv]; simp
  have aw : a ≠ w := fun e ↦ hn (e ▸ va)
  have bw : b ≠ w := fun e ↦ hn (e ▸ vb)
  have inj := distinct_four va.ne vb.ne hvw hab aw bw
  let p : Fin 4 ↪ V := ⟨![v,a,b,w],inj⟩
  have all := four_named hC p (by intro i; fin_cases i <;> first | exact hv | exact ha | exact hb | exact hw)
  have classify (z) (hz : z ∈ C) (hz' : G.Adj w z) : z = a ∨ z = b := by
    obtain ⟨i,hi⟩ := all ▸ hz
    fin_cases i
    · exact (hn ((show v = z from hi) ▸ hz'.symm)).elim
    · exact Or.inl (show a = z from hi).symm
    · exact Or.inr (show b = z from hi).symm
    · exact (hz'.ne (show w = z from hi)).elim
  have ca := classify a' ha' (by change a' ∈ G.neighborSet w; rw [nw]; simp)
  have cb := classify b' hb' (by change b' ∈ G.neighborSet w; rw [nw]; simp)
  refine ⟨nw.trans ?_,inj⟩
  ext z; simp only [mem_insert_iff,mem_singleton_iff]; grind

end CornerNeighbours

section Intervals

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem Grid.detour (T : Grid G) {i j : Fin 3} {a b : V} {pre mid post fresh : List V}
    (eq : T.line i j = pre ++ a :: (mid ++ b :: post)) (hc : List.IsChain G.Adj (a :: fresh ++ [b]))
    (hn : fresh.Nodup) (hf : ∀ z ∈ fresh, z ∉ T.vertices) :
    ∃ U : Grid G, U.corner = T.corner ∧ U.weight + mid.length = T.weight + fresh.length ∧
      (∀ z ∈ mid, z ∉ U.vertices) := by
  let l := pre ++ [a]; let r := b :: post
  have all : (T.corner (leftCorner i) :: T.inside i j) ++ [T.corner (rightCorner j)] = l ++ mid ++ r := by
    simpa only [Grid.line,l,r,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using eq
  have lne : l ≠ [] := by simp [l]
  have rne : r ≠ [] := List.cons_ne_nil _ _
  obtain ⟨left,hl⟩ : ∃ left, l = T.corner (leftCorner i) :: left := by
    cases e : l with
    | nil => exact (lne e).elim
    | cons u left =>
      have h := congrArg List.head? all; rw [e] at h
      simp only [List.cons_append,List.head?_cons,Option.some.injEq] at h
      exact ⟨left,congrArg (fun t ↦ t :: left) h.symm⟩
  have last : r.getLast rne = T.corner (rightCorner j) := by
    have h := congrArg List.getLast? all
    simpa only [List.getLast?_append_of_ne_nil _ rne,List.getLast?_concat,List.getLast?_eq_some_getLast rne,Option.some.injEq] using h.symm
  have hr : r = r.dropLast ++ [T.corner (rightCorner j)] := by rw [← last]; exact (List.dropLast_concat_getLast rne).symm
  have inner : T.inside i j = (left ++ mid) ++ r.dropLast := by
    rw [hl,hr] at all
    simpa only [List.cons_append,List.cons.injEq,true_and,← List.append_assoc,List.append_cancel_right_eq] using all
  apply T.replaceInterval inner _ hn hf
  have h₀ : List.IsChain G.Adj (pre ++ a :: (mid ++ b :: post)) := eq ▸ T.chain i j
  have h₁ := (List.isChain_split.mp h₀).1
  have h₂ := (List.isChain_cons_split.mp (List.isChain_split.mp h₀).2).2
  have together : List.IsChain G.Adj (l ++ fresh ++ r) := by
    change List.IsChain _ ((pre ++ [a]) ++ fresh ++ b :: post)
    rw [List.isChain_split]
    refine ⟨?_,h₂⟩
    simp only [List.append_assoc,List.singleton_append]
    exact List.isChain_split.mpr ⟨h₁,hc⟩
  rw [hl,hr] at together
  simpa only [List.cons_append,List.append_assoc] using together

private theorem list_first_hit (l : List V) (B : Set V) (hh : ∃ z ∈ l, z ∈ B) :
    ∃ pre a rest, l = pre ++ a :: rest ∧ a ∈ B ∧ ∀ z ∈ pre, z ∉ B := by
  induction l with
  | nil => simpa using hh
  | cons x l ih =>
    by_cases hx : x ∈ B
    · exact ⟨[],x,l,rfl,hx,by simp⟩
    obtain ⟨z,hz,hb⟩ := hh
    have hl := (List.mem_cons.mp hz).resolve_left (fun eq ↦ hx (eq ▸ hb))
    obtain ⟨pre,a,rest,eq,ha,hp⟩ := ih ⟨z,hl,hb⟩
    exact ⟨x::pre,a,rest,congrArg (List.cons x) eq,ha,by simpa using And.intro hx hp⟩

/-- First and last attachment on a line, with all other attachments
strictly between them. -/
private theorem interval_of_attachments (l : List V) (hn : l.Nodup) (B : Set V) (hB : ∀ z ∈ B, z ∈ l)
    (ex : B.Nonempty) (third : ∀ a b, ∃ c ∈ B, c ≠ a ∧ c ≠ b) :
    ∃ (pre mid post : List V) (a b : V), l = pre ++ a :: (mid ++ b :: post) ∧ a ∈ B ∧ b ∈ B ∧ a ≠ b ∧
      (∀ z ∈ B, z ≠ a → z ≠ b → z ∈ mid) := by
  obtain ⟨u,hu⟩ := ex
  obtain ⟨pre,a,rest,h,ha,hpre⟩ := list_first_hit l B ⟨u,hB u hu,hu⟩
  have rem (z) (hz : z ∈ B) (hne : z ≠ a) : z ∈ rest := by
    have h' := hB z hz; rw [h,List.mem_append,List.mem_cons] at h'
    exact (h'.resolve_left (fun he ↦ hpre z he hz)).resolve_left hne
  obtain ⟨w,hw,hwa,_⟩ := third a a
  obtain ⟨s,b,t,h',hb,hs⟩ := list_first_hit rest.reverse B ⟨w,List.mem_reverse.mpr (rem w hw hwa),hw⟩
  have eq : rest = t.reverse ++ b :: s.reverse := by
    simpa [List.append_assoc] using congrArg List.reverse h'
  refine ⟨pre,t.reverse,s.reverse,a,b,h.trans (by rw [eq]),ha,hb,?_,?_⟩
  · have nd := hn; rw [h,List.nodup_append,List.nodup_cons] at nd
    intro hh; exact nd.2.1.1 (hh ▸ (show b ∈ rest by rw [eq]; simp))
  intro z hz za zb
  have hz' := rem z hz za; rw [eq,List.mem_append,List.mem_cons] at hz'
  exact hz'.resolve_right (fun hh ↦ hs z (List.mem_reverse.mp (hh.resolve_left zb)) hz)

private theorem interior_neighbours {a b z : V} {l : List V} (hc : List.IsChain G.Adj (a :: l ++ [b]))
    (hn : (a :: l ++ [b]).Nodup) (hz : z ∈ l) :
    ∃ u v, G.Adj z u ∧ G.Adj z v ∧ u ≠ v ∧ u ∈ a :: l ++ [b] ∧ v ∈ a :: l ++ [b] := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hz
  let l₁ := a :: pre; let l₂ := post ++ [b]
  have ne₁ : l₁ ≠ [] := List.cons_ne_nil _ _; have ne₂ : l₂ ≠ [] := by simp [l₂]
  have eq : a :: (pre ++ z :: post) ++ [b] = l₁ ++ z :: l₂ := by simp [l₁,l₂,List.append_assoc]
  rw [eq] at hc hn ⊢
  let u := l₁.getLast ne₁; let v := l₂.head ne₂
  have hu : u ∈ l₁ := List.getLast_mem ..
  have hv : v ∈ l₂ := List.head_mem ..
  have hzu : G.Adj u z := (List.isChain_append.mp hc).2.2 u (by simp [u,List.getLast?_eq_some_getLast]) z (by simp)
  have hzv : G.Adj z v := (List.isChain_append.mp (show List.IsChain G.Adj ([z] ++ l₂) from (List.isChain_append.mp hc).2.1)).2.2
    z (by simp) v (by simp [v,List.head?_eq_some_head ne₂])
  exact ⟨u,v,hzu.symm,hzv,(List.nodup_append.mp hn).2.2 _ hu _ (List.mem_cons_of_mem _ hv),
    List.mem_append_left _ hu,List.mem_append_right _ (List.mem_cons_of_mem _ hv)⟩

end Intervals

section StarConsequences

open SimpleGraph
open private supportV from GroupOptimization.Matroid.TutteGraphic

/-- Three noncollinear contacts of an exterior three-arm tree give a new
K₃,₃ subdivision whose corner is the centre of the tree. -/
private theorem Grid.root_on_star {V : Type} [Fintype V] {G : SimpleGraph V} (T : Grid G) (p : Fin 3 ↪ V)
    (hp : ∀ i, p i ∈ T.vertices) (hnl : ∀ i j, ¬ ∀ k, p k ∈ T.line i j)
    (v : V) (hv : v ∉ T.vertices) (l : Fin 3 → List V) (hc : ∀ i, List.IsChain G.Adj (v :: l i ++ [p i]))
    (hn : ∀ i, (l i).Nodup) (ho : ∀ i z, z ∈ l i → z ∉ T.vertices ∧ z ≠ v)
    (hu : ∀ i j z, z ∈ l i → z ∈ l j → i = j) :
    ∃ Q : Grid G, v ∈ range Q.corner := by
  obtain ⟨s,i,j,a,ha,Q₁,h₁⟩ := T.firstPin (hp 0)
  let U := T.rotate s i j
  have eqV : U.vertices = T.vertices := T.rotate_vertices ..
  obtain ⟨b,Q₂,o₂,h₂⟩ := Q₁.next (eqV ▸ hp 1)
  obtain ⟨c,Q₃,o₃,h₃⟩ := Q₂.next (eqV ▸ hp 2)
  let P := pins3 a b c
  let D : Drawing G P.graph := Q₃.drawing
  have marks (k : Fin 3) : D.point (P.pin k) = p k := by
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl|rfl|rfl
    · exact (o₃ 0).trans ((o₂ 0).trans h₁)
    · exact (o₃ 1).trans h₂
    exact h₃
  have need : needRoot P := by
    refine ⟨fun u v eq ↦ p.injective ((marks u).symm.trans ((congrArg D.point eq).trans (marks v))),?_⟩
    rintro ⟨e,he⟩; apply hnl (rotLine s i j (edgeIJ e)).1 (rotLine s i j (edgeIJ e)).2
    intro k
    exact (T.rotate_line s i j _ _ _).mp (marks k ▸ Q₃.on_line (P.pin k) e (he k))
  let flag := decide (a = 6)
  have aa : (if flag then (6 : Fin 15) else 0) = a := by rcases ha with rfl|rfl <;> decide
  let w := rootWord flag b c
  have valid : rootCode P w := by
    have h := root_table flag b c; dsimp only at h; rw [aa] at h; exact h need
  have dv : D.vertices = T.vertices := Q₃.all_vertices.trans eqV
  let Q := D.star P.pin v (dv ▸ hv) l (fun k ↦ by rw [marks]; exact hc k) hn
    (fun k z hz ↦ ⟨dv ▸ (ho k z hz).1,(ho k z hz).2⟩) hu
  let k := groups 6 w (Fin.last P.n)
  obtain ⟨H,hh⟩ := Q.rootedGrid (groups 6 w) (roots (P.n+1) w) (distance w) k (Fin.last P.n)
    (code_descends valid.1) valid.2.1 valid.2.2.1 (fun i j ↦ by
      have cross := code_crosses (valid.2.2.2 (gridEdge i j))
      rw [(by decide : ∀ i j, k33.tail (gridEdge i j) = leftCorner i),
        (by decide : ∀ i j, k33.head (gridEdge i j) = rightCorner j)] at cross; exact cross)
  exact ⟨H,k,hh.trans (addBasis_last D.point v (fun h ↦ hv (dv ▸ (Or.inl h : v ∈ D.vertices))))⟩

/-- Two colored cubics on opposite sides of a subdivision force one of the
finite graft obstructions. The four model labels are the two cubics and
their two common colored neighbors. -/
private theorem Grid.twin_obstruction {r : ℕ} {A : Matrix (Fin r) α F} {S : Set α}
    (T : Grid (edgeGraph A S)) (hr : Regular M) (hA : Represents A M) (hS : S ⊆ M.E)
    (he : ∀ j ∈ S, ∃ a c, A.col j = endCol a c) {x : α} (hx : x ∈ M.E) (hxs : x ∉ S)
    {w : Fin r} (hw : w ∉ T.vertices) (p : Fin 3 → Fin r) (hp : ∀ i, p i ∈ T.vertices)
    (inj : Function.Injective (![T.corner 0,p 0,p 1,p 2] : Fin 4 → Fin r))
    (hc : ∀ i, (edgeGraph A S).Adj w (p i))
    (h₀ : (edgeGraph A S).Adj (T.corner 0) (p 0)) (h₁ : (edgeGraph A S).Adj (T.corner 0) (p 1))
    (loc : ∃ i j, i ≠ j ∧ p 0 ∈ T.line 0 i ∧ p 1 ∈ T.line 0 j)
    (hz : A.col x = fourVector ![T.corner 0,p 0,p 1,w]) : HasExceptional M := by
  obtain ⟨a,b,c,U,pu⟩ := T.pinThree p hp
  let P := pins3 a b c
  let D := U.drawing
  have adj (i) : (edgeGraph A S).Adj w (D.point (P.pin i)) := (pu i) ▸ hc i
  let E := D.star P.pin w (U.all_vertices ▸ hw) (fun _ ↦ []) (fun i ↦ by simpa using adj i)
    (by simp) (by simp) (by simp)
  have new : w ∉ range D.point := fun h ↦ hw (U.all_vertices ▸ (Or.inl h : w ∈ D.vertices))
  have step (i : Fin P.n) : E.point i.castSucc = U.drawing.point i := addBasis_cast D.point w new i
  have last : E.point (Fin.last P.n) = w := addBasis_last D.point w new
  have centre : E.point (P.corner 0).castSucc = T.corner 0 := (step _).trans (U.base 0)
  have marks (i) : E.point (P.pin i).castSucc = p i := (step _).trans (pu i)
  let H := (E.link (P.corner 0).castSucc (P.pin 0).castSucc (show _ by rwa [centre,marks])).link
    (P.corner 0).castSucc (P.pin 1).castSucc (show _ by change (edgeGraph A S).Adj (E.point _) (E.point _); rwa [centre,marks])
  have need : needTwin P := by
    constructor
    · let f : Fin 4 → Fin P.n := ![P.corner 0,P.pin 0,P.pin 1,P.pin 2]
      have eq : U.drawing.point ∘ f = (![T.corner 0,p 0,p 1,p 2] : Fin 4 → Fin r) := by
        funext i; fin_cases i <;> first | exact U.base 0 | exact pu 0 | exact pu 1 | exact pu 2
      intro i j h; exact inj ((congrFun eq i).symm.trans ((congrArg U.drawing.point h).trans (congrFun eq j)))
    obtain ⟨i,j,hij,hi,hj⟩ := loc
    refine ⟨i,j,hij,(U.line_iff _ _).mpr ?_,(U.line_iff _ _).mpr ?_⟩
    · rw [(by decide : ∀ i, edgeIJ (gridEdge 0 i) = (0,i)),pu]; exact hi
    rw [(by decide : ∀ j, edgeIJ (gridEdge 0 j) = (0,j)),pu]; exact hj
  let wcode := twinWord a b c
  have valid := shape_fits (twin_table a b c need)
  refine H.obstruction hr hA hS he hx hxs (twinMarks P 0) ?_ _ _ _ _ valid
  rw [hz]; apply congrArg fourVector; funext i
  fin_cases i <;> first | exact centre.symm | exact (marks 0).symm | exact (marks 1).symm | exact last.symm

end StarConsequences

section RootedExterior

open SimpleGraph
open private supportV Ends activeV active_degree neighbours neighbour_active card_neighbours
  spanning_columns shore_zero_at from GroupOptimization.Matroid.TutteGraphic

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The ordinary graph of a minimal four-terminal graft satisfies the vertex
conditions for every subdivision of the bipartite minor. -/
private theorem exterior_conditions {r : ℕ} {A : Matrix (Fin r) α F} {x : α}
    (hm : MinimalMixed M) (hr : Regular M) (hx : x ∈ M.E) (hnc : ¬ M.IsColoop x)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hc : KConnected 3 (M.delete {x}))
    (hf : (supportV (A.col x)).ncard = 4) (hsize : 4 ≤ (M.delete {x}).E.ncard)
    (hrank : 5 ≤ rank (M.delete {x}) (M.delete {x}).E) :
    ∃ H : ExteriorConditions (edgeGraph A (M.delete {x}).E),
      H.active = activeV (M.delete {x}) A ∧ H.color = supportV (A.col x) := by
  let N := M.delete {x}
  have hd := represents_delete hA {x}
  have hs : M.Spanning (M.E \ {x}) :=
    not_not.mp (mt Matroid.isColoop_iff_sdiff_not_spanning.mpr hnc)
  have hcol := (spanning_columns hA sdiff_subset).mp hs x hx
  obtain ⟨K,hK,_⟩ := existsUnique_cycleMatroid k33
  refine ⟨{ active := activeV N A, color := supportV (A.col x), four := hf,
            marked_active := ?_, endpoint := ?_, degree := ?_,
            separated := ?_, exterior := ?_ },rfl,rfl⟩
  · intro u hu
    by_contra h
    exact hu (shore_zero_at (S := N.E) (fun j hj ↦ not_not.mp (fun hn ↦ h ⟨j,hj,hn⟩)) hcol)
  · intro u v h
    exact neighbour_active (M := N) (A := A) h.symm
  · intro u hu; change 3 ≤ (neighbours N A u).ncard
    rw [card_neighbours hd he hc hsize]; exact active_degree hc hsize hd hu
  · exact fun ha hb ai ak bi bk U haU hbU ↦ cross_away hd he hc hsize ha hb ai ak bi bk U haU hbU
  intro T v hv ho
  obtain ⟨hv',u,a,b,hu,hab,ha,hb,eq⟩ :=
    exterior_vertex hm hr hx hnc hA he hc hf hrank hK hv (T.avoids hd he hK ho)
  exact ⟨hv',u,a,b,fun h ↦ h hu,hab,ha,hb,eq⟩

private theorem corner_zero (T : Grid G) {v : V} (hv : v ∈ range T.corner) :
    ∃ U : Grid G, U.corner 0 = v ∧ U.vertices = T.vertices := by
  obtain ⟨c,rfl⟩ := hv
  obtain ⟨s,a,b,eq⟩ := (by decide : ∀ c, ∃ s a b, rotCorner s a b 0 = c) c
  exact ⟨T.rotate s a b,congrArg T.corner eq,T.rotate_vertices s a b⟩

private theorem cubic_on_grid (T : Grid G) (v : V) (hv : T.corner 0 = v)
    (hdeg : (G.neighborSet v).ncard ≤ 3) {a} (h : G.Adj v a) :
    ∃ j, T.first 0 j = a := by
  have eq := T.cubic_neighbours 0 (show _ by rwa [show T.corner (leftCorner 0) = v from hv])
  change a ∈ G.neighborSet v at h
  rwa [show v = T.corner (leftCorner 0) from hv.symm,eq] at h

/-- If a cubic omitted by one subdivision becomes a corner of another,
every omitted active vertex of the second subdivision yields the twin obstruction. -/
private theorem exception_at_root {r : ℕ} {A : Matrix (Fin r) α F} {x : α} {S : Set α}
    (hr : Regular M) (hA : Represents A M) (hS : S ⊆ M.E)
    (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b) (hx : x ∈ M.E) (hxs : x ∉ S)
    (H : ExteriorConditions (edgeGraph A S)) (hcolor : H.color = supportV (A.col x))
    (T Q : Grid (edgeGraph A S)) {v w} (hva : v ∈ H.active) (hv : v ∉ T.vertices)
    (hroot : v ∈ range Q.corner) (hwa : w ∈ H.active) (hw : w ∉ Q.vertices) : HasExceptional M := by
  classical
  obtain ⟨U,h0,eqV⟩ := corner_zero Q hroot
  have hout : w ∉ U.vertices := eqV ▸ hw
  obtain ⟨vc,u,a,b,_,hab,ha,hb,nv⟩ := H.exterior T v hva hv
  obtain ⟨wc,t,a',b',ht,hab',ha',hb',nw⟩ := H.exterior U w hwa hout
  have small : ((edgeGraph A S).neighborSet v).ncard ≤ 3 := by
    rw [nv]; have h := ncard_insert_le u ({a,b} : Set _); rwa [ncard_pair hab] at h
  have onGrid {y} (h : (edgeGraph A S).Adj v y) : y ∈ U.vertices := by
    obtain ⟨i,rfl⟩ := cubic_on_grid U v h0 small h
    exact U.line_mem (U.first_line 0 i)
  have notAdj : ¬ (edgeGraph A S).Adj v w := fun h ↦ hout (onGrid h)
  have vw : v ≠ w := fun e ↦ hout (Or.inl ⟨0,h0.trans e⟩)
  obtain ⟨new,injected⟩ := common_colored H.four vc wc vw notAdj hab ha hb nv ht hab' ha' hb' nw
  have va : (edgeGraph A S).Adj v a := by change a ∈ (edgeGraph A S).neighborSet v; rw [nv]; simp
  have vb : (edgeGraph A S).Adj v b := by change b ∈ (edgeGraph A S).neighborSet v; rw [nv]; simp
  have wt : (edgeGraph A S).Adj w t := by change t ∈ (edgeGraph A S).neighborSet w; rw [new]; simp
  have ton : t ∈ U.vertices := by by_contra ho; exact ht (H.exterior U t (H.endpoint wt.symm) ho).1
  let g : Fin 4 ↪ Fin r := ⟨![v,a,b,w],injected⟩
  have hz := marked_quad (A.col x) g (hcolor ▸ H.four) (fun i ↦ by
    change g i ∈ supportV (A.col x); rw [← hcolor]
    fin_cases i <;> first | exact vc | exact ha | exact hb | exact wc)
  have hc (i : Fin 3) : (edgeGraph A S).Adj w (![a,b,t] i) := by
    change _ ∈ (edgeGraph A S).neighborSet w; rw [new]; fin_cases i <;> simp
  obtain ⟨i,hi⟩ := cubic_on_grid U v h0 small va
  obtain ⟨j,hj⟩ := cubic_on_grid U v h0 small vb
  apply U.twin_obstruction hr hA hS he hx hxs hout ![a,b,t]
  · intro k; fin_cases k <;> first | exact onGrid va | exact onGrid vb | exact ton
  · rw [h0]; exact distinct_four (d := t) va.ne vb.ne (fun e ↦ ht (e ▸ vc)) hab (fun e ↦ ht (e ▸ ha)) (fun e ↦ ht (e ▸ hb))
  · exact hc
  · rwa [h0]
  · rwa [h0]
  · exact ⟨i,j,fun e ↦ hab (hi.symm.trans (e ▸ hj)),hi ▸ U.first_line 0 i,hj ▸ U.first_line 0 j⟩
  rw [h0]; exact hz

end RootedExterior

section ExteriorBridges

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A component of the vertices off a subdivision, with its boundary vertices. -/
private structure GridBridge (T : Grid G) where
  body : Set V
  nonempty : body.Nonempty
  off : Disjoint body T.vertices
  connected : ∀ (u) (hu : u ∈ body) (v) (hv : v ∈ body), (G.induce body).Reachable ⟨u,hu⟩ ⟨v,hv⟩
  boundary : ∀ u ∈ body, ∀ v ∉ body, G.Adj u v → v ∈ T.vertices

private def GridBridge.feet {T : Grid G} (B : GridBridge T) : Set V :=
  {v | v ∉ B.body ∧ ∃ u ∈ B.body, G.Adj u v}

private theorem GridBridge.onGrid {T : Grid G} (B : GridBridge T) {v} (h : v ∈ B.feet) : v ∈ T.vertices :=
  let ⟨ho,u,hu,he⟩ := h; B.boundary u hu v ho he

private theorem bridge_of_outside (H : ExteriorConditions G) (T : Grid G) {z} (hz : z ∈ H.active)
    (ho : z ∉ T.vertices) : ∃ B : GridBridge T, z ∈ B.body ∧ B.body ⊆ H.active := by
  classical
  let K := G.induce T.verticesᶜ
  let w : ↥(T.verticesᶜ) := ⟨z,ho⟩
  let W := {v : V | ∃ hv : v ∉ T.vertices, K.Reachable w ⟨v,hv⟩}
  have zin : z ∈ W := ⟨ho,Reachable.refl _⟩
  have onW {v : V} (hv : v ∈ W) : v ∉ T.vertices := hv.choose
  have adj {u v : V} (hu : u ∈ W) (hv : v ∉ T.vertices) (he : G.Adj u v) : v ∈ W :=
    ⟨hv,hu.choose_spec.trans (show K.Adj ⟨u,hu.choose⟩ ⟨v,hv⟩ from he).reachable⟩
  refine ⟨{ body := W, nonempty := ⟨z,zin⟩, off := Set.disjoint_left.mpr (fun _ h ↦ onW h)
            connected := ?_, boundary := fun u hu v hv he ↦ by by_contra h; exact hv (adj hu h he) },zin,?_⟩
  · intro u hu v hv
    let f {a : ↥(T.verticesᶜ)} (p : K.Walk w a) : (G.induce W).Reachable ⟨z,zin⟩ ⟨a.val,⟨a.2,p.reachable⟩⟩ := by
      have lift {a b : ↥(T.verticesᶜ)} (ha : a.val ∈ W) (q : K.Walk a b) :
          ∃ hb : b.val ∈ W, (G.induce W).Reachable ⟨a.val,ha⟩ ⟨b.val,hb⟩ := by
        induction q with
        | nil => exact ⟨ha,Reachable.refl _⟩
        | @cons a b c e q ih =>
          have hb := adj ha b.2 e
          obtain ⟨hc,hr⟩ := ih hb
          exact ⟨hc,(show (G.induce W).Adj ⟨a.val,ha⟩ ⟨b.val,hb⟩ from e).reachable.trans hr⟩
      exact (lift zin p).choose_spec
    exact (f hu.choose_spec.some).symm.trans (f hv.choose_spec.some)
  intro u hu
  by_cases h : u = z
  · exact h ▸ hz
  have p := hu.choose_spec.some.reverse
  exact H.endpoint (show G.Adj u p.snd.val from p.adj_snd (p.not_nil_of_ne (fun e ↦ h (congrArg Subtype.val e))))

private theorem Grid.corner_active (H : ExteriorConditions G) (T : Grid G) (c : Fin 6) :
    T.corner c ∈ H.active := by
  obtain ⟨U,eq,_⟩ := corner_zero T (mem_range_self c)
  exact eq ▸ H.endpoint (U.first_adj 0 0)

private theorem Grid.corner_away (T : Grid G) (a b : V) :
    ∃ z ∈ range T.corner, z ≠ a ∧ z ≠ b := by
  by_contra! bad
  have sub : range T.corner ⊆ ({a,b} : Set V) := fun z hz ↦ by
    by_cases h : z = a; exact Or.inl h; exact Or.inr (bad z hz h)
  have n := ncard_le_ncard sub
  have m := ncard_insert_le a ({b} : Set V)
  simp [ncard_range_of_injective T.corner.injective] at n
  simp only [ncard_singleton] at m; omega

private theorem GridBridge.third (H : ExteriorConditions G) {T : Grid G} (B : GridBridge T)
    (hactive : B.body ⊆ H.active) (i k : V) : ∃ v ∈ B.feet, v ≠ i ∧ v ≠ k := by
  classical
  by_contra! bad
  have hsmall : B.feet ⊆ ({i,k} : Set V) := fun z hz ↦ by
    by_cases h : z = i; exact Or.inl h; exact Or.inr (bad z hz h)
  obtain ⟨v,hv⟩ := B.nonempty
  obtain ⟨b,⟨c,rfl⟩,hi,hk⟩ := T.corner_away i k
  -- Only boundary vertices need be removed; a proposed separator may itself meet the body.
  let p := if (i ∈ B.feet) then i else T.corner c
  let q := if (k ∈ B.feet) then k else T.corner c
  obtain ⟨b,⟨d,rfl⟩,bp,bq⟩ := T.corner_away p q
  have outside {e} (h : e ∈ range T.corner) : e ∉ B.body :=
    fun he ↦ Set.disjoint_left.mp B.off he (Or.inl h)
  have vp : v ≠ p := by
    dsimp [p]; split_ifs with hh
    · exact fun eq ↦ hh.1 (eq ▸ hv)
    exact fun eq ↦ outside (mem_range_self c) (eq ▸ hv)
  have vq : v ≠ q := by
    dsimp [q]; split_ifs with hh
    · exact fun eq ↦ hh.1 (eq ▸ hv)
    exact fun eq ↦ outside (mem_range_self c) (eq ▸ hv)
  obtain ⟨a,ha,z,hz,_,_,zp,zq,e⟩ := H.separated (hactive hv) (T.corner_active H d) vp vq bp bq
    B.body hv (outside (mem_range_self d))
  have foot : z ∈ B.feet := ⟨hz,a,ha,e⟩
  rcases hsmall foot with h | h
  · subst z; exact zp (by simp [p,foot])
  obtain rfl : z = k := h; exact zq (by simp [q,foot])

private theorem GridBridge.path {T : Grid G} (B : GridBridge T) {a b} (ha : a ∈ B.feet)
    (hb : b ∈ B.feet) :
    ∃ fresh : List V, List.IsChain G.Adj (a :: fresh ++ [b]) ∧ fresh.Nodup ∧ ∀ z ∈ fresh, z ∈ B.body := by
  classical
  obtain ⟨_,u,hu,ua⟩ := ha
  obtain ⟨_,v,hv,vb⟩ := hb
  obtain ⟨p,hp⟩ := (B.connected u hu v hv).exists_walk_length_eq_dist
  let f := (Embedding.induce (G := G) B.body).toHom
  let q : G.Walk u v := p.map f
  refine ⟨q.support,?_,?_,?_⟩
  · rw [List.cons_append,← q.support_concat vb]; exact (Walk.cons ua.symm (q.concat vb)).isChain_adj_support
  · rw [show q.support = p.support.map f from p.support_map f]
    exact (p.isPath_of_length_eq_dist hp).support_nodup.map Subtype.val_injective
  intro z hz
  obtain ⟨y,_,eqz⟩ := List.mem_map.mp ((p.support_map f) ▸ hz : z ∈ p.support.map f)
  exact eqz ▸ y.2

end ExteriorBridges

section CollinearBridges

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V}

private theorem triple_neighbours {z u v w : V} (h : (G.neighborSet z).ncard ≤ 3)
    (hu : G.Adj z u) (hv : G.Adj z v) (hw : G.Adj z w) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    G.neighborSet z = {u,v,w} := by
  apply Eq.symm
  apply eq_of_subset_of_ncard_le (insert_subset hu (pair_subset hv hw))
  rwa [ncard_insert_of_notMem (by simpa [uv,uw] : u ∉ ({v,w} : Set V)),ncard_pair vw]

private theorem exterior_degree (H : ExteriorConditions G) (T : Grid G) {z} (ha : z ∈ H.active)
    (ho : z ∉ T.vertices) : (G.neighborSet z).ncard ≤ 3 := by
  obtain ⟨_,u,a,b,_,ab,_,_,eq⟩ := H.exterior T z ha ho
  rw [eq]; have h := ncard_insert_le u ({a,b} : Set _); rwa [ncard_pair ab] at h

/-- A shortest subdivision cannot have a component whose attachments are
all on one line. The first and last attachments would separate the
component and the skipped interval unless a skipped nonattachment exists. -/
private theorem GridBridge.not_collinear (H : ExteriorConditions G) {T : Grid G} (B : GridBridge T)
    (hactive : B.body ⊆ H.active) (hmin : ∀ Q : Grid G, Q.corner = T.corner → T.weight ≤ Q.weight)
    (i j : Fin 3) : ¬ ∀ z ∈ B.feet, z ∈ T.line i j := by
  classical
  intro same
  obtain ⟨w,hw⟩ := B.nonempty
  have third := B.third H hactive
  obtain ⟨f,hf,_⟩ := third w w
  obtain ⟨pre,mid,post,a,b,eq,ha,hb,ab,between⟩ :=
    interval_of_attachments _ (T.line_nodup i j) B.feet same ⟨f,hf⟩ third
  obtain ⟨fresh,hchain,hn,hfresh⟩ := B.path ha hb
  obtain ⟨Q,hcorner,hweight,skipped⟩ := T.detour eq hchain hn
    (fun z hz ↦ Set.disjoint_left.mp B.off (hfresh z hz))
  have le := hmin Q hcorner
  let I : Set V := {z | z ∈ mid}
  have old {z} (hz : z ∈ a :: mid ++ [b]) : z ∈ T.vertices := by
    apply T.line_mem (i := i) (j := j)
    rw [eq,List.mem_append]; right
    simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_singleton] at hz ⊢
    tauto
  have dis : Disjoint B.body I := Set.disjoint_left.mpr (fun z hB hi ↦ Set.disjoint_left.mp B.off hB
    (old (by simp [show z ∈ mid from hi])))
  have nd := T.line_nodup i j; rw [eq] at nd
  have ndmid : (a :: mid ++ [b]).Nodup := by
    have h' := (List.nodup_append.mp nd).2.1
    have sub := (List.prefix_append (a :: mid ++ [b]) post).sublist
    apply List.Nodup.sublist sub
    simpa [List.append_assoc] using h'
  have chain := T.chain i j; change List.IsChain G.Adj (T.line i j) at chain
  rw [eq] at chain
  have chain' : List.IsChain G.Adj (a :: mid ++ [b]) := (List.isChain_cons_split.mp (List.isChain_split.mp chain).2).1
  have onI {z} (h : z ∈ I) := interior_neighbours chain' ndmid h
  have act {z} (h : z ∈ I) : z ∈ H.active :=
    let ⟨_,_,e,_⟩ := onI h; H.endpoint e
  have deg {z} (h : z ∈ I) := exterior_degree H Q (act h) (skipped z h)
  have markedI : I ⊆ H.color := fun z h ↦ (H.exterior Q z (act h) (skipped z h)).1
  have markedB : B.body ⊆ H.color := fun z h ↦ (H.exterior T z (hactive h) (Set.disjoint_left.mp B.off h)).1
  have all := ncard_le_ncard (union_subset markedB markedI)
  rw [ncard_union_eq dis,H.four] at all
  have neighbors {z} (hz : z ∈ I) (hfoot : z ∈ B.feet) :
      ∃ t ∈ B.body, ∀ y, G.Adj z y → y ∈ a :: mid ++ [b] ∨ y = t := by
    obtain ⟨u,v,eu,ev,uv,mu,mv⟩ := onI hz
    obtain ⟨_,t,ht,e⟩ := hfoot
    have dif {y} (hy : y ∈ a :: mid ++ [b]) : y ≠ t :=
      fun eq ↦ Set.disjoint_left.mp B.off ht (eq ▸ old hy)
    have nh := triple_neighbours (deg hz) eu ev e.symm uv (dif mu) (dif mv)
    refine ⟨t,ht,fun y hy ↦ ?_⟩; change y ∈ G.neighborSet z at hy; rw [nh] at hy
    rcases hy with h|h|h
    · exact Or.inl (h ▸ mu)
    · exact Or.inl (h ▸ mv)
    exact Or.inr h
  have exists_free : ∃ z ∈ I, z ∉ B.feet := by
    by_contra! bad
    obtain ⟨_,⟨d,rfl⟩,da,db⟩ := T.corner_away a b
    have dT : T.corner d ∈ T.vertices := Or.inl (mem_range_self d)
    have dQ : T.corner d ∈ Q.vertices := Or.inl ⟨d,congrArg (fun f : Fin 6 ↪ V ↦ f d) hcorner⟩
    have out : T.corner d ∉ B.body ∪ I := fun h ↦ h.elim
      (fun h ↦ Set.disjoint_left.mp B.off h dT) (fun h ↦ skipped _ h dQ)
    have wa : w ≠ a := fun e ↦ ha.1 (e ▸ hw)
    have wb : w ≠ b := fun e ↦ hb.1 (e ▸ hw)
    obtain ⟨u,hu,z,hz,_,_,za,zb,e⟩ := H.separated (hactive hw) (T.corner_active H d) wa wb da db
      (B.body ∪ I) (Or.inl hw) out
    rcases hu with hu|hu
    · have hft : z ∈ B.feet := ⟨fun h ↦ hz (Or.inl h),u,hu,e⟩
      exact hz (Or.inr (between z hft za zb))
    obtain ⟨t,ht,nn⟩ := neighbors hu (bad _ hu)
    rcases nn z e with hm|rfl
    · simp only [List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hm
      exact hz (Or.inr ((hm.resolve_left za).resolve_right zb))
    exact hz (Or.inl ht)
  obtain ⟨d,hd,notfoot⟩ := exists_free
  obtain ⟨c,hc,ca,cb⟩ := third a b
  have cm : c ∈ I := between c hc ca cb
  have cd : c ≠ d := fun eq ↦ notfoot (eq ▸ hc)
  have two := ncard_le_ncard (pair_subset cm hd); rw [ncard_pair cd] at two
  have fresh_bound : fresh.length ≤ B.body.ncard := by
    rw [← List.toFinset_card_of_nodup hn,← ncard_coe_finset]
    exact ncard_le_ncard (fun z hz ↦ hfresh z (List.mem_toFinset.mp hz))
  have cardI : I.ncard = mid.length := by
    have eqI : I = (mid.toFinset : Set V) := by ext z; simp [I]
    rw [eqI,ncard_coe_finset,List.toFinset_card_of_nodup]
    exact (List.nodup_append.mp ((List.nodup_cons.mp (List.cons_append .. ▸ ndmid)).2)).1
  have twoB : B.body.ncard = 2 := by omega
  obtain ⟨u,v,uv,eqB⟩ := ncard_eq_two.mp twoB
  have hu : u ∈ B.body := eqB ▸ mem_insert ..
  have hv : v ∈ B.body := eqB ▸ (by simp)
  have eqI : I = {c,d} := (eq_of_subset_of_ncard_le (pair_subset cm hd) (by rw [ncard_pair cd]; omega)).symm
  have every : H.color = B.body ∪ I := (eq_of_subset_of_ncard_le (union_subset markedB markedI) (by
    rw [ncard_union_eq dis,H.four]; omega)).symm
  have touches {y} (hy : y ∈ B.body) : G.Adj y c := by
    obtain ⟨_,_,p,q,_,pq,hp,hq,nh⟩ := H.exterior T y (hactive hy) (Set.disjoint_left.mp B.off hy)
    have es {s} (hs : s ∈ ({p,q} : Set V)) : G.Adj y s := by
      change s ∈ G.neighborSet y; rw [nh]; exact Or.inr hs
    have ep := es (mem_insert p {q}); have eq := es (by simp : q ∈ ({p,q} : Set V))
    have classif {s} (hs : s ∈ H.color) (e : G.Adj y s) : s ∈ B.body ∨ s = c := by
      rw [every] at hs
      refine hs.imp_right (fun h ↦ ?_)
      rw [eqI] at h
      exact h.resolve_right (fun h ↦ notfoot ⟨fun hb ↦ Set.disjoint_left.mp dis hb hd,y,hy,h ▸ e⟩)
    rcases classif hp ep with h|rfl
    · rcases classif hq eq with h'|rfl
      · rw [eqB] at h h' hy
        simp only [mem_insert_iff,mem_singleton_iff] at h h' hy
        exact (by grind [ep.ne,eq.ne] : False).elim
      exact eq
    exact ep
  obtain ⟨t,ht,nn⟩ := neighbors cm hc
  have same {y} (hy : y ∈ B.body) : y = t := (nn y (touches hy).symm).resolve_left
    (fun hm ↦ Set.disjoint_left.mp B.off hy (old hm))
  exact uv ((same hu).trans (same hv).symm)

end CollinearBridges

section NoncollinearBridges

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V}

private theorem Grid.line_intersection (T : Grid G) {z i j k l}
    (h : z ∈ T.line i j) (h' : z ∈ T.line k l) :
    (i = k ∧ j = l) ∨ (i = k ∧ z = T.corner (leftCorner i)) ∨ (j = l ∧ z = T.corner (rightCorner j)) := by
  simp only [Grid.line,List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h h'
  have opposite (i j : Fin 3) : T.corner (leftCorner i) ≠ T.corner (rightCorner j) :=
    T.corner.injective.ne ((by decide : ∀ i j, leftCorner i ≠ rightCorner j) i j)
  have left : Function.Injective (fun i ↦ T.corner (leftCorner i)) := T.corner.injective.comp (Fin.castAdd_injective 3 3)
  have right : Function.Injective (fun i ↦ T.corner (rightCorner i)) := T.corner.injective.comp (Fin.natAdd_injective 3 3)
  rcases h with h|h|h <;> rcases h' with g|g|g
  · exact Or.inr (Or.inl ⟨left (h.symm.trans g),h⟩)
  · exact (T.off _ _ _ g ⟨_,h.symm⟩).elim
  · exact (opposite _ _ (h.symm.trans g)).elim
  · exact (T.off _ _ _ h ⟨_,g.symm⟩).elim
  · exact Or.inl (T.unique _ _ _ _ _ h g)
  · exact (T.off _ _ _ h ⟨_,g.symm⟩).elim
  · exact (opposite _ _ (g.symm.trans h)).elim
  · exact (T.off _ _ _ g ⟨_,h.symm⟩).elim
  exact Or.inr (Or.inr ⟨right (h.symm.trans g),h⟩)

private theorem GridBridge.three_feet (H : ExteriorConditions G) {T : Grid G} (B : GridBridge T)
    (hactive : B.body ⊆ H.active) (hmin : ∀ Q : Grid G, Q.corner = T.corner → T.weight ≤ Q.weight) :
    ∃ p : Fin 3 ↪ V, (∀ i, p i ∈ B.feet) ∧ ∀ i j, ¬ ∀ t, p t ∈ T.line i j := by
  classical
  obtain ⟨w,_⟩ := B.nonempty
  obtain ⟨a,ha,_⟩ := B.third H hactive w w
  obtain ⟨b,hb,ba,_⟩ := B.third H hactive a a
  suffices ex : ∃ c ∈ B.feet, c ≠ a ∧ c ≠ b ∧
      ∀ i j, a ∈ T.line i j → b ∈ T.line i j → c ∉ T.line i j by
    obtain ⟨c,hc,ca,cb,hh⟩ := ex
    let p : Fin 3 ↪ V := ⟨![a,b,c],by
      intro i j; fin_cases i <;> fin_cases j <;> simp [*,Ne.symm ba,Ne.symm ca,Ne.symm cb]⟩
    exact ⟨p,by intro k; fin_cases k <;> first | exact ha | exact hb | exact hc,
      fun i j h ↦ hh i j (h 0) (h 1) (h 2)⟩
  by_cases shared : ∃ i j, a ∈ T.line i j ∧ b ∈ T.line i j
  · obtain ⟨i,j,ai,bi⟩ := shared
    obtain ⟨c,hc,co⟩ := not_forall.mp (B.not_collinear H hactive hmin i j) |>.imp
      (fun c' h ↦ Classical.not_imp.mp h)
    refine ⟨c,hc,fun e ↦ co (e ▸ ai),fun e ↦ co (e ▸ bi),?_⟩
    intro k l ak bk ck
    have h₁ := T.line_intersection ai ak
    have h₂ := T.line_intersection bi bk
    rcases h₁ with ⟨rfl,rfl⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ <;>
      rcases h₂ with hh | ⟨h,e'⟩ | ⟨h,e'⟩ <;> grind
  obtain ⟨c,hc,ca,cb⟩ := B.third H hactive a b
  exact ⟨c,hc,ca,cb,fun i j hi hj _ ↦ shared ⟨i,j,hi,hj⟩⟩

/-- Three chosen contacts have disjoint arms with a common center in the bridge. -/
private theorem GridBridge.arms {T : Grid G} (B : GridBridge T) (p : Fin 3 ↪ V) (hp : ∀ i, p i ∈ B.feet) :
    ∃ (v : V) (l : Fin 3 → List V), v ∈ B.body ∧
      (∀ i, List.IsChain G.Adj (v :: l i ++ [p i])) ∧
      (∀ i, (l i).Nodup) ∧ (∀ i z, z ∈ l i → z ∈ B.body ∧ z ≠ v) ∧
      (∀ i j z, z ∈ l i → z ∈ l j → i = j) := by
  classical
  choose t ht et using fun i ↦ (hp i).2
  let g (i : Fin 3) : B.body := ⟨t i,ht i⟩
  obtain ⟨v,q,path,sep⟩ := three_arms (G.induce B.body) g (fun i ↦ B.connected _ (ht 0) _ (ht i))
  let f := (Embedding.induce (G := G) B.body).toHom
  let l (i : Fin 3) := (q i).support.tail.map Subtype.val
  have mem {i z} (hz : z ∈ l i) : ∃ (y : B.body), y ∈ (q i).support.tail ∧ y.val = z := List.mem_map.mp hz
  have start (i) : v ∉ (q i).support.tail := (List.nodup_cons.mp ((q i).cons_tail_support.symm ▸ (path i).support_nodup)).1
  refine ⟨v.val,l,v.2,?_,fun i ↦ (path i).support_nodup.tail.map Subtype.val_injective,?_,?_⟩
  · intro i
    let h : G.Walk v.val (t i) := (q i).map f
    have eq : v.val :: l i = h.support := by
      rw [show h.support = (q i).support.map f from (q i).support_map f,← (q i).cons_tail_support]
      rfl
    rw [eq,← h.support_concat (et i)]
    exact (h.concat (et i)).isChain_adj_support
  · intro i z hz; obtain ⟨y,hy,rfl⟩ := mem hz
    exact ⟨y.2,fun eq ↦ start i (Subtype.ext eq ▸ hy)⟩
  intro i j z hz hz'; obtain ⟨a,ha,rfl⟩ := mem hz
  obtain ⟨b,hb,eq⟩ := mem hz'
  exact sep i j a ha (Subtype.ext eq ▸ hb)

end NoncollinearBridges

section SpanningGrid

open SimpleGraph
open private supportV from GroupOptimization.Matroid.TutteGraphic

private theorem spanning_or_exception {r : ℕ} {A : Matrix (Fin r) α F} {x : α} {S : Set α}
    (hr : Regular M) (hA : Represents A M) (hS : S ⊆ M.E)
    (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b) (hx : x ∈ M.E) (hxs : x ∉ S)
    (H : ExteriorConditions (edgeGraph A S)) (hcolor : H.color = supportV (A.col x))
    (T₀ : Grid (edgeGraph A S)) :
    HasExceptional M ∨ ∃ T : Grid (edgeGraph A S), H.active ⊆ T.vertices ∧
      ∀ Q : Grid (edgeGraph A S), Q.corner = T.corner → T.weight ≤ Q.weight := by
  classical
  obtain ⟨T,_,hl⟩ := T₀.shortest (fun _ ↦ True) trivial
  have hmin := fun (Q : Grid (edgeGraph A S)) (_ : Q.corner = T.corner) ↦ hl Q trivial
  by_cases covers : H.active ⊆ T.vertices
  · exact Or.inr ⟨T,covers,hmin⟩
  obtain ⟨w,hw,ho⟩ := not_subset.mp covers
  obtain ⟨B,_,ba⟩ := bridge_of_outside H T hw ho
  obtain ⟨p,hp,hnl⟩ := B.three_feet H ba hmin
  obtain ⟨v,l,hv,hc,hn,off,uniq⟩ := B.arms p hp
  have out := Set.disjoint_left.mp B.off hv
  obtain ⟨Q,hrv⟩ := T.root_on_star p (fun i ↦ B.onGrid (hp i)) hnl v out l hc hn
    (fun i z hz ↦ ⟨Set.disjoint_left.mp B.off (off i z hz).1,(off i z hz).2⟩) uniq
  obtain ⟨U,hroot,minU⟩ := Q.shortest (fun f ↦ v ∈ range f) hrv
  by_cases done : H.active ⊆ U.vertices
  · exact Or.inr ⟨U,done,fun W eq ↦ minU W (eq ▸ hroot)⟩
  obtain ⟨z,hz,hz'⟩ := not_subset.mp done
  exact Or.inl (exception_at_root hr hA hS he hx hxs H hcolor T U (ba hv) out hroot hz hz')

variable {V : Type} [Fintype V] {G : SimpleGraph V}

private theorem Grid.no_shortcut (T : Grid G)
    (hmin : ∀ Q : Grid G, Q.corner = T.corner → T.weight ≤ Q.weight) {i j a b pre mid post}
    (eq : T.line i j = pre ++ a :: (mid ++ b :: post)) (he : G.Adj a b) : mid = [] := by
  obtain ⟨Q,hq,hh,_⟩ := T.detour (fresh := []) eq (by simpa using he) (by simp) (by simp)
  have := hmin Q hq
  apply List.length_eq_zero_iff.mp; simp only [List.length_nil,Nat.add_zero] at hh; omega

/-- Each internal vertex of a shortest spanning subdivision has a neighbor
on a different line. Its predecessor and successor exhaust the neighbors
on its own line. -/
private theorem Grid.cross_chord (T : Grid G) (H : ExteriorConditions G) (span : H.active ⊆ T.vertices)
    (hmin : ∀ Q : Grid G, Q.corner = T.corner → T.weight ≤ Q.weight)
    {i j z} (hz : z ∈ T.inside i j) : ∃ y ∈ T.vertices, G.Adj z y ∧ y ∉ T.line i j := by
  classical
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hz
  let L := T.corner (leftCorner i) :: pre
  let R := post ++ [T.corner (rightCorner j)]
  have ln : L ≠ [] := List.cons_ne_nil _ _
  have rn : R ≠ [] := by simp [R]
  let a := L.getLast ln
  let b := R.head rn
  have l := L.dropLast_concat_getLast ln
  have rr := R.cons_head_tail rn
  change L.dropLast ++ [a] = L at l
  change b :: R.tail = R at rr
  have all : T.line i j = L.dropLast ++ a :: z :: b :: R.tail := calc
    _ = L ++ z :: R := by simp [Grid.line,L,R,eq,List.append_assoc]
    _ = _ := by conv_lhs => rw [← l,← rr]; simp only [List.append_assoc,List.singleton_append]
  have chain := T.chain i j; change List.IsChain G.Adj (T.line i j) at chain
  rw [all] at chain
  have za := (List.isChain_cons_cons.mp (List.isChain_split.mp chain).2).1.symm
  have non (y) (hy : G.Adj z y) (mem : y ∈ T.line i j) : y ∈ ({a,b} : Set V) := by
    rw [all,List.mem_append] at mem
    rcases mem with h|h
    · obtain ⟨s,t,eq'⟩ := List.append_of_mem h
      have eq'' : T.line i j = s ++ y :: ((t ++ [a]) ++ z :: b :: R.tail) := by
        simpa [eq',List.append_assoc] using all
      exact (List.append_ne_nil_of_right_ne_nil t (by simp : [a] ≠ []) (T.no_shortcut hmin eq'' hy.symm)).elim
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · exact mem_insert ..
    · exact (hy.ne rfl).elim
    · simp
    obtain ⟨s,t,eq'⟩ := List.append_of_mem h
    have eq'' : T.line i j = (L.dropLast ++ [a]) ++ z :: ((b::s) ++ y :: t) := by
      simpa [eq',List.append_assoc] using all
    exact (List.cons_ne_nil _ _ (T.no_shortcut hmin eq'' hy)).elim
  by_contra! bad
  have sub : G.neighborSet z ⊆ {a,b} := fun y hy ↦ non y hy (bad y (span (H.endpoint hy.symm)) hy)
  have deg := H.degree z (H.endpoint za)
  have count := ncard_le_ncard sub
  have bound := ncard_insert_le a ({b} : Set V)
  simp only [ncard_singleton] at bound; omega

end SpanningGrid

section TracedDrawings

open SimpleGraph
open GroupOptimization.Polyhedra (Digraph)

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- The closed and open parts of each original line are retained when a
drawing is split or relabelled. Every vertex in an open part has a chord
with its other endpoint outside the corresponding closed part. -/
private structure Traced (G : SimpleGraph V) (P : Subgrid k) where
  drawing : Drawing G P.graph
  closed : Fin 9 → Set V
  inner : Fin 9 → Set V
  incl : ∀ e, inner e ⊆ closed e
  onLine : ∀ u e, OnOldLine (P.tag u) e → drawing.point u ∈ closed e
  internal : ∀ u e, P.tag u = Sum.inr e → drawing.point u ∈ inner e
  trace : ∀ e z, z ∈ drawing.inside e → z ∈ inner (P.origin e)
  chord : ∀ e z, z ∈ inner e → ∃ y ∈ drawing.vertices, G.Adj z y ∧ y ∉ closed e

private def Grid.traced (T : Grid G)
    (hc : ∀ i j z, z ∈ T.inside i j → ∃ y ∈ T.vertices, G.Adj z y ∧ y ∉ T.line i j) :
    Traced G initialGrid where
  drawing := T.drawing
  closed e := {z | z ∈ T.line (edgeIJ e).1 (edgeIJ e).2}
  inner e := {z | z ∈ T.drawing.inside e}
  incl _ := fun z hz ↦ by change z ∈ T.line _ _; simp [Grid.line,show z ∈ T.inside _ _ from hz]
  onLine := T.initial.on_line
  internal := by intro u e h; cases h
  trace := fun _ _ h ↦ h
  chord := fun e z hz ↦ by
    obtain ⟨y,hy,ha,ho⟩ := hc _ _ z hz
    exact ⟨y,T.drawing_vertices ▸ hy,ha,ho⟩

private theorem Traced.next [Fintype V] {P : Subgrid k} (U : Traced G P) (z : V)
    (hz : z ∈ U.drawing.vertices) :
    ∃ (a : Fin (15+2*k)) (Q : Traced G (P.insert a)), Q.closed = U.closed ∧
      Q.drawing.vertices = U.drawing.vertices ∧
      (∀ i, Q.drawing.point ((P.insert a).pin i.castSucc) = U.drawing.point (P.pin i)) ∧
      Q.drawing.point ((P.insert a).pin (Fin.last k)) = z := by
  classical
  rcases hz with ⟨i,rfl⟩|⟨e,he⟩
  · let a : Fin (15+2*k) := ⟨i.val,by have := P.bound; have := i.isLt; omega⟩
    refine ⟨a,?_⟩
    have eq : P.place a = Sum.inl i := by simp [Subgrid.place,a,i.isLt]
    rw [show P.insert a = P.add (Sum.inl i) from congrArg P.add eq]
    let Q : Traced G (P.add (.inl i)) := ⟨U.drawing,U.closed,U.inner,U.incl,U.onLine,U.internal,U.trace,U.chord⟩
    refine ⟨Q,rfl,rfl,fun j ↦ ?_,?_⟩ <;> simp only [Q,Subgrid.add,Fin.lastCases_castSucc,Fin.lastCases_last] <;> rfl
  let a : Fin (15+2*k) := ⟨P.n+e.val,by have := P.bound; have := e.isLt; omega⟩
  refine ⟨a,?_⟩
  have eq : P.place a = Sum.inr e := by simp [Subgrid.place,a,Nat.mod_eq_of_lt e.isLt]
  rw [show P.insert a = P.add (Sum.inr e) from congrArg P.add eq]
  obtain ⟨D,old,last,vert,sub⟩ := U.drawing.split he
  let Q : Traced G (P.add (.inr e)) := {
    drawing := D, closed := U.closed, inner := U.inner, incl := U.incl
    onLine := fun j f ↦ by
      induction j using Fin.lastCases with
      | last => change OnOldLine (Fin.lastCases (.inr (P.origin e)) P.tag (Fin.last P.n)) f → D.point (Fin.last P.n) ∈ U.closed f
                rw [Fin.lastCases_last,last]; rintro rfl; exact U.incl _ (U.trace e z he)
      | cast i => change OnOldLine (Fin.lastCases (.inr (P.origin e)) P.tag i.castSucc) f → D.point i.castSucc ∈ U.closed f
                  rw [Fin.lastCases_castSucc,old]; exact U.onLine i f
    internal := fun j f ↦ by
      induction j using Fin.lastCases with
      | last => change Fin.lastCases (.inr (P.origin e)) P.tag (Fin.last P.n) = Sum.inr f → D.point (Fin.last P.n) ∈ U.inner f
                rw [Fin.lastCases_last,last]; rintro ⟨⟩; exact U.trace e z he
      | cast i => change Fin.lastCases (.inr (P.origin e)) P.tag i.castSucc = Sum.inr f → D.point i.castSucc ∈ U.inner f
                  rw [Fin.lastCases_castSucc,old]; exact U.internal i f
    trace := fun f w h ↦ by
      have hd := U.trace _ w (sub f w h)
      induction f using Fin.lastCases <;> simpa [Subgrid.add] using hd
    chord := fun f w h ↦ vert ▸ U.chord f w h }
  refine ⟨Q,rfl,vert,fun i ↦ ?_,?_⟩
  · change D.point (Fin.lastCases _ _ i.castSucc) = _; rw [Fin.lastCases_castSucc,old]
  change D.point (Fin.lastCases _ _ (Fin.last k)) = _; rw [Fin.lastCases_last,last]

private theorem Drawing.relabel {n m n' m' : ℕ} {D : Digraph n m} {D' : Digraph n' m'}
    (T : Drawing G D) (v : Fin n' → Fin n) (f : Fin m' → Fin m)
    (hv : Function.Bijective v) (hf : Function.Bijective f)
    (adj : ∀ e, (v (D'.tail e) = D.tail (f e) ∧ v (D'.head e) = D.head (f e)) ∨
      (v (D'.tail e) = D.head (f e) ∧ v (D'.head e) = D.tail (f e))) :
    ∃ U : Drawing G D', (∀ i, U.point i = T.point (v i)) ∧
      (∀ e z, z ∈ U.inside e ↔ z ∈ T.inside (f e)) ∧ U.vertices = T.vertices := by
  classical
  let forward (e) := v (D'.tail e) = D.tail (f e) ∧ v (D'.head e) = D.head (f e)
  let l (e) := if forward e then T.inside (f e) else (T.inside (f e)).reverse
  have mem (e z) : z ∈ l e ↔ z ∈ T.inside (f e) := by by_cases h : forward e <;> simp [l,h]
  let point := (⟨v,hv.1⟩ : Fin n' ↪ Fin n).trans T.point
  have ran : range point = range T.point := by
    ext z; constructor
    · rintro ⟨i,rfl⟩; exact ⟨v i,rfl⟩
    rintro ⟨i,rfl⟩; obtain ⟨j,rfl⟩ := hv.2 i; exact ⟨j,rfl⟩
  let U : Drawing G D' := {
    point, inside := l
    chain := fun e ↦ by
      change List.IsChain G.Adj (T.point (v (D'.tail e)) :: l e ++ [T.point (v (D'.head e))])
      by_cases h : forward e
      · simpa only [l,if_pos h,h.1,h.2] using T.chain (f e)
      obtain ⟨a,b⟩ := (adj e).resolve_left h
      have rev := List.isChain_reverse.mpr ((T.chain (f e)).imp (fun _ _ t ↦ t.symm) : List.IsChain (fun a b ↦ G.Adj b a) _)
      simpa [l,h,a,b,List.reverse_cons,List.append_assoc] using rev
    nodup := fun e ↦ by by_cases h : forward e <;> simp [l,h,T.nodup]
    off := fun e z hz ↦ ran ▸ T.off _ z ((mem e z).mp hz)
    unique := fun e g z he hg ↦ hf.1 (T.unique _ _ _ ((mem e z).mp he) ((mem g z).mp hg)) }
  refine ⟨U,fun _ ↦ rfl,mem,?_⟩
  change range point ∪ _ = range T.point ∪ _
  rw [ran]; congr 1
  ext z; constructor
  · rintro ⟨e,he⟩; exact ⟨f e,(mem e z).mp he⟩
  rintro ⟨e,he⟩; obtain ⟨i,rfl⟩ := hf.2 e; exact ⟨i,(mem i z).mpr he⟩

private instance (P : Subgrid k) : NeZero P.n := ⟨Nat.ne_zero_of_lt (P.corner 0).isLt⟩
private instance (P : Subgrid k) : NeZero P.m := ⟨P.positive.ne'⟩

private def renV (P : Subgrid k) (w : ℕ) (u : ℕ) := readFin P.n w 0 4 u
private def renE (P : Subgrid k) (w : ℕ) (u : ℕ) := readFin P.m w 64 4 u
private def renL (w : ℕ) (u : Fin 9) := readFin 9 w 128 4 u

/-- A relabelling of a pinned drawing. Edge directions and the order in
which distinct marks were inserted may change. -/
private def Renames (P Q : Subgrid k) (w : ℕ) : Prop :=
  let v := fun u : Fin Q.n ↦ renV P w u
  let f := fun e : Fin Q.m ↦ renE P w e
  let l := renL w
  Function.Bijective v ∧ Function.Bijective f ∧
  (∀ e, (v (Q.graph.tail e) = P.graph.tail (f e) ∧ v (Q.graph.head e) = P.graph.head (f e)) ∨
    (v (Q.graph.tail e) = P.graph.head (f e) ∧ v (Q.graph.head e) = P.graph.tail (f e))) ∧
  (∀ u e, OnOldLine (Q.tag u) e → OnOldLine (P.tag (v u)) (l e)) ∧
  (∀ u e, Q.tag u = Sum.inr e → P.tag (v u) = Sum.inr (l e)) ∧
  (∀ e, P.origin (f e) = l (Q.origin e)) ∧
  (∀ i, ∃ j, v (Q.pin i) = P.pin j) ∧ (∀ j, ∃ i, v (Q.pin i) = P.pin j)

private instance (P Q : Subgrid k) (w : ℕ) : Decidable (Renames P Q w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private theorem Traced.relabel {P Q : Subgrid k} (U : Traced G P) {w : ℕ} (h : Renames P Q w) :
    ∃ D : Traced G Q, D.drawing.vertices = U.drawing.vertices ∧
      range (D.drawing.point ∘ Q.pin) = range (U.drawing.point ∘ P.pin) := by
  rcases h with ⟨hv,hf,hab,hl,hi,ho,marks,back⟩
  obtain ⟨T,point,mem,vert⟩ := U.drawing.relabel _ _ hv hf hab
  let D : Traced G Q := {
    drawing := T, closed := U.closed ∘ renL w, inner := U.inner ∘ renL w
    incl := fun _ ↦ U.incl _
    onLine := fun u e hh ↦ point u ▸ U.onLine _ _ (hl u e hh)
    internal := fun u e hh ↦ point u ▸ U.internal _ _ (hi u e hh)
    trace := fun e z hz ↦ by change z ∈ U.inner (renL w (Q.origin e)); rw [← ho e]; exact U.trace _ z ((mem e z).mp hz)
    chord := fun e z hz ↦ vert ▸ U.chord _ z hz }
  refine ⟨D,vert,?_⟩; ext z; constructor
  · rintro ⟨i,rfl⟩; obtain ⟨j,hj⟩ := marks i
    exact ⟨j,(congrArg U.drawing.point hj).symm.trans (point _).symm⟩
  rintro ⟨j,rfl⟩; obtain ⟨i,hi⟩ := back j
  exact ⟨i,(point _).trans (congrArg U.drawing.point hi)⟩

end TracedDrawings

section TerminalAtlas

set_option Elab.async false

open SimpleGraph

private def Fresh {k} (P : Subgrid (k+1)) : Prop := ∀ i : Fin k, P.pin (Fin.last k) ≠ P.pin i.castSucc
private instance {k} (P : Subgrid (k+1)) : Decidable (Fresh P) := inferInstanceAs (Decidable (∀ _, _))

/-- Representatives of the marked subdivisions, up to permutations within
each part, interchange of the parts, and reordering the marks. The four
transition theorems check each available vertex and each edge interval as a
possible next place. They verify the concrete relabelling into the next atlas. -/
private def atlas0 (_ : Fin 1) : Subgrid 0 := initialGrid

private def atlas1 : Fin 2 → Subgrid 1 := ![
  (atlas0 0).insert 0,(atlas0 0).insert 6
]

private def relabel0 : Array ℕ := #[
  12367551633259927441250672703709650265898187239952,12366410392556336163227155053851864437049007550977,7690747229942870100875343586503323641959821881602,12162739161101651850490830486089142616397440943427,
  12162358747533788091149657936136547340114381047092,10603804359995966070365720780353700408417985823797,6277101747754232397095716875867194521866070323832651264528,6277101747668576623480500156725781813220623670482885100048,
  6277101746212428472021815931321765766248030563536860303888,6277101747753091156392125597843676872008284494983471575553,6277101747667435382776908878702264163362837841633705411073,6277101746211287231318224653298248116390244734687680614913,
  6277101743077427993778659535491865404659743699894285906178,6277101742991772220163442816350452696014297046544519741698,6277101741535624068704758590946436649041703939598494945538
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem transition0 (i : Fin 1) : ∀ a : Fin 15,
    let P := (atlas0 i).insert a
    let w := relabel0[15*i.val+a.val]!
    Fresh P → Renames P (atlas1 (Fin.ofNat 2 (w >>> 192))) w := by
  fin_cases i <;> decide +kernel

private def atlas2 : Fin 7 → Subgrid 2 := ![
  (atlas1 0).insert 1,(atlas1 0).insert 3,(atlas1 0).insert 6,(atlas1 0).insert 9,
  (atlas1 1).insert 7,(atlas1 1).insert 8,(atlas1 1).insert 11
]

private def relabel1 : Array ℕ := #[
  0,12367551633259927441250672703709650265898187239952,7693029711350052656922378886218895299658181259552,6277101747754232397095716864458339119812005710362221752848,
  6277101747668576623480500145316926411166559057012455588368,6277101746212428472021815919912910364193965950066430792208,12554203483140913160931506299074860937968425768296685777424,12554203483055257387316289579933448229322979114946919612944,
  12554203481599109235857605354529432182350386008000894816784,18831305218527593924767295722282527354070781212760720290320,18831305218441938151152079003141114645425334559410954125840,18831305216985789999693394777737098598452741452464929329680,
  18831305213853072002857420937954233536580026246520714309920,18831305213767416229242204218812820827934579593170948145440,18831305212311268077783519993408804780961986486224923349280,12554203483140913160931506299074860937968425768296685777424,
  12554203483055257387316289579933448229322979114946919612944,12554203483140913160931506299074860937968425768296685777424,18831305218526452684063704444259009704212995383911540601345,18831305213850789521450238381907198236864454588822354931970,
  12554203482936100688773230696906163318459874201988996597059,18831305218322401039041156360772657864464387206735496021300,18831305216763846651503334339988720708681540275039100798005,0,
  25108406953914274688603085348314289806689840896699146711568,31385508689300955452438874771521956222792196341163181224464,31385508687930463074595407265259352884465049887566922592784,31385508689096142980280599027376391379787987143480202822979,
  37662610424687636216274664194729622638894551785627215737360,37662610423317143838431196688467019300567405332030957105680,31385508684984665846750196569435810174876115338995124274499,37662610420013114294364789410401328821403796819387209756960,
  37662610418642621916521321904138725483076650365790951125280,25108406953914274688603085329299530803266399874248346972688
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem transition1 (i : Fin 2) : ∀ a : Fin 17,
    let P := (atlas1 i).insert a
    let w := relabel1[17*i.val+a.val]!
    Fresh P → Renames P (atlas2 (Fin.ofNat 7 (w >>> 192))) w := by
  fin_cases i <;> decide +kernel

private def atlas3 : Fin 22 → Subgrid 3 := ![
  (atlas2 0).insert 2,(atlas2 0).insert 3,(atlas2 0).insert 6,(atlas2 0).insert 12,
  (atlas2 1).insert 6,(atlas2 1).insert 7,(atlas2 1).insert 10,(atlas2 2).insert 7,
  (atlas2 2).insert 8,(atlas2 2).insert 10,(atlas2 2).insert 11,(atlas2 3).insert 10,
  (atlas2 3).insert 11,(atlas2 3).insert 13,(atlas2 3).insert 14,(atlas2 4).insert 8,
  (atlas2 4).insert 9,(atlas2 4).insert 12,(atlas2 5).insert 10,(atlas2 5).insert 11,
  (atlas2 5).insert 13,(atlas2 6).insert 16
]

private def relabel2 : Array ℕ := #[
  0,0,12367551633259927441250672703709650265898187239952,6277101747754232397095716864458339119812005710362221752848,
  6277101747668576623480500145316926411166559057012455588368,6277101746212428472021815919912910364193965950066430792208,12554203483140913160931506299074860937968425768296685777424,12554203483055257387316289579933448229322979114946919612944,
  12554203481599109235857605354529432182350386008000894816784,12554203483139771920227915021051343288110639939447506088449,12554203483054116146612698301909930579465193286097739923969,12554203481597967995154014076505914532492600179151715127809,
  18831305218527593924767295722282527354070781212760720290320,18831305218441938151152079003141114645425334559410954125840,18831305216985789999693394777737098598452741452464929329680,12554203483140913160931506299074860937968425768296685777424,
  12554203483055257387316289579933448229322979114946919612944,12554203481599109235857605354529432182350386008000894816784,12554203483139771920227915021051343288110639939447506088449,0,
  6277101747754232397095716864458339119812005710362221752848,6277101743079710475185842080130045302321250744122215772448,0,6277101747549419924937441273698496902191498060861475456323,
  6277101745991245950967483012255732296361246405448140129363,25108406953914274688603085145490193770173136657224754803216,31385508689300955452438874568697860186275492101688789316112,31385508687930463074595407062435256847948345648092530684432,
  31385508689096142980280598970332114369056495474283940742467,37662610424687636216274663991905526602377847546152823829008,37662610423317143838431196485642923264050701092556565197328,31385508684984665846750196455347256153874300602447217952067,
  37662610420013114294364789207577232784887092579912817848608,37662610418642621916521321701314629446559946126316559216928,25108406953914274688603085145490193770173136657224754803216,31385508689300955452438874568697860186275492101688789316112,
  31385508687930463074595407062435256847948345648092530684432,31385508689096142980280598970332114369056495474283940742467,0,12554203483140913160931506299074860937968425768296685777424,
  12554203478466391239021631514746567120477670802056679797024,25108406953914274688603085145490193770173136657224754803216,31385508689215299678823657849556447477630045448339023151632,31385508687759151527364973624152431430657452341392998355472,
  0,43939712160074316980110453617937289054996907230091250250256,50216813895460997743946243041144955471099262674555284763152,50216813894090505366102775534882352132772116220959026131472,
  56493915630847678507782032464352621887201618119019319276048,62771017366234359271617821887560288303303973563483353788944,62771017364863866893774354381297684964976827109887095157264,56493915626173156585872157680024328069710863152779313295648,
  62771017361559837349707947103231994485813218597243347808544,62771017360189344971864479596969391147486072143647089176864,43939712160074316980110453598922530051573466207640450511376,43939712160074316980110453617937289054996907230091250250256,
  50216813895460997743946243041144955471099262674555284763152,0,12554203483139771920227915021051343288110639939447506088449,18831305213853072002857420937954233536580026246520714309920,
  31385508689096142980280598970332114369056495474283940742467,37662610424601980442659447272764113893732400892803057664528,37662610423145832291200763047360097846759807785857032868368,0,
  56493915630847678507782032445337862883778177096568519537168,62771017366148703498002605149404116591235085887682787885584,62771017364692555346543920924000100544262492780736763089424,69048119101621040035453611310767954719406329007947388301840,
  75325220837007720799289400733975621135508684452411422814736,75325220835637228421445933227713017797181537998815164183056,81602322572394401563125190157183287551611039896875457327632,87879424307781082326960979580390953967713395341339491840528,
  87879424306410589949117512074128350629386248887743233208848,69048119101621040035453611291753195715982887985496588562960,56493915630847678507782032445337862883778177096568519537168,62771017366148703498002605149404116591235085887682787885584,
  43939712160074316980110453617937289054996907230091250250256,69048119101619898794750020032744437069548543179098208612865,69048119096944235632136553970392625602200002384009022943490,43939712159869504507952178015768591435488355663783309411651,
  69048119101415847149727471949258085229799935001921912374580,69048119099857292762189649928474148074017088070225517151285,0,0,
  94156526043167763090796772573302710626509745400554112430608,100433627778554443854632561996510377042612100845018146943504,100433627777183951476789094490247773704284954391421888311824,100433627778349631382474283798193250158050918254896864101699,
  106710729513941124618468351419718043458714456289482181456400,106710729512570632240624883913455440120387309835885922824720,100433627774238154248943882252961101117464215528038093423939,106710729509266602696558476635389749641223701323242175476000,
  106710729507896110318715009129127146302896554869645916844320,94156526043167763090796772231037048564887806996439717130768,94156526043167763090796772269066566571734689041341316608528,50216813895460997743946243041144955471099262674555284763152,
  75325220837006579558585809455952103485650898623562243125761,75325220832330916395972343393600292018302357828473057456386,56493915630642866035623756679642238514848806270415279293763,56493915630642485622055892901286306961472769971681419658548,
  81602322570630654289861228592350579838445157249247099290677,0,0,100433627778554443854632561692274232987837044485805351121424,
  100433627778468788081017344649881917220993100450791989395984,112987831249327805382304140842925709874816811733946215969296,119264932984714486146139930266133376290919167178410250482192,119264932984628830372524713527977204578850279502609684578832,
  125542034720101166909975719689341042707021522622874284995088,119264932980039964224230055481805082473428412212170244501792,119264932979954308450614838743648910761359524536369678598432,125542034715426644988065844905012748889530767656634279014688,
  100433627778554443854632561654244714980990162440903751643664,100433627778468788081017344630867158217569659428341189657104,62771017366234359271617821887560288303303973563483353788944,62771017366147562257299013871380598941377300058833608196609,
  87879424303104277923643922240015624850507068717401126482178,62771017366029546799459546163697140315440317141267205129539,62771017365772199065046032170872697252579736426798798345524,87879424304202193758881409581521216569694458666822685168453,
  0,0,106710729513941124618468351115481899403939399930269385634320,119264932984628830372524713204726301520651782120946089017872,
  125542034718730674532132251878842295313919319810065230541328,119264932984713344905436338341608052524664386586233879671297,106710729513854327604149542795066065987237670066406844219905,125542034717273385139969976052163858558890443492606430495233,
  125542034715784877304287039215625137107292185048190182098243,125542034711416052436343121507350771815368344713174657930548,131819136455487847673811509112548709123123878067338319507984,106710729513941124618468351077452381397092517885367786156560,
  106710729513854327604149542776051306983814229043956044481025
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem transition2 (i : Fin 7) : ∀ a : Fin 19,
    let P := (atlas2 i).insert a
    let w := relabel2[19*i.val+a.val]!
    Fresh P → Renames P (atlas3 (Fin.ofNat 22 (w >>> 192))) w := by
  fin_cases i <;> decide +kernel

private def atlas4 : Fin 64 → Subgrid 4 := ![
  (atlas3 0).insert 3,(atlas3 0).insert 6,(atlas3 1).insert 4,(atlas3 1).insert 6,
  (atlas3 1).insert 7,(atlas3 1).insert 12,(atlas3 1).insert 13,(atlas3 2).insert 7,
  (atlas3 2).insert 8,(atlas3 2).insert 10,(atlas3 2).insert 11,(atlas3 2).insert 13,
  (atlas3 2).insert 14,(atlas3 3).insert 13,(atlas3 3).insert 14,(atlas3 4).insert 7,
  (atlas3 4).insert 8,(atlas3 4).insert 11,(atlas3 5).insert 8,(atlas3 5).insert 9,
  (atlas3 5).insert 10,(atlas3 5).insert 11,(atlas3 5).insert 12,(atlas3 6).insert 11,
  (atlas3 6).insert 12,(atlas3 6).insert 15,(atlas3 7).insert 8,(atlas3 7).insert 9,
  (atlas3 7).insert 11,(atlas3 7).insert 12,(atlas3 8).insert 10,(atlas3 8).insert 11,
  (atlas3 8).insert 13,(atlas3 9).insert 11,(atlas3 9).insert 12,(atlas3 9).insert 14,
  (atlas3 9).insert 15,(atlas3 10).insert 12,(atlas3 10).insert 13,(atlas3 10).insert 15,
  (atlas3 10).insert 16,(atlas3 11).insert 11,(atlas3 11).insert 12,(atlas3 11).insert 14,
  (atlas3 11).insert 15,(atlas3 12).insert 13,(atlas3 12).insert 14,(atlas3 12).insert 16,
  (atlas3 15).insert 9,(atlas3 15).insert 10,(atlas3 15).insert 13,(atlas3 16).insert 10,
  (atlas3 16).insert 11,(atlas3 16).insert 12,(atlas3 16).insert 13,(atlas3 16).insert 14,
  (atlas3 17).insert 13,(atlas3 17).insert 14,(atlas3 17).insert 17,(atlas3 18).insert 12,
  (atlas3 19).insert 13,(atlas3 19).insert 14,(atlas3 19).insert 17,(atlas3 20).insert 17
]

private def relabel3 : Array ℕ := #[
  0,0,0,12367551633259927441250672703709650265898187239952,
  12281895859644710722109259995064203612548421075472,10825747708186026496705243948091610505602396279312,6277101747754232397095716875867194521866070323832651264528,6277101747668576623480500156725781813220623670482885100048,
  6277101746212428472021815931321765766248030563536860303888,6277101747753091156392125597843676872008284494983471575553,6277101747667435382776908878702264163362837841633705411073,6277101746211287231318224653298248116390244734687680614913,
  6277101743077427993778659535491865404659743699894285906178,6277101742991772220163442816350452696014297046544519741698,6277101741535624068704758590946436649041703939598494945538,6277101747754232397095716875867194521866070323832651264528,
  6277101747668576623480500156725781813220623670482885100048,6277101746212428472021815931321765766248030563536860303888,6277101747753091156392125597843676872008284494983471575553,6277101747667435382776908878702264163362837841633705411073,
  6277101746211287231318224653298248116390244734687680614913,0,0,12367551633259927441250672703709650265898187239952,
  0,12554203483140913160931506287666005535914361154826256265744,12554203481770420783088038781403402197587214701229997634064,18831305218527593924767295722282527354070781212760720290320,
  25108406953914274688603085145490193770173136657224754803216,25108406952543782310759617639227590431845990203628496171536,18831305218526452684063704444259009704212995383911540601345,25108406953913133447899493867466676120315350828375575114241,
  25108406952542641070056026361204072781988204374779316482561,31385508689300955452438874568697860186275492101688789316112,37662610424687636216274663991905526602377847546152823829008,37662610423317143838431196485642923264050701092556565197328,
  18831305218527593924767295722282527354070781212760720290320,25108406953914274688603085145490193770173136657224754803216,25108406952543782310759617639227590431845990203628496171536,18831305218526452684063704444259009704212995383911540601345,
  25108406953913133447899493867466676120315350828375575114241,25108406952542641070056026361204072781988204374779316482561,0,0,
  6277101747754232397095716875867194521866070323832651264528,18831305218527593924767295722282527354070781212760720290320,25108406953828618914987868426348781061527690003874988638736,25108406952372470763529184200944765014555096896928963842576,
  0,43939712160074316980110453617937289054996907230091250250256,50216813895460997743946243041144955471099262674555284763152,50216813894090505366102775534882352132772116220959026131472,
  56493915630847678507782032464352621887201618119019319276048,62771017366234359271617821887560288303303973563483353788944,62771017364863866893774354381297684964976827109887095157264,69048119101621040035453611310767954719406329007947388301840,
  75325220837007720799289400733975621135508684452411422814736,75325220835637228421445933227713017797181537998815164183056,43939712160074316980110453598922530051573466207640450511376,43939712160074316980110453617937289054996907230091250250256,
  50216813895460997743946243041144955471099262674555284763152,50216813894090505366102775534882352132772116220959026131472,56493915630847678507782032464352621887201618119019319276048,0,
  0,6277101743077427993778659535491865404659743699894285906178,31385508689300955452438874568697860186275492101688789316112,37662610424601980442659447272764113893732400892803057664528,
  37662610423145832291200763047360097846759807785857032868368,0,69048119101621040035453611291753195715982887985496588562960,75325220836922065025674183995819449423439796776610856911376,
  75325220835465916874215499770415433376467203669664832115216,69048119101619898794750020013729678066125102156647408873985,75325220836920923784970592717795931773582010947761677222401,75325220835464775633511908492391915726609417840815652426241,
  81602322572394401563125190157183287551611039896875457327632,87879424307781082326960979580390953967713395341339491840528,87879424306410589949117512074128350629386248887743233208848,81602322572394401563125190138168528548187598874424657588752,
  69048119101621040035453611291753195715982887985496588562960,75325220836922065025674183995819449423439796776610856911376,75325220835465916874215499770415433376467203669664832115216,69048119101619898794750020013729678066125102156647408873985,
  0,18831305218527593924767295722282527354070781212760720290320,18831305213853072002857420937954233536580026246520714309920,0,
  18831305218322781452609020120113829734562229646453031109955,18831305216764607478639061858671065128731977991039695782995,0,94156526043167763090796769003598620383815750785803526353424,
  100433627778554443854632558426806286799918106230267560866320,100433627777183951476789090920543683461590959776671302234640,100433627778349631382474282682660721956913897032584582464835,106710729513941124618468347850013953216020461674731595379216,
  106710729512570632240624880343751349877693315221135336747536,100433627774238154248943880224720140752002025228099503916355,106710729509266602696558473065685659398529706708491589398816,106710729507896110318715005559423056060202560254895330767136,
  94156526043167763090796768984583861380392309763352726614544,94156526043167763090796769003598620383815750785803526353424,100433627778554443854632558426806286799918106230267560866320,100433627777183951476789090920543683461590959776671302234640,
  100433627778349631382474282682660721956913897032584582464835,0,25108406953914274688603085145490193770173136657224754803216,25108406949239752766693210361161899952682381690984748822816,
  0,18831305218322401039041156362040307784819417027592964867380,31385508687537969006310640706356524441077468345350880298067,0,
  100433627778554443854632558407791527796494665207816761127440,112987831249327805382304137273221619632122817119195629892112,119264932984714486146139926696429286048225172563659664405008,125542034720101166909975716119636952464327528008123698917904,
  131819136455487847673811505542844618880429883452587733430800,138096238190874528437647294966052285296532238897051767943696,125542034715426644988065841335308658646836773041883692937504,131819136450813325751901630758516325062939128486347727450400,
  138096238186200006515737420181723991479041483930811761963296,112987831249327805382304137254206860628699376096744830153232,100433627778554443854632558407791527796494665207816761127440,112987831249327805382304137273221619632122817119195629892112,
  119264932984714486146139926696429286048225172563659664405008,125542034720101166909975716119636952464327528008123698917904,0,25108406953913133447899493867466676120315350828375575114241,
  37662610420013114294364789207577232784887092579912817848608,0,25108406953709081802876945789050926002934626249854196712756,37662610422924649770146430133389425578571648839253208663123,
  0,106710729513941124618468347830999194212597020652280795640336,131819136455487847673811505523829859877006442430136933691920,138096238189504036059803827440774922954781651421004709573136,
  131819136455283035201653229822784421486225110259824351839555,144373339926261209201483084389259951712634594341515802456592,150650441661647889965318873812467618128736949785979836969488,138096238186558238831958616731007320356581741929639766525251,
  150650441661443077493160598154522358172088723432500080215363,156927543397034570729154663235675284544839305230443871482384,144373339926261209201483084370245192709211153319065002717712,106710729513941124618468347830999194212597020652280795640336,
  131819136455487847673811505523829859877006442430136933691920,138096238189504036059803827440774922954781651421004709573136,131819136455283035201653229822784421486225110259824351839555,0,
  43939712160074316980110453617937289054996907230091250250256,43939712155399795058200578833608995237506152263851244269856,94156526043167763090796769003598620383815750785803526353424,112987831249242149608688920554080206923477370465845863727632,
  112987831247786001457230236328676190876504777358899838931472,0,0,163204645132421251492990456228587041203635655289658492072464,
  169481746867807932256826245651794707619738010734122526585360,169481746866437439878982778145532104281410864280526267953680,175758848603194613020662035075002374035840366178586561098256,182035950338581293784497824498210040451942721623050595611152,
  182035950337210801406654356991947437113615575169454336979472,175758848598520091098752160290674080218349611212346555117856,182035950333906771862587949713881746634451966656810589630752,182035950332536279484744482207619143296124820203214330999072,
  163204645132421251492990455886321379142013716885544096772624,163204645132421251492990455924350897148860598930445696250384,163204645132421251492990456228587041203635655289658492072464,169481746867807932256826245651794707619738010734122526585360,
  0,50216813895460997743946243041144955471099262674555284763152,50216813890786475822036368256816661653608507708315278782752,100433627778554443854632558426806286799918106230267560866320,
  100433627778468788081017341688650115087849218554466994962960,119264932983172682221066025751883857292607132803363873444368,0,0,
  169481746867807932256826245347558563564962954374909730763280,169481746867722276483211028305166247798119010339896369037840,188313052073967974548333613921417706868045077067514630124048,194590153809354655312169403344625373284147432511978664636944,
  194590153809268999538554186606469201572078544836178098733584,200867255544741336076005192767833039700249787956442699149840,194590153804680133390259528560297079466656677545738658656544,194590153804594477616644311822140907754587789869938092753184,
  200867255540066814154095317983504745882759032990202693169440,169481746867807932256826245309529045558116072330008131285520,169481746867722276483211028286151488794695569317445569298960,169481746867807932256826245347558563564962954374909730763280,
  169481746867722276483211028305166247798119010339896369037840,0,56493915630847678507782032464352621887201618119019319276048,69048119096946518113543736526439660901915574041707382321440,
  100433627778349631382474282682660721956913897032584582464835,131819136455402191900196288823703206171784436799237967266320,131819136453946043748737604598299190124811843692291942470160,0,
  0,175758848603194613020662034770766229981065309819373765276176,194590153809354655312169403040389229229372376152765868814864,194590153807984162934325935534126625891045229699169610183184,
  207144357280128016839840982191040706116352143400906733662736,213421459015514697603676771614248372532454498845370768175632,213421459014144205225833304107985769194127352391774509543952,219698560750901378367512561037456038948556854289834802688528,
  225975662486288059131348350460663705364659209734298837201424,225975662484917566753504882954401102026332063280702578569744,175758848603194613020662034732736711974218427774472165798416,207144357280128016839840981886804562061577087041693937840656,
  175758848603194613020662034770766229981065309819373765276176,194590153809354655312169403040389229229372376152765868814864,0,62771017366234359271617821887560288303303973563483353788944,
  75325220832333198877379525949647327318017929486171416834336,106710729513941124618468347850013953216020461674731595379216,125542034720015511136360499400495539755682081354773932753424,138096238189332724512573394021506856540914199136755976983056,
  0,0,182035950338581293784497824193973896397167665263837799789072,194590153809268999538554186283218298513880047454514503172624,
  200867255543370843698161724957334292307147585143633644696080,213421459015514697603676771310012228477679442486157972353552,232252764221674739895184139883871371780761565178762871714320,238529865957061420659019929307079038196863920623226906227216,
  225975662481613537209438475372099267492393398408846035398944,244806967692448101422855718730286704612966276067690940740112,251084069427834782186691508153494371029068631512154975253008,182035950338581293784497824155944378390320783218936200311312,
  232252764221674739895184139579635227725986508819550075892240,182035950338581293784497824193973896397167665263837799789072,194590153809268999538554186283218298513880047454514503172624,0,
  43939712160073175739406862339913771405139121401242070561281,81602322567719879641215315372854993734120284930635451347232,112987831249122992910145861674855873814903820491790529660227,144373339926175553427867867670118539003989147688166036292112,
  144373339924719405276409183444714522957016554581220011495952,0,0,207144357280128016839840981848775044054730204996792338362896,
  232252764221589084121568922822464297010494180121298710250000,232252764220132935970110238597060280963521587014352685453840,257361171163221462950527297576702037445170986956619009765904,263638272898608143714363086999909703861273342401083044278800,
  263638272897237651336519619493647100522946195947486785647120,269915374633994824478198876423117370277375697845547078791696,276192476369381505242034665846325036693478053290011113304592,276192476368011012864191198340062433355150906836414854672912,
  257361171163221462950527297234436375383549048552504614466064,257361171163221462950527297272465893390395930597406213943824,207144357280128016839840981848775044054730204996792338362896,232252764221589084121568922822464297010494180121298710250000,
  0,50216813895459856503242651763121437821241476845706105074177,87879424303106560405051104796062660150222640375099485860128,131819136455283035201653229822784422694855781969274425378115,
  131819136455282654788085366044428491141479745670540565742900,150650441660106086040244972867922189373118910025684046008848,0,0,
  213421459015514697603676771271982710470832560441256372875792,213421459015429041830061554248605153707412057428693810889232,238529865955519616733946028020267947379623942458816719966736,263638272898608143714363086695673559806498286041870248456720,
  263638272898522487940747869653281244039654342006856886731280,282469578104768186005870455269532703109580408734475147817488,288746679840154866769706244692740369525682764178939182330384,288746679840069210996091027954584197813613876503138616427024,
  295023781575541547533542034115948035941785119623403216843280,263638272898608143714363086657644041799651403996968648978960,263638272898522487940747869634266485036230900984406086992400,213421459015514697603676771271982710470832560441256372875792,
  213421459015429041830061554248605153707412057428693810889232,0,69048119101619898794750020032744437069548543179098208612865,69048119096944235632136553951377866598776561361558223204610,
  119264932984509673673981651016933901835288960171944391542083,150650441661442697079592734373631145969995161779469035832628,150650441659884142692054912352847208814212314847772640609333,0,
  0,219698560750901378367512560695190376886934915885720407388688,244806967692362445649240501668879629842698891010226779275792,244806967690906297497781817443475613795726297903280754479632,
  269915374633994824478198876118881226222600641486334282969616,288746679840154866769706244388504225470907707819726386508304,288746679838784374391862776882241622132580561366130127876624,269915374629320302556289001011302029346911389138430681428256,
  288746679835480344847796369280925028595218455471822784966944,288746679834109852469952901774662425256891309018226526335264,269915374633994824478198876080851708215753759441432683491856,269915374629320302556289000992287270343487948115979881689376,
  219698560750901378367512560695190376886934915885720407388688,244806967692362445649240501668879629842698891010226779275792,0,75325220837006579558585809455952103485650898623562243125761,
  75325220832245260622357126655444120306233470152672491553026,138096238190669715965489019306839368696797572500005551408451,138096238186557858418390752952651408145723671559793601021236,156927543395492766804080762291129855789221265470148080521744,
  0,0,225975662486288059131348350118398043303037271330184441901584,225975662481527881435823258310692192722126013351381873934624,
  251084069426292978261617606866683280211828653347744788992528,276192476369381505242034665542088892638702996930798317482512,288746679840069210996091027631333294755415379121475020866064,295023781574171055155698566305449288548682916810594162389520,
  288746679835480344847796369261910269591795014449371985228064,276192476364621327546509573715368283054368297929544949776672,295023781568040385082330006972466075626021071355744536052000,276192476369381505242034665504059374631856114885896718004752,
  276192476364621327546509573696353524050944856907094150037792,225975662486288059131348350118398043303037271330184441901584,225975662481527881435823258310692192722126013351381873934624,163204645132421251492990456228587041203635655289658492072464,
  257361171163220321709823706298678519795313201127769830076929,257361171158544658547210240236326708327964660332680644407554,163204645132216439020832180322182199529352047364133477221699,257361171163016270064801157910956023900789536591376459826484,
  257361171161457715677263335890172086745006689659680064603189,0,0,0,
  301300883310928228297377885846718004775819017434441677287952,307577985046314909061213675269925671191921372878905711800848,307577985044944416683370207763663067853594226425309453169168,307577985046110096589055352632849102706845439325527909401923,
  313855086781701589825049464693133337608023728323369746313744,313855086780331097447205997186870734269696581869773487682064,307577985041998619455524965690951868295461441840690064655683,313855086777027067903139589908805043790532973357129740333344,
  313855086775656575525296122402542440452205826903533481701664,301300883310928228297377880313423134779597679901258953273872,301300883310928228297377880370467411789868002968611352490512,301300883310928228297377880978939699899418115687036944134672,
  169481746867807932256826245651794707619738010734122526585360,263638272898607002473659495721886186211415556572233864589825,263638272893931339311046029659534374744067015777144678920450,175758848602989800548503756227648140587643184039861648688451,
  207144357279922823954114842303455837532215015214478218298676,269915374632231077204934911795641121897817402526952249689141,0,0,
  0,307577985046314909061213670402147366315520471131500978647568,320132188517088270588885254116341004024126083767833780826640,326409290252474951352721043539548670440228439212297815339536,
  332686391987861632116556832962756336856330794656761849852432,338963493723248312880392622385964003272433150101225884365328,345240595458634993644228411809171669688535505545689918878224,332686391983187110194646958178428043038840039690521843872032,
  338963493718573790958482747601635709454942395134985878384928,345240595453960471722318537024843375871044750579449912897824,307577985046314909061213669736630801195700035345722987786768,307577985046314909061213669793675078205970358413075387003408,
  320132188517088270588885249248562699147725182020429047673360,182035950338581293784497824498210040451942721623050595611152,232252764221587942880865331544440779360636394292449530561025,276192476364704700838717608505949707576271726666072747946242,
  182035950338376481312339546624411475685927819877054733681987,232252764221212579688612349842665227071629048002987700524340,276192476367617757968770702192436016760201715517894273598517,0,
  0,0,313855086781701589825049459825355032731622826575965013160464,338963493723248312880392617518185698396032248353821151212048,
  345240595457264501266384939435130761473807457344688927093264,338963493723043500408234302649272016572026824474653119022403,351517697194021674408064201232379336104637860990153953391120,357794798929408355171899990655587002520740216434617987904016,
  345240595454318704038539690527247660884753536728321727006019,357794798929203542699741686820304241794652741206474456368451,364071900664795035935735780078794668936842571879082022416912,313855086781701589825049459159838467611802390790187022299664,
  313855086781701589825049459216882744622072713857539421516304,351517697194021674408064196364601031228236959242749220237840,188313052073967974548333613921417706868045077067514630124048,282469578104767044765166863991509185459722622905625968128513,
  282469578100091381602553397929157373992374082110536782459138,219698560750696565895354282332081458015451893498445100549443,219698560750696185481786418553725526462075857199711240914228,219698560749137631094248596209690686248094512886351250129973,
  0,0,0,326409290252474951352721038063298077454277424746467490542096,
  326409290252389295579105821020905761687433480711454128816656,326409290250933147427647131604472537705861488475439775306256,370349002400181716699571569502002335352944927323546056929808,370349002400096060925956352763846163640876039647745491026448,
  370349002398639912774497668215191244535704949159135870669328,370349002395507194777661694717674041535454172357306050949408,370349002395421539004046477979517869823385284681505485046048,370349002393965390852587793430862950718214194192895864688928,
  326409290252474951352721038006253800444007101679115091325456,326409290252389295579105820982876243680586598666552529338896,326409290250933147427647131585457778702438047452988975567376,194590153809354655312169403344625373284147432511978664636944,
  213421459015513556362973179993959192820974774612407193186817,288746679835478062366389187352365040408476437555000816972034,194590153809149842840011124355294272537191876921139717539139,213421459015309504717950629455033638010718393349818101597492,
  288746679838391119496442279923286954106959511464674492220469,0,0,0,
  332686391987861632116556827486505743870379780190931525054992,338963493723162657106777399867321094519638191600382197842448,370349002400181716699571564634224030476544025576141323776528,338963493722786533087388635985769315292148640111134989358403,
  376626104135568397463407358925210001769047282768010091442704,382903205870955078227243148348417668185149638212474125955600,370349002399976904227413235019998559043353290710116613555523,382903205866638408207986556108164748157839042481149644506420,
  389180307606341758991078937771625334601251993656938160468496,332686391987861632116556827429461466860109457123579125838352,338963493723162657106777399829291576512791309555480598364688,338963493722786533087388635965486905688515416431261699282243,
  200867255544741336076005192767833039700249787956442699149840,238529865955518475493242436742244429729766156629967540277761,295023781570864743130224976775572706824578792999464851484930,225975662486083246659190072728871710602688886313356252742979,
  225975662486082866245622208950515779049312850014622393107764,244806967690427386828746103748941856263834427259138577798197,0,0,
  0,345240595458634993644228406332921076702584491079859594080784,345240595458549337870613189290528760935740547044846232355344,370349002398639912774497663024162036601105550030067541955088,
  382903205870955078227243143480639363308748736465069392802320,382903205870869422453627926742483191596679848789268826898960,357794798927865410006122487442487352136515479868910768181761,389180307601667237069169058119518735907360336943293421334816,
  389180307601581581295553841381362564195291449267492855431456,395457409341728439754914727194833001017354349101402194981392,345240595458634993644228406275876799692314168012507194864144,345240595458549337870613189252499242928893664999944632877584,
  357794798927865410006122487423472593133092038846459968442881,251084069427834782186691508153494371029068631512154975253008,251084069427747985172372700137314681667141958007505229660673,251084069421616173858300549526307951094622326723806423634178,
  251084069421960318607032869459375776574321005469103291499603,251084069416033319765118993469613863532313842470486779499348,251084069415775972030705479476789420469453261756018372715333,0,
  0,0,364071900664795035935735774602544075950891557413251697619472,389180307606256103217463715519189051896385209470405670289936,
  389180307600125433144095151641678437155520959649814906360096,389180307606340617750375340656070802900397813935693460943361,364071900664708238921416966282128242534189827549389156205057,389180307594079277603638212901049573418669314294511933083681,
  389180307600294462209918401915441939163546168580390487666946,389180307594163792136549838037931324422681918759799723737106,364071900658576427607344810803343207085269294518285617025282,364071900664795035935735774545499798940621234345899298402832,
  364071900664708238921416966244098724527342945504487556727297,364071900658576427607344810784328448081845853495834817286402
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem transition3 (i : Fin 22) : ∀ a : Fin 21,
    let P := (atlas3 i).insert a
    let w := relabel3[21*i.val+a.val]!
    Fresh P → Renames P (atlas4 (Fin.ofNat 64 (w >>> 192))) w := by
  fin_cases i <;> decide +kernel

end TerminalAtlas

section TerminalCertificates

set_option Elab.async false
set_option maxRecDepth 16000

open GroupOptimization.Polyhedra (Digraph)

/-- A word below 2^320 selects a marked internal vertex and a row of
continuations. Each larger word gives a connected partition and its
crossing edges for a graft obstruction. -/
private def terminalRoots : Array ℕ := #[
  4271974071841820293087858505686056153723679463180124084894698992070989729344557508365593682903604,4271974071841820293087858505686056153737802942084744116613330847501202763696660711922698040902196,4271974071841820293089726063033526905960047763485782396231231221525249394080697900891556608483892,
  3,4271974071841820413578395162531680202899575209563981526473141345717065603529071607400164099174720,4271974071841820231833848599686983109808018657308429922151314556396685096909724121352045908263220,
  4271974071841820472746357646182441225865776962913348689609677438767218156338598569019986194477376,6,4271974071841820359908761801035623624074423945380050148836664395707250315813276032689783110177088,
  10,4271974071841820359735073667179649331441224879229166686941635326591848430982964493995040112251200,4271974071841820231833850366534047888206471719510550696788462239310795006885507812998221707411764,
  4271974071841820359733280317408899270844825465074365280090849175100510674019749311860327557632320,4271974071841820231833850366534047888206471719510550696788462239310795006885507812998221707411764,4271974071841820472745059013589829113383533239250302644500544238427533130294201872905805308625216,
  14,18,22,
  26,4271974071841820359899773850017095982989975956212201274044228486607360579121165826451127166648592,4271974071841820290945881539502184376834952443433875850729907777487792363758092343905264155689748,
  4271974071841820289152913407718116413323095472439974027564430358680764255035155733514574852272148,4271974071841820359610307761700323721505538040498564322428777743499827744292559440325225056649488,4271974071841820289152913407718116413323095472439974027564430358680764255035155733514574852272148,
  4271974071841820241328849388864724929302067904022316124014976939947876214858460897638801854234884,4271974071841820350636869624962772285798643381975740692767201439096015417204036110425448910962704,30,
  33,37,41,
  4271974071841820717523641459468165548688963297719683958418812009617221698991410602855782228758800,4271974071841820717523643226315230327073150493857715332062457919353747834216988822219591069536512,4271974071841820717176281093379799967877069472799203795795242101660765457762033546332124846559504,
  45,4271974071841820717523758071374440922054573408195263621765986705807044749449266726622675089821952,4271974071841820229981574479326563897903340494726709341193138309906232816485980001768610357903636,
  4271974071841820717292186260829261979898023565384226009422123288027573793564290438697994188493056,4271974071841820289152971713671254100508129419962560856114489516047006255974415734826805415129876,4271974071841820706060749378552101381901170304158756004747306814080490037306493647941070124749072,
  4271974071841820706176541467789417577324888408739367037930979200060737031027578630904712881246480,4271974071841820706234437512408075675036526781671787866527211791078950883365680023952939819208976,49,
  4271974071841820289151332079595139759348118708519723027846925703107646720715989372647695184822292,4271974071841820229981574479326563897903340494726709341193138309906232816485980001768610357903636,4271974071841820230271047635031595272925097020497219440448902516967357382930051960937426666455060,
  4271974071841820182063143158743358914873669719627513104218429675324272390227551154700726292254980,4271974071841820289153196103248480964457457065594034547779074263290165122749263624003910221443092,4271974071841820350711105471236500881790415208270377480501364414591086712012484120287121087922192,
  53,56,60,
  64,4271974071841820719452303445827213428712817516770641923599861459352229902507872677609474677084432,4271974071841820166835140620267047636563035142727997519422824711531512499881735291391716631773201,
  4271974071841820166893036664885705734274820635232341473349459703864332781901464083395673196593169,4271974071841820167356192653905517067278792759772134148277396366572381219438616772631685135073281,4271974071841820166950690651456489416697830640276105624582988986025927023114838631065688156078113,
  4271974071841820185882531158133597976960319105035410393386473481640889876177660117891329779892225,4271974071841820185882536458674792312113307854927912622142020964092580503034534482709933657751553,4271974071841820717581539270933888427999253433595809213064564665757650935951661825636190415556864,
  4271974071841820229883933209985716044697436479958563345528331361972799619366389783700415720718353,4271974071841820167354326863405111098233443836104163314331335096461329101233649365329820670492673,4271974071841820167354332163946305433386432585996665543086882578913019728090523730148424548352001,
  4271974071841820245168142687286757277280203442382767814075334667426330761971028242377263947972609
]

private def terminalRows0 : Array ℕ := #[
  0x200000000000002430169000000000028107000000000000010110000000013260000000030112134200000000000002530169000000000020107000000000000010110000000013260000000030112134200000000000006a590c000000000000004101c00000000000011020000013670000000001200304020000000000000455986900000000005000101c00000000001001020000001653000000001214043420000000000000245986900000000005004002000000000001010020000001643000000001241043400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000455986900000000005000101c000000000010010200000016530000000012140434200000000000002459869000000000050040020000000000010100200000016430000000012410434300000029230880742c85000000000030000000000000000010000000034560210000000013456102200000000000002430169000000000028107000000000000010110000000013260000000030112134200000000000002530169000000000020107000000000000010110000000013260000000030112134200000000000006a590c000000000000004101c00000000000011020000013670000000001200304020000000000000455986900000000005000101c00000000001001020000001653000000001214043420000000000000245986900000000005004002000000000001010020000001643000000001241043400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000455186900000000000000101c000000000000010200000016530000000002140434200000000000004530149000000000000104000000000000000110000000013260000000000132134000000000000000000000000000000000000000000000000000000000000000000000000000000000300000019230880742885000000000000000000000000000000000000034560210000000003456102200000000000002430149000000000000107000000000000000110000000013260000000000112134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3b00000000000000000000000000000000000000000000000000000000000000000000000000000003700000000000000000000000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000000000000000000000000000000000000000000000000000000000000000000000002700000000000000000000000000000000000000000000000000000000000000000000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000245006b000000000c00107300000000000100111000000017260000000020111134200000000000002950983000000000b000a7300000000000200111000000067210000000023011104200000000000004950583000000000b0010430000000000020011100000006721000000002310110400000000000000000000000000000000000000000000000000000000000000000000000000000000030000002d830880742485000000000a0000030000000000010000100007456021000000066345110200000000000000000000000000000000000000000000000000000000000000000000000000000000030000001923088075b085000000000850000000000000000110000000034560210000000163456102300000019230880b4308500000000075000000000000000011000000003456021000000016345610230000002d23088074308500000000065000000000000000011000000003456021000000016345610220000000000000295098300000000050016730000000000010021100000006721000000002301110420000000000000295158300000000040004730000000000010011100000006721000000002341110420000000000000245006b000000000c00107300000000000100111000000017260000000020111134200000000000002950983000000000b000a7300000000000200111000000067210000000023011104200000000000004950583000000000b001043000000000002001110000000672100000000231011040000000000000000000000000000000000000000000000000000000000000000000000000000000003000000296308807424850000000000000003000000000000000010000745602100000000634511020000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000029509630000000000000a7300000000000000111000000067210000000023011104200000000000004950563000000000000104300000000000000111000000067210000000023101104000000000000000000000000000000000000000000000000000000000000000000000000000000000300000019230880742c85000000000050000000000000000010000000034560210000000063456102200000000000002951563000000000000047300000000000000111000000067210000000023411104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7700000000000000000000000000000000000000000000000000000000000000000000000000000007300000000000000000000000000000000000000000000000000000000000000000000000000000006f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b00000000000000000000000000000000000000000000000000000000000000000000000000000006700000000000000000000000000000000000000000000000000000000000000000000000000000006300000000000000000000000000000000000000000000000000000000000000000000000000000005f00000000000000000000000000000000000000000000000000000000000000000000000000000005b00000000000000000000000000000000000000000000000000000000000000000000000000000005700000000000000000000000000000000000000000000000000000000000000000000000000000005300000000000000000000000000000000000000000000000000000000000000000000000000000004f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b00000000000000000000000000000000000000000000000000000000000000000000000000000004700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004300000000000000000000000000000000000000000000000000000000000000000000000000000003f000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000016c51801000000000300044020000000000100110200000367100000000123014010300000008011992543087000000000b50000000000000000110000000001263540000000103102456200000000000002c5892a0000000000000a4198000000000000111200000067810000000123000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000016c508010000000000000a419800000000000011120000016780000000012344444000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000cc50c01000000000800047000a00000000100110020000367200000000123014100200000000000006c51801000000000b00044020000000000200110200000367100000000123014010200000000000016c50c01000000000600047000a00000000100110020000367200000000123014100200000000000006c51801000000000500044020000000000100110200000367100000000123014010200000000000006c5180100000000040004b020000000000100120200000367100000000123014010200000000000016c51801000000000300044020000000000100110200000367100000000123014010300000008011992543087000000000b50000000000000000110000000001263540000000103102456200000000000002c5892a0000000000000a419800000000000011120000006781000000012300000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000435012b0000000000000a401c000000000000110200000037160000000020113114000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008011992542c87000000000050000000000000000010000000001263540000000003102456200000000000006b5180100000000000004402000000000000011020000036710000000002301401000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000cb50c01000000000000047000a00000000000110020000367200000000023014100200000000000006b51801000000000000044020000000000000110200000367100000000023014010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000016c2180a00000000030004101c000000000100110200000367100000000123004010200000000000006c2180a000000000b000a101c00000000020011020000036710000000012310401020000000000000cc50c04000000000b00047000a0000000020011002000036720000000012301410000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000cc50c04000000000b00047000a0000000020011002000036720000000012301410000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000cc50c04000000000800047000a00000000100110020000367200000000123014100200000000000002c50924000000000b000a0198000000000100101200000067410000000123010004200000000000016c50c04000000000600047000a00000000100110020000367200000000123014100200000000000006c2180a00000000050004101c000000000100110200000367100000000123004010200000000000006c5980a00000000040004101c000000000100110200000367100000000123004010200000000000016c2180a00000000030004101c000000000100110200000367100000000123004010200000000000006c2180a000000000b000a101c00000000020011020000036710000000012310401020000000000000cc50c04000000000b00047000a0000000020011002000036720000000012301410000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000232012b0000000000000a7020000000000000130200000037160000000020113114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006b2180a0000000000000a101c00000000000011020000036710000000002310401020000000000000cb50c04000000000000047000a0000000000011002000036720000000002301410000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000cb50c04000000000000047000a00000000000110020000367200000000023014100200000000000006b2180a0000000000000a101c000000000000110200000367100000000023104010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xb30000000000000000000000000000000000000000000000000000000000000000000000000000000af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a70000000000000000000000000000000000000000000000000000000000000000000000000000000a300000000000000000000000000000000000000000000000000000000000000000000000000000009f00000000000000000000000000000000000000000000000000000000000000000000000000000009b00000000000000000000000000000000000000000000000000000000000000000000000000000009700000000000000000000000000000000000000000000000000000000000000000000000000000009300000000000000000000000000000000000000000000000000000000000000000000000000000008f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008300000000000000000000000000000000000000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000000000000000000000000000000000007b000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xe70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e30000000000000000000000000000000000000000000000000000000000000000000000000000000df0000000000000000000000000000000000000000000000000000000000000000000000000000000db0000000000000000000000000000000000000000000000000000000000000000000000000000000d70000000000000000000000000000000000000000000000000000000000000000000000000000000d30000000000000000000000000000000000000000000000000000000000000000000000000000000cf0000000000000000000000000000000000000000000000000000000000000000000000000000000cb0000000000000000000000000000000000000000000000000000000000000000000000000000000c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c30000000000000000000000000000000000000000000000000000000000000000000000000000000bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb0000000000000000000000000000000000000000000000000000000000000000000000000000000b7000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x12200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a00000000000000000000000000000000000000000000000000000000000000000000000000000011600000000000000000000000000000000000000000000000000000000000000000000000000000011200000000000000000000000000000000000000000000000000000000000000000000000000000010e00000000000000000000000000000000000000000000000000000000000000000000000000000010a0000000000000000000000000000000000000000000000000000000000000000000000000000001060000000000000000000000000000000000000000000000000000000000000000000000000000001020000000000000000000000000000000000000000000000000000000000000000000000000000000fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f60000000000000000000000000000000000000000000000000000000000000000000000000000000f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee0000000000000000000000000000000000000000000000000000000000000000000000000000000ea000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x15e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015600000000000000000000000000000000000000000000000000000000000000000000000000000015200000000000000000000000000000000000000000000000000000000000000000000000000000014e00000000000000000000000000000000000000000000000000000000000000000000000000000014a00000000000000000000000000000000000000000000000000000000000000000000000000000014600000000000000000000000000000000000000000000000000000000000000000000000000000014200000000000000000000000000000000000000000000000000000000000000000000000000000013e00000000000000000000000000000000000000000000000000000000000000000000000000000013a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013200000000000000000000000000000000000000000000000000000000000000000000000000000012e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a000000000000000000000000000000000000000000000000000000000000000000000000000000126000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x19a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019200000000000000000000000000000000000000000000000000000000000000000000000000000018e00000000000000000000000000000000000000000000000000000000000000000000000000000018a00000000000000000000000000000000000000000000000000000000000000000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000018200000000000000000000000000000000000000000000000000000000000000000000000000000017e00000000000000000000000000000000000000000000000000000000000000000000000000000017a00000000000000000000000000000000000000000000000000000000000000000000000000000017600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016e00000000000000000000000000000000000000000000000000000000000000000000000000000016a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166000000000000000000000000000000000000000000000000000000000000000000000000000000162000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002d1892b000000018050104300000000002020111000000068120000001203010014000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002a1818b00000001a0000a431c000000001000113200000078160000000230111114300000031ab0880742485000000014300000300000000001100001000074560210000006063451102000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004d1852b0000000180500a7300000000002020111000000068120000001203100014200000000000002d1892b0000000180501043000000000020201110000000681200000012030100143000000312b088074348500000000c350000000000000001110000000034560210000001063456102200000000000004d1852b00000000a050187300000000001020211000000068120000001203100014200000000000004d1852b0000000080500a7300000000001020111000000068120000001203100014200000000000004d6052b0000000060500a7300000000001020111000000068120000001203100014200000000000004d1852b0000000180500a7300000000002020111000000068120000001203100014200000000000002d1892b000000018050104300000000002020111000000068120000001203010014000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004950d8b0000000000001013008000000000001110200000672800000000231411443000000298b0880742485000000000300000300000000000100001000074560210000000063451102000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004c1852b0000000000500a7300000000000020111000000068120000000203100014200000000000002c1892b0000000000501043000000000000201110000000681200000002030100140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000192b088074308500000000035000000000000000011000000003456021000000006345610220000000000000495058b000000000300104300000000000100111000000067210000000023101104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1d20000000000000000000000000000000000000000000000000000000000000000000000000000001ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca0000000000000000000000000000000000000000000000000000000000000000000000000000001c60000000000000000000000000000000000000000000000000000000000000000000000000000001c20000000000000000000000000000000000000000000000000000000000000000000000000000001be0000000000000000000000000000000000000000000000000000000000000000000000000000001ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b60000000000000000000000000000000000000000000000000000000000000000000000000000001b20000000000000000000000000000000000000000000000000000000000000000000000000000001ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa0000000000000000000000000000000000000000000000000000000000000000000000000000001a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e,
  0x2020000000000000000000000000000000000000000000000000000000000000000000000000000001fe0000000000000000000000000000000000000000000000000000000000000000000000000000001fa0000000000000000000000000000000000000000000000000000000000000000000000000000001f60000000000000000000000000000000000000000000000000000000000000000000000000000001f20000000000000000000000000000000000000000000000000000000000000000000000000000001ee0000000000000000000000000000000000000000000000000000000000000000000000000000001ea0000000000000000000000000000000000000000000000000000000000000000000000000000001e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e20000000000000000000000000000000000000000000000000000000000000000000000000000001de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da0000000000000000000000000000000000000000000000000000000000000000000000000000001d6000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x23900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023500000000000000000000000000000000000000000000000000000000000000000000000000000023100000000000000000000000000000000000000000000000000000000000000000000000000000022d00000000000000000000000000000000000000000000000000000000000000000000000000000022900000000000000000000000000000000000000000000000000000000000000000000000000000022500000000000000000000000000000000000000000000000000000000000000000000000000000022100000000000000000000000000000000000000000000000000000000000000000000000000000021d00000000000000000000000000000000000000000000000000000000000000000000000000000021900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021100000000000000000000000000000000000000000000000000000000000000000000000000000020d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209000000000000000000000000000000000000000000000000000000000000000000000000000000205000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x27100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d00000000000000000000000000000000000000000000000000000000000000000000000000000026900000000000000000000000000000000000000000000000000000000000000000000000000000026500000000000000000000000000000000000000000000000000000000000000000000000000000026100000000000000000000000000000000000000000000000000000000000000000000000000000025d00000000000000000000000000000000000000000000000000000000000000000000000000000025900000000000000000000000000000000000000000000000000000000000000000000000000000025500000000000000000000000000000000000000000000000000000000000000000000000000000025100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024900000000000000000000000000000000000000000000000000000000000000000000000000000024500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024100000000000000000000000000000000000000000000000000000000000000000000000000000023d000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000000b0a9ac0000003800000441a0a000000100001332200007890600000023401111110000000000000000000000000000000000000000000000000000000000000000000000000000002a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a100000000000000000000000000000000000000000000000000000000000000000000000000000029d00000000000000000000000000000000000000000000000000000000000000000000000000000029900000000000000000000000000000000000000000000000000000000000000000000000000000029500000000000000000000000000000000000000000000000000000000000000000000000000000029100000000000000000000000000000000000000000000000000000000000000000000000000000028d00000000000000000000000000000000000000000000000000000000000000000000000000000028920000000000001c16a4ac000000000b00044198000000000210111200000609a1000001203430000300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000050a92d000000000b0004419800000000020011120000071906000000234013333100000000000000000000000000000000000000000000000000000000000000000000000000000028500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028100000000000000000000000000000000000000000000000000000000000000000000000000000027d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000279000000000000000000000000000000000000000000000000000000000000000000000000000000275000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

private def terminalRows1 : Array ℕ := #[
  0x2000000000000023481aa0000000005001073000000000001001110000000162700000003021111342000000000000023481aa0000000004001073000000000001001110000000162700000003021111342000000000000024481aa00000000030010730000000000010011100000001627000000030211113420000000000000456a58a000000000b0000131c00000000010001320000001756000000012014443420000000000000246a58a000000000b000403200000000001001032000000174600000001204144340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000254c088075b4850000000008000003000000000001000010000645702100000001364511023000000254c0880b434850000000007000003000000000001000010000645702100000001364511023000000254c08807434850000000006000005800000000001000020000645702100000001364511022000000000000023481aa0000000005001073000000000001001110000000162700000003021111342000000000000023481aa0000000004001073000000000001001110000000162700000003021111342000000000000024481aa00000000030010730000000000010011100000001627000000030211113420000000000000456a58a000000000b0000131c00000000010001320000001756000000012014443420000000000000246a58a000000000b0004032000000000010010320000001746000000012041443400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456256a00000000000000131c00000000000001320000001756000000002014443420000000000000246256a0000000000000403200000000000001032000000174600000000204144340000000000000000000000000000000000000000000000000000000000000000000000000000000003000000254b088074308500000000000000030000000000000000100006457021000000003645110220000000000000234818a000000000000107300000000000000111000000016270000000002111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000023481aa0000000005001073000000000001001110000000162700000003021111342000000000000023481aa000000000400107300000000000100111000000016270000000302111134200000000000006969180000000000b0004101c00000000010011020000016730000000012300104020000000000000456846a000000000b0300730000000000010101100000001752000000012010003420000000000000246886a000000000b0310030000000000010110100000001742000000012001003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456846a000000000b0300730000000000010101100000001752000000012010003420000000000000246886a000000000b03100300000000000101101000000017420000000120010034200000000000006969180000000000b0004101c0000000001001102000001673000000001230010402000000000000023481aa0000000005001073000000000001001110000000162700000003021111342000000000000023481aa000000000400107300000000000100111000000016270000000302111134200000000000006969180000000000b0004101c00000000010011020000016730000000012300104020000000000000456846a000000000b0300730000000000010101100000001752000000012010003420000000000000246886a000000000b0310030000000000010110100000001742000000012001003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456046a000000000002c0730000000000000101100000001752000000002010003420000000000000246086a000000000002d0030000000000000110100000001742000000002001003400000000000000000000000000000000000000000000000000000000000000000000000000000000030000002d49088074308500000000000000018000000000000000100006457021000000003645010220000000000000234818a000000000000107300000000000000111000000016270000000002111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000006969180000000000b00101300000000000200111000000167200000000123101140200000000000008c68d20000000000b00040320000000000100103200000167400000000123010040200000000000006969180000000000b00101300000000000200111000000167200000000123101140200000000000006969180000000000b00101300000000000200111000000167200000000123101140200000000000008c68d20000000000b00040320000000000100103200000167400000000123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006969180000000000800161300000000000100211000000167200000000123101140200000000000006969180000000000700101300000000000100111000000167200000000123101140200000000000006969180000000000600101580000000000100112000000167200000000123101140200000000000006969180000000000b00101300000000000200111000000167200000000123101140200000000000008c68d20000000000b00040320000000000100103200000167400000000123010040200000000000006969180000000000b00101300000000000200111000000167200000000123101140200000000000006969180000000000b00101300000000000200111000000167200000000123101140200000000000008c68d20000000000b0004032000000000010010320000016740000000012301004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456046a000000000002407300000000000002011000000017520000000020100034200000000000008b60d2000000000000004032000000000000010320000016740000000002301004000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000696116000000000000010130000000000000011100000016720000000002310114020000000000000234818a000000000000107300000000000000111000000016270000000002111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000ac68d20000000000b0000131c000000000100013200000167500000000123100040200000000000006969580000000000b00047300000000000200111000000167200000000123011140200000000000006969580000000000b0004730000000000020011100000016720000000012301114020000000000000ac68d20000000000b0000131c000000000100013200000167500000000123100040200000000000006969580000000000b0004730000000000020011100000016720000000012301114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000696958000000000080004730000000000010011100000016720000000012301114020000000000000696958000000000070004b30000000000010012100000016720000000012301114020000000000000696958000000000060004758000000000010011200000016720000000012301114020000000000000ac68d20000000000b0000131c000000000100013200000167500000000123100040200000000000006969580000000000b00047300000000000200111000000167200000000123011140200000000000006969580000000000b0004730000000000020011100000016720000000012301114020000000000000ac68d20000000000b0000131c000000000100013200000167500000000123100040200000000000006969580000000000b0004730000000000020011100000016720000000012301114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ab60d2000000000000000131c00000000000001320000016750000000002310004020000000000000696156000000000000004730000000000000011100000016720000000002301114000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000696156000000000000004730000000000000011100000016720000000002301114020000000000000234818a000000000000107300000000000000111000000016270000000002111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b00107300000000001200111000000016270000003102111134100000000000004d481ca0000000181000a4198000000002100111200000001670000002301222223200000000000008d70d20000000018b00040320000000002100103200000167400000001123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008d70d20000000018b000403200000000012001032000001674000000011230100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069711a000000001010018b3000000000011002210000001672000000010231011402000000000000069711a000000000e10010b3000000000011001210000001672000000010231011402000000000000069711a000000000c10010b6000000000011001220000001672000000010231011402000000000000023481ca00000000ab00107300000000001200111000000016270000003102111134200000000000008d70d20000000018b000403200000000011001032000001674000000011230100402000000000000024481ca000000006b00107300000000001200111000000016270000003102111134100000000000004d481ca0000000181000a4198000000002100111200000001670000002301222223200000000000008d70d20000000018b00040320000000002100103200000167400000001123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008c68d20000000000b0004032000000000010010320000016740000000012301004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456846a000000000b02407300000000000202011000000017520000000020100034200000000000008c68d20000000000b00040320000000000100103200000167400000000123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000004c481aa0000000001000a41980000000001001112000000016700000003012222232000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000ad70d20000000018b0000131c00000000210001320000016750000000112310004020000000000000247086a000000018b02500300000000001202101000000017420000001020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000002d481ca0000000182000a41980000000021001112000000016700000023012222230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069715a00000000102001673000000000011002110000001672000000010230111402000000000000069715a000000000e20016c3000000000011002210000001672000000010230111402000000000000069715a000000000c2001676000000000011002120000001672000000010230111402000000000000023481ca00000000ab0010730000000000120011100000001627000000310211113420000000000000247086a000000018b025003000000000012021010000000174200000010200100342000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000ad70d20000000018b0000131c00000000210001320000016750000000112310004020000000000000247086a000000018b0250030000000000120210100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ac68d20000000000b0000131c00000000010001320000016750000000012310004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ac68d20000000000b0000131c00000000010001320000016750000000012310004020000000000000246886a000000000b02500300000000000202101000000017420000000020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000002c481aa0000000002000a41980000000001001112000000016700000003012222232000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000457046a000000018b0240730000000000120201100000001752000000102010003420000000000000247086a000000018b02500300000000001202101000000017420000001020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006d7112000000001600004131c0000000010001132000001678000000011230000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000254d08807638850000000103000003000000000011000010000645702100000010364511023000000254d0880c4388500000000e3000003000000000011000010000645702100000010364511023000000254d088074388500000000c3000006000000000011000020000645702100000010364511022000000000000023481ca00000000ab0010730000000000120011100000001627000000310211113420000000000000247086a000000018b025003000000000012021010000000174200000010200100342000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000457046a000000018b0240730000000000120201100000001752000000102010003420000000000000247086a000000018b02500300000000001202101000000017420000001020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006c6912000000000000004131c00000000000011320000016780000000012300004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456846a000000000b0240730000000000020201100000001752000000002010003420000000000000246886a000000000b02500300000000000202101000000017420000000020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000300000019430880743485000000000b024000000000000001010000000345702100000006364561022000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000457046a000000018b02407300000000001202011000000017520000001020100034200000000000008d70d20000000018b00040320000000001100103200000167400000001123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008d70d20000000018b000403200000000012001032000001674000000011230100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069711a0000000010b001813000000000012002110000001672000000010231011402000000000000069711a000000000eb001013000000000012001110000001672000000010231011402000000000000069711a000000000cb001016000000000012001120000001672000000010231011402000000000000023481ca00000000ab001073000000000012001110000000162700000031021111342000000000000023481ca000000008b001073000000000012001110000000162700000031021111342000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000457046a000000018b02407300000000001202011000000017520000001020100034200000000000008d70d20000000018b00040320000000001100103200000167400000001123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008c68d2000000000000004131c00000000000011320000016780000000012300004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456846a000000000b02407300000000000202011000000017520000000020100034200000000000008c68d20000000000b00040320000000000100103200000167400000000123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006969180000000000b001013000000000002001110000001672000000000231011402000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000ad70d20000000018b0000131c00000000110001320000016750000000112310004020000000000000247086a000000018b0250030000000000120210100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ad70d2000000001600004131c0000000010001132000001678000000011230000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069715a0000000010b000473000000000012001110000001672000000010230111402000000000000069715a000000000eb0004c3000000000012001210000001672000000010230111402000000000000069715a000000000cb000476000000000012001120000001672000000010230111402000000000000023481ca00000000ab0010730000000000120011100000001627000000310211113420000000000000247086a000000018b025003000000000012021010000000174200000010200100342000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000ad70d20000000018b0000131c00000000110001320000016750000000112310004020000000000000247086a000000018b0250030000000000120210100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ac68d2000000000000004131c00000000000011320000016780000000012300004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ac68d20000000000b0000131c00000000010001320000016750000000012310004020000000000000246886a000000000b02500300000000000202101000000017420000000020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006969580000000000b000473000000000002001110000001672000000000230111402000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000069711a000000001860004101c00000000130011020000016730000000102300104020000000000000457046a00000001860340758000000000110201200000001752000000102010003420000000000000247086a0000000186035005800000000011021020000000174200000010200100340000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069711a000000001860004101c00000000130011020000016730000000102300104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000457046a00000001860340758000000000110201200000001752000000102010003420000000000000247086a00000001860350058000000000110210200000001742000000102001003430000003143088074388500000000cb024000000000000011010000000345702100000016364561022000000000000023481ca00000000a6001075800000000011001120000000162700000031021111342000000000000023481ca0000000086001075800000000011001120000000162700000031021111342000000000000069711a000000001860004101c00000000130011020000016730000000102300104020000000000000457046a00000001860340758000000000110201200000001752000000102010003420000000000000247086a0000000186035005800000000011021020000000174200000010200100340000000000000000000000000000000000000000000000000000000000000000000000000000000003000000314908807434850000000006000001800000000001000010000645702100000001364501020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023481aa0000000006000a75800000000001001120000000162700000001023111342000000000000043481aa000000000600104580000000000100112000000016270000000102131134000000000000000000000000000000000000000000000000000000000000000000000000000000000300000019430880743485000000000b024000000000000001010000000345702100000006364561022000000000000023481aa000000000600107580000000000100112000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000069711a0000000018b0004102000000000120011020000016730000000102300104020000000000000457046a00000001870240b30000000000110202100000001752000000102010003420000000000000247086a00000001870250030000000000110210100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000247086a00000001870250030000000000110210100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000457046a00000001870240b3000000000011020210000000175200000010201000342000000000000069711a000000000eb001013000000000012001110000001672000000010231011402000000000000069711a0000000018b000410200000000012001102000001673000000010230010402000000000000023481ca00000000a70010b3000000000011001210000000162700000031021111342000000000000023481ca00000000870010b3000000000011001210000000162700000031021111342000000000000069711a0000000018b0004102000000000120011020000016730000000102300104020000000000000457046a00000001870240b30000000000110202100000001752000000102010003420000000000000247086a000000018702500300000000001102101000000017420000001020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000300000031490880b434850000000007000001800000000001000010000645702100000001364501020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023481aa0000000007000ab3000000000001001210000000162700000001023111342000000000000043481aa000000000700104300000000000100111000000016270000000102131134000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006969180000000000b001013000000000002001110000001672000000000231011402000000000000023481aa00000000070010b300000000000100121000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000069711a0000000018b0004101c00000000120011020000016730000000102300104020000000000000457046a00000001880240730000000000110201100000001752000000102010003420000000000000247086a00000001880256030000000000110220100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000457046a0000000188024073000000000011020110000000175200000010201000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069715a0000000010b0004730000000000120011100000016720000000102301114020000000000000247086a0000000188025603000000000011022010000000174200000010200100342000000000000069711a0000000018b0004101c0000000012001102000001673000000010230010402000000000000023481ca00000000a8001673000000000011002110000000162700000031021111342000000000000023481ca0000000088001673000000000011002110000000162700000031021111342000000000000069711a0000000018b0004101c00000000120011020000016730000000102300104020000000000000457046a00000001880240730000000000110201100000001752000000102010003420000000000000247086a00000001880256030000000000110220100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000030000003149088075b4850000000008000001800000000001000010000645702100000001364501020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023481aa0000000008000a73000000000001001110000000162700000001023111342000000000000043481aa000000000800164300000000000100211000000016270000000102131134000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006969580000000000b000473000000000002001110000001672000000000230111402000000000000023481aa000000000800167300000000000100211000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b00107300000000001200111000000016270000003102111134100000000000004d481ca0000000181000a4198000000002100111200000001670000002301222223200000000000008d70d20000000018b00040320000000002100103200000167400000001123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008d70d20000000018b000403200000000012001032000001674000000011230100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069711a000000001010018b3000000000011002210000001672000000010231011402000000000000069711a000000000e10010b3000000000011001210000001672000000010231011402000000000000069711a000000000c10010b6000000000011001220000001672000000010231011402000000000000023481ca00000000ab00107300000000001200111000000016270000003102111134200000000000008d70d20000000018b000403200000000011001032000001674000000011230100402000000000000024481ca000000006b00107300000000001200111000000016270000003102111134100000000000004d481ca0000000181000a4198000000002100111200000001670000002301222223200000000000008d70d20000000018b00040320000000002100103200000167400000001123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008c68d20000000000b0004032000000000010010320000016740000000012301004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456846a000000000b02407300000000000202011000000017520000000020100034200000000000008c68d20000000000b00040320000000000100103200000167400000000123010040000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000004c481aa0000000001000a41980000000001001112000000016700000003012222232000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000ad70d20000000018b0000131c00000000210001320000016750000000112310004020000000000000247086a000000018b02500300000000001202101000000017420000001020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000002d481ca0000000182000a41980000000021001112000000016700000023012222230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069715a00000000102001673000000000011002110000001672000000010230111402000000000000069715a000000000e20016c3000000000011002210000001672000000010230111402000000000000069715a000000000c2001676000000000011002120000001672000000010230111402000000000000023481ca00000000ab0010730000000000120011100000001627000000310211113420000000000000247086a000000018b025003000000000012021010000000174200000010200100342000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000ad70d20000000018b0000131c00000000210001320000016750000000112310004020000000000000247086a000000018b0250030000000000120210100000001742000000102001003400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ac68d20000000000b0000131c00000000010001320000016750000000012310004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ac68d20000000000b0000131c00000000010001320000016750000000012310004020000000000000246886a000000000b02500300000000000202101000000017420000000020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000002c481aa0000000002000a41980000000001001112000000016700000003012222232000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000457046a000000018b0240730000000000120201100000001752000000102010003420000000000000247086a000000018b02500300000000001202101000000017420000001020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006d7112000000001600004131c0000000010001132000001678000000011230000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000254d08807638850000000103000003000000000011000010000645702100000010364511023000000254d0880c4388500000000e3000003000000000011000010000645702100000010364511023000000254d088074388500000000c3000006000000000011000020000645702100000010364511022000000000000023481ca00000000ab0010730000000000120011100000001627000000310211113420000000000000247086a000000018b025003000000000012021010000000174200000010200100342000000000000024481ca000000006b0010730000000000120011100000001627000000310211113420000000000000457046a000000018b0240730000000000120201100000001752000000102010003420000000000000247086a000000018b02500300000000001202101000000017420000001020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006c6912000000000000004131c00000000000011320000016780000000012300004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000456846a000000000b0240730000000000020201100000001752000000002010003420000000000000246886a000000000b02500300000000000202101000000017420000000020010034000000000000000000000000000000000000000000000000000000000000000000000000000000000300000019430880743485000000000b024000000000000001010000000345702100000006364561022000000000000023481aa000000000b00107300000000000200111000000016270000000102111134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000466b12a000000000b0010100080000000020011002000003726000000012014314420000000000000266b12a000000000b00047000a000000002001100200000372600000001204131442000000000000023601aa000000000b000a401c00000000010011020000003617000000030211311420000000000000466b12a000000000b0010100080000000020011002000003726000000012014314420000000000000266b12a000000000b00047000a000000002001100200000372600000001204131440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023601aa0000000008000a43000000000001001110000000261700000003021133142000000000000023601aa0000000007000a43000000000001001110000000261700000003021133142000000000000023601aa0000000006000a458000000000010011200000002617000000030211331420000000000000466b12a000000000b0010100080000000020011002000003726000000012014314420000000000000266b12a000000000b00047000a000000002001100200000372600000001204131442000000000000023601aa000000000b000a401c00000000010011020000003617000000030211311420000000000000466b12a000000000b0010100080000000020011002000003726000000012014314420000000000000266b12a000000000b00047000a00000000200110020000037260000000120413144000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004662d2a000000000000101000800000000000110020000037260000000020143144200000000000002662d2a000000000000047000a0000000000011002000003726000000002041314400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000235818a0000000000000a430000000000000011100000002617000000000211331430000002d49088042b0e8000000000000000300000000000000001000064570120000000036450012000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024601aa0000000005001071800000000001001110000000162700000003021131342000000000000025601aa0000000004001071800000000001001110000000162700000003021131342000000000000024601aa00000000030010758000000000010011200000001627000000030211313420000000000000436b12a000000000b000a101c00000000020011020000003716000000012014341420000000000000236b12a000000000b0004402000000000020011020000003716000000012041341400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000436b12a000000000b000a101c00000000020011020000003716000000012014341420000000000000236b12a000000000b000440200000000002001102000000371600000001204134142000000000000023601aa000000000b000a401c0000000001001102000000361700000003021131142000000000000024601aa0000000005001071800000000001001110000000162700000003021131342000000000000025601aa0000000004001071800000000001001110000000162700000003021131342000000000000024601aa00000000030010758000000000010011200000001627000000030211313420000000000000436b12a000000000b000a101c00000000020011020000003716000000012014341420000000000000236b12a000000000b00044020000000000200110200000037160000000120413414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004362d2a0000000000000a101c000000000000110200000037160000000020143414200000000000002362d2a00000000000004402000000000000011020000003716000000002041341400000000000000000000000000000000000000000000000000000000000000000000000000000000030000002d49088074308500000000000000018000000000000000100006457021000000003645010220000000000000455818a000000000000104180000000000000111000000016270000000002133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024601aa0000000005001071800000000001001110000000162700000003021131342000000000000025601aa0000000004001071800000000001001110000000162700000003021131342000000000000024601aa00000000030010758000000000010011200000001627000000030211313420000000000000466b12a000000000b00101000800000000200110020000037260000000120143144300000031492a0043b466000000000b000400000000000001001000000612704300000001362104520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023601aa0000000008000a430000000000010011100000002617000000030211331420000000000000466b12a0000000007001010008000000001001100200000372600000001201431442000000000000023601aa000000000b000a401c0000000001001102000000361700000003021131142000000000000024601aa0000000005001071800000000001001110000000162700000003021131342000000000000025601aa0000000004001071800000000001001110000000162700000003021131342000000000000024601aa00000000030010758000000000010011200000001627000000030211313420000000000000466b12a000000000b00101000800000000200110020000037260000000120143144300000031492a0043b466000000000b00040000000000000100100000061270430000000136210452000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004662d2a00000000000010100080000000000011002000003726000000002014314430000002d492a0043b06600000000000004000000000000000010000006127043000000003621045200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000235818a00000000000010430000000000000011100000002617000000000231331420000000000000245818a0000000000000a7180000000000000111000000016270000000002313134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024601aa0000000005001071800000000001001110000000162700000003021131342000000000000025601aa0000000004001071800000000001001110000000162700000003021131342000000000000024601aa0000000003001075800000000001001120000000162700000003021131343000000314921c0543466000000000b0000100000000000010001000006127053000000013612045220000000000000236b12a000000000b0004401c00000000020011020000003716000000012041311400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000236b12a00000000080004401c0000000003001102000000371600000001204131142000000000000045601aa000000000b001041800000000002001110000000162700000003021331342000000000000023601aa000000000b000a401c0000000001001102000000361700000003021131142000000000000024601aa0000000005001071800000000001001110000000162700000003021131342000000000000025601aa0000000004001071800000000001001110000000162700000003021131342000000000000024601aa0000000003001075800000000001001120000000162700000003021131343000000314921c0543466000000000b0000100000000000010001000006127053000000013612045220000000000000236b12a000000000b0004401c00000000020011020000003716000000012041311400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000002d4921c0543066000000000000001000000000000000010000061270530000000036120452200000000000002362d2a00000000000004401c000000000000110200000037160000000020413114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002362d2a00000000000004401c000000000000110200000037160000000020413114200000000000002362d2a00000000000004401c000000000000110200000037160000000020413114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024681ca000000006b0010760000000000120011200000001627000000310211313420000000000000437352a0000000181000a401c000000002100110200000037160000001420113114300000035492a0043b866000000018b0004000000000000210010000006127043000000113621045200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000437352a0000000181000a401c0000000021001102000000371600000014201131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca000000010b000a43000000000012001110000000261700000031021133142000000000000023681ca00000000eb000a43000000000012001110000000261700000031021133142000000000000023681ca00000000cb000a46000000000012001120000000261700000031021133142000000000000024681ca00000000ab001071800000000012001110000000162700000031021131342000000000000025681ca000000008b001071800000000012001110000000162700000031021131342000000000000024681ca000000006b0010760000000000120011200000001627000000310211313420000000000000437352a0000000181000a401c000000002100110200000037160000001420113114300000035492a0043b866000000018b00040000000000002100100000061270430000001136210452000000000000000000000000000000000000000000000000000000000000000000000000000000000300000031492a0043b466000000000b0004000000000000010010000006127043000000013621045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000436b12a0000000001000a401c00000000010011020000003716000000042011311420000000000000436b12a0000000001000a401c00000000010011020000003716000000042011311400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000436b12a0000000001000a401c00000000010011020000003716000000042011311420000000000000436b12a0000000001000a401c000000000100110200000037160000000420113114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024681ca000000006b001076000000000012001120000000162700000031021131343000000354921c0543866000000018b0000100000000000210001000006127053000000113612045220000000000000237352a0000000182000a401c00000000210011020000003716000000142011311400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000237352a0000000182000a401c0000000021001102000000371600000014201131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca000000010b000a43000000000012001110000000261700000031021133142000000000000023681ca00000000eb000a43000000000012001110000000261700000031021133142000000000000023681ca00000000cb000a46000000000012001120000000261700000031021133142000000000000024681ca00000000ab001071800000000012001110000000162700000031021131342000000000000025681ca000000008b001071800000000012001110000000162700000031021131342000000000000024681ca000000006b001076000000000012001120000000162700000031021131343000000354921c0543866000000018b0000100000000000210001000006127053000000113612045220000000000000237352a0000000182000a401c0000000021001102000000371600000014201131140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000314921c0543466000000000b0000100000000000010001000006127053000000013612045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000236b12a0000000002000a401c00000000010011020000003716000000042011311420000000000000236b12a0000000002000a401c00000000010011020000003716000000042011311400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000236b12a0000000002000a401c00000000010011020000003716000000042011311420000000000000236b12a0000000002000a401c000000000100110200000037160000000420113114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000003549088042b8e8000000006c0000030000000000120000100006457012000000113645001220000000000000467352a00000001830010100080000000230011002000003726000000142014314420000000000000267352a000000018300047000a000000023001100200000372600000014204131440000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000026681ca0000000183000a401c0000000011001102000000361700000031021131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000027681ca0000000103000a43000000000011001110000000261700000031021133142000000000000028681ca00000000e3000a43000000000011001110000000261700000031021133142000000000000027681ca00000000c3000a46000000000011001120000000261700000031021133142000000000000025681ca0000000183001043000000000021001110000000261700000031023133142000000000000044681ca0000000183000a730000000000210011100000002617000000310213331430000003549088042b8e8000000006c0000030000000000120000100006457012000000113645001220000000000000467352a00000001830010100080000000230011002000003726000000142014314420000000000000267352a000000018300047000a0000000230011002000003726000000142041314400000000000000000000000000000000000000000000000000000000000000000000000000000000030000003149088042b4e80000000003000003000000000001000010000645701200000001364500120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000025601aa0000000003001043000000000001001110000000261700000001023133142000000000000044601aa0000000003000a73000000000001001110000000261700000001021333140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000044601aa0000000003000a730000000000010011100000002617000000010213331430000003149088042b4e8000000000300000300000000000100001000064570120000000136450012000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000023681ca0000000184000ab02000000000110012020000003617000000310211311420000000000000467352a000000018b0010100080000000220011003000003726000000142014314420000000000000267352a000000018400047000a000000023001100200000372600000014204131440000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043681ca0000000184000a73000000000021001110000000261700000031021333140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca0000000104000ab3000000000011001210000000261700000031021133142000000000000023681ca00000000e4000ab3000000000011001210000000261700000031021133142000000000000023681ca00000000c4000ab6000000000011001220000000261700000031021133142000000000000023681ca00000001840010b3000000000021001210000000261700000031023133142000000000000025681ca000000008b001071800000000012001110000000162700000031021131342000000000000023681ca0000000184000ab02000000000110012020000003617000000310211311420000000000000467352a000000018b0010100080000000220011003000003726000000142014314420000000000000267352a000000018400047000a00000002300110020000037260000001420413144000000000000000000000000000000000000000000000000000000000000000000000000000000000300000031490880b2b4e80000000004000003000000000001000010000645701200000001364500120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023601aa00000000040010b3000000000001001210000000261700000001023133142000000000000043601aa0000000004000a73000000000001001110000000261700000001021333140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043601aa0000000004000a73000000000001001110000000261700000001021333142000000000000024601aa000000000b000a7180000000000200111000000016270000000102313134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000023681ca00000001850016401c00000000110021020000003617000000310211311420000000000000467352a00000001850010100080000000230011002000003726000000142014314420000000000000267352a000000018b00047000a000000022001100300000372600000014204131440000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca0000000185001043000000000021001110000000261700000031023133140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca0000000105001643000000000011002110000000261700000031021133142000000000000023681ca00000000e5001643000000000011002110000000261700000031021133142000000000000023681ca00000000c5001646000000000011002120000000261700000031021133142000000000000024681ca00000000ab001071800000000012001110000000162700000031021131342000000000000043681ca0000000185001673000000000021002110000000261700000031021333142000000000000023681ca00000001850016401c00000000110021020000003617000000310211311420000000000000467352a00000001850010100080000000230011002000003726000000142014314420000000000000267352a000000018b00047000a0000000220011003000003726000000142041314400000000000000000000000000000000000000000000000000000000000000000000000000000000030000003149088045b4e80000000005000003000000000001000010000645701200000001364500120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023601aa0000000005001043000000000001001110000000261700000001023133142000000000000043601aa0000000005001673000000000001002110000000261700000001021333140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043601aa0000000005001673000000000001002110000000261700000001021333142000000000000024601aa000000000b00107180000000000200111000000016270000000102113134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024681ca00000000660010760000000000110011200000001627000000310211313420000000000000437352a0000000186000a101c00000000230011020000003716000000142014341420000000000000237352a0000000186000440200000000023001102000000371600000014204134140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca0000000186000a401c00000000130011020000003617000000310211311400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000437352a0000000186000a101c0000000023001102000000371600000014201434142000000000000045681ca00000001860010418000000000210011100000001627000000310213313430000003549088074388500000000cc000001800000000012000010000645702100000011364501022000000000000024681ca00000000a6001071800000000011001110000000162700000031021131342000000000000025681ca0000000086001071800000000011001110000000162700000031021131342000000000000024681ca00000000660010760000000000110011200000001627000000310211313420000000000000437352a0000000186000a101c00000000230011020000003716000000142014341420000000000000237352a0000000186000440200000000023001102000000371600000014204134140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000314908807434850000000006000001800000000001000010000645702100000001364501020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000024601aa0000000006000a71800000000001001110000000162700000001023131342000000000000045601aa0000000006001041800000000001001110000000162700000001021331340000000000000000000000000000000000000000000000000000000000000000000000000000000003000000314908807434850000000006000001800000000001000010000645702100000001364501022000000000000045601aa000000000600104180000000000100111000000016270000000102133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024681ca00000000670010b60000000000110012200000001627000000310211313420000000000000467352a000000018b0010100080000000220011002000003726000000142014314420000000000000237352a0000000187000440200000000023001102000000371600000014204134140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000045681ca0000000187001041800000000021001110000000162700000031021331340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca000000010b000a43000000000012001110000000261700000031021133142000000000000023681ca00000000eb000a43000000000012001110000000261700000031021133142000000000000023681ca00000000cb000a46000000000012001120000000261700000031021133142000000000000024681ca00000000a70010b1800000000011001210000000162700000031021131342000000000000025681ca00000000870010b1800000000011001210000000162700000031021131342000000000000024681ca00000000670010b60000000000110012200000001627000000310211313420000000000000467352a000000018b0010100080000000220011002000003726000000142014314420000000000000237352a000000018700044020000000002300110200000037160000001420413414000000000000000000000000000000000000000000000000000000000000000000000000000000000300000031490880b3b46600000000000010400000000000000011000006127083000000013645045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000466b12a000000000b001010008000000002001100200000372600000004201431442000000000000045601aa0000000007001041800000000001001110000000162700000001021331340000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023601aa000000000b001043000000000002001110000000261700000001023133142000000000000045601aa000000000700104180000000000100111000000016270000000102133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024681ca00000000680016760000000000110021200000001627000000310211313420000000000000437352a0000000188000a101c00000000230011020000003716000000142014341420000000000000237352a000000018b0004401c00000000220011020000003716000000142041311400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000437352a0000000188000a101c0000000023001102000000371600000014201434140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca000000010b000a43000000000012001110000000261700000031021133142000000000000023681ca00000000eb000a43000000000012001110000000261700000031021133142000000000000023681ca00000000cb000a46000000000012001120000000261700000031021133142000000000000024681ca00000000a8001671800000000011002110000000162700000031021131342000000000000025681ca0000000088001671800000000011002110000000162700000031021131342000000000000024681ca00000000680016760000000000110021200000001627000000310211313420000000000000437352a0000000188000a101c00000000230011020000003716000000142014341420000000000000237352a000000018b0004401c00000000220011020000003716000000142041311400000000000000000000000000000000000000000000000000000000000000000000000000000000030000003149088085b4c30000000000000a700000000000000011000006217083000000013645054200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000436b12a0000000008000a101c00000000030011020000003716000000042014341420000000000000236b12a000000000b0004401c0000000002001102000000371600000004204131140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023601aa000000000b000a43000000000002001110000000261700000001021133142000000000000045601aa000000000800164180000000000100211000000016270000000102133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024681ca000000006b0010760000000000120011200000001627000000310211313420000000000000437352a0000000181000a401c000000002100110200000037160000001420113114300000035492a0043b866000000018b0004000000000000210010000006127043000000113621045200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000437352a0000000181000a401c0000000021001102000000371600000014201131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca000000010b000a43000000000012001110000000261700000031021133142000000000000023681ca00000000eb000a43000000000012001110000000261700000031021133142000000000000023681ca00000000cb000a46000000000012001120000000261700000031021133142000000000000024681ca00000000ab001071800000000012001110000000162700000031021131342000000000000025681ca000000008b001071800000000012001110000000162700000031021131342000000000000024681ca000000006b0010760000000000120011200000001627000000310211313420000000000000437352a0000000181000a401c000000002100110200000037160000001420113114300000035492a0043b866000000018b00040000000000002100100000061270430000001136210452000000000000000000000000000000000000000000000000000000000000000000000000000000000300000031492a0043b466000000000b0004000000000000010010000006127043000000013621045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000436b12a0000000001000a401c00000000010011020000003716000000042011311420000000000000436b12a0000000001000a401c00000000010011020000003716000000042011311400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000436b12a0000000001000a401c00000000010011020000003716000000042011311420000000000000436b12a0000000001000a401c000000000100110200000037160000000420113114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000024681ca000000006b001076000000000012001120000000162700000031021131343000000354921c0543866000000018b0000100000000000210001000006127053000000113612045220000000000000237352a0000000182000a401c00000000210011020000003716000000142011311400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000237352a0000000182000a401c0000000021001102000000371600000014201131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000023681ca000000010b000a43000000000012001110000000261700000031021133142000000000000023681ca00000000eb000a43000000000012001110000000261700000031021133142000000000000023681ca00000000cb000a46000000000012001120000000261700000031021133142000000000000024681ca00000000ab001071800000000012001110000000162700000031021131342000000000000025681ca000000008b001071800000000012001110000000162700000031021131342000000000000024681ca000000006b001076000000000012001120000000162700000031021131343000000354921c0543866000000018b0000100000000000210001000006127053000000113612045220000000000000237352a0000000182000a401c0000000021001102000000371600000014201131140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000314921c0543466000000000b0000100000000000010001000006127053000000013612045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000236b12a0000000002000a401c00000000010011020000003716000000042011311420000000000000236b12a0000000002000a401c00000000010011020000003716000000042011311400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000236b12a0000000002000a401c00000000010011020000003716000000042011311420000000000000236b12a0000000002000a401c000000000100110200000037160000000420113114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000003549088042b8e8000000006c0000030000000000120000100006457012000000113645001220000000000000467352a00000001830010100080000000230011002000003726000000142014314420000000000000267352a000000018300047000a000000023001100200000372600000014204131440000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000026681ca0000000183000a401c0000000011001102000000361700000031021131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000027681ca0000000103000a43000000000011001110000000261700000031021133142000000000000028681ca00000000e3000a43000000000011001110000000261700000031021133142000000000000027681ca00000000c3000a46000000000011001120000000261700000031021133142000000000000025681ca0000000183001043000000000021001110000000261700000031023133142000000000000044681ca0000000183000a730000000000210011100000002617000000310213331430000003549088042b8e8000000006c0000030000000000120000100006457012000000113645001220000000000000467352a00000001830010100080000000230011002000003726000000142014314420000000000000267352a000000018300047000a0000000230011002000003726000000142041314400000000000000000000000000000000000000000000000000000000000000000000000000000000030000003149088042b4e80000000003000003000000000001000010000645701200000001364500120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000025601aa0000000003001043000000000001001110000000261700000001023133142000000000000044601aa0000000003000a73000000000001001110000000261700000001021333140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000044601aa0000000003000a730000000000010011100000002617000000010213331430000003149088042b4e8000000000300000300000000000100001000064570120000000136450012000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485aa00000000050010718000000000010011100000001627000000030211313420000000000000c968181000000000b00047000a000000002001100200003672000000001230141002000000000000043485aa000000000b000a401c000000000100110200000036170000000302113114300000008206254543466000000000b00007000000000000100010000001276530000000132140456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6886a0000000000030a401c0000000000011102000000378100000001200030040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa0000000008000a43000000000001001110000000261700000003021133142000000000000043485aa0000000007000a43000000000001001110000000261700000003021133142000000000000043485aa0000000006000a45800000000001001120000000261700000003021133142000000000000044485aa00000000050010718000000000010011100000001627000000030211313420000000000000c968181000000000b00047000a000000002001100200003672000000001230141002000000000000043485aa000000000b000a401c000000000100110200000036170000000302113114300000008206254543466000000000b00007000000000000100010000001276530000000132140456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6886a0000000000030a401c000000000001110200000037810000000120003004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008205a5454306600000000000000700000000000000001000000127653000000003214045600000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000434858a0000000000000a401c00000000000011020000003617000000000211311420000000000000434858a0000000000000a430000000000000011100000002617000000000211331420000000000000444858a000000000000107180000000000000111000000016270000000002113134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485aa0000000005001071800000000001001110000000162700000003021131342000000000000045485aa0000000004001071800000000001001110000000162700000003021131342000000000000044485aa00000000030010758000000000010011200000001627000000030211313430000000820625482b4c3000000000b00004000000000000100010000002176530000000132140546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6886a0000000000024a401c0000000000021102000000378100000001200030040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa0000000008000a4300000000000100111000000026170000000302113314200000000000006968181000000000b000440200000000002001102000003671000000001230140102000000000000043485aa000000000b000a401c0000000001001102000000361700000003021131142000000000000044485aa0000000005001071800000000001001110000000162700000003021131342000000000000045485aa0000000004001071800000000001001110000000162700000003021131342000000000000044485aa00000000030010758000000000010011200000001627000000030211313430000000820625482b4c3000000000b00004000000000000100010000002176530000000132140546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6886a0000000000024a401c000000000002110200000037810000000120003004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008205a5482b0c300000000000000400000000000000001000000217653000000003214054600000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000434858a0000000000000a401c00000000000011020000003617000000000211311420000000000000434858a0000000000000a430000000000000011100000002617000000000211331420000000000000455858a000000000000104180000000000000111000000016270000000002133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485aa0000000005001071800000000001001110000000162700000003021131342000000000000045485aa0000000004001071800000000001001110000000162700000003021131342000000000000044485aa0000000003001075800000000001001120000000162700000003021131343000000082021d4543466000000000b02400000000000000101000000001274530000000132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6a58a000000000000044020a000000000001302200000378600000001204434440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa0000000008000a43000000000001001110000000261700000003021133142000000000000043485aa0000000007000a43000000000001001110000000261700000003021133142000000000000043485aa000000000b000a401c0000000001001102000000361700000003021131142000000000000044485aa0000000005001071800000000001001110000000162700000003021131342000000000000045485aa0000000004001071800000000001001110000000162700000003021131342000000000000044485aa0000000003001075800000000001001120000000162700000003021131343000000082021d4543466000000000b02400000000000000101000000001274530000000132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6a58a000000000000044020a000000000001302200000378600000001204434440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000082021d454306600000000000240000000000000000100000000127453000000003212045600000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000434858a0000000000000a401c00000000000011020000003617000000000211311420000000000000434858a0000000000000a430000000000000011100000002617000000000211331420000000000000444858a000000000000107180000000000000111000000016270000000002113134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485aa0000000005001071800000000001001110000000162700000003021131342000000000000045485aa0000000004001071800000000001001110000000162700000003021131342000000000000044485aa0000000003001075800000000001001120000000162700000003021131343000000082021d4543466000000000b02400000000000000101000000001274530000000132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6886a0000000000024a401c00000000000211020000003781000000012000300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000696818100000000080004401c0000000003001102000003671000000001230141102000000000000045605aa000000000b001041800000000002001110000000162700000003021331342000000000000043485aa000000000b000a401c0000000001001102000000361700000003021131142000000000000044485aa0000000005001071800000000001001110000000162700000003021131342000000000000045485aa0000000004001071800000000001001110000000162700000003021131342000000000000044485aa0000000003001075800000000001001120000000162700000003021131343000000082021d4543466000000000b02400000000000000101000000001274530000000132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b6886a0000000000024a401c0000000000021102000000378100000001200030040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000082021d454306600000000000240000000000000000100000000127453000000003212045600000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000434858a0000000000000a401c00000000000011020000003617000000000211311420000000000000696016100000000000004401c00000000000011020000036710000000002301411020000000000000696016100000000000004401c000000000000110200000367100000000023014110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000c972da10000000060000a401c000000001100110200000367100000001023114110200000000000006972da10000000180000a401c000000002100110200000367100000001023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000016d70d21000000018000044020a00000001000130220000367800000001123004000200000000000018d70d21000000016000044020a00000001000130220000367800000001123004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006972da10000000180000a401c000000002100110200000367100000001023114110200000000000006972da10000000180000a4020000000002100110200000367100000001023114110200000000000006972da100000000c0000a401c000000003100110200000367100000001023114110200000000000006972da100000000a00018401c000000001100210200000367100000001023114110200000000000006972da10000000080000ac02000000000110012020000036710000000102311411020000000000000c972da10000000060000a401c000000001100110200000367100000001023114110200000000000006972da10000000180000a401c000000002100110200000367100000001023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000016d70d21000000018000044020a00000001000130220000367800000001123004000200000000000016c68d21000000000000044020a0000000000013022000036780000000012300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000696ad810000000000000a401c000000000100110200000367100000000023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b605aa000000000000044020a0000000000013022000003687000000010244344420000000000000696ad810000000000000a401c00000000010011020000036710000000002311411020000000000000696ad810000000000000a401c000000000100110200000367100000000023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485ca000000006b001076000000000012001120000000162700000031021131343000000082021d4543866000000018b02400000000000002101000000001274530000001132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a401c0000000002021102000000379100000010200030042000000000000069701a10000000182000a401c0000000021001102000003671000000010231141100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485ca000000010b000a43000000000012001110000000261700000031021133142000000000000043485ca00000000eb000a43000000000012001110000000261700000031021133142000000000000043485ca00000000cb000a46000000000012001120000000261700000031021133142000000000000044485ca00000000ab001071800000000012001110000000162700000031021131342000000000000045485ca000000008b001071800000000012001110000000162700000031021131342000000000000044485ca000000006b001076000000000012001120000000162700000031021131343000000082021d4543866000000018b02400000000000002101000000001274530000001132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a401c0000000002021102000000379100000010200030043000000082021d4543466000000000b024000000000000001010000000012745300000001321204560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069681810000000002000a401c0000000001001102000003671000000000231141100000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa000000000b000a401c0000000002001102000000361700000001021131142000000000000069681810000000002000a401c0000000001001102000003671000000000231141102000000000000069681810000000002000a401c000000000100110200000367100000000023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000016d70121000000006c00047020000000001200130200000367100000001123004010300000008204b5482b8cb000000018300007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c708ca0000000003034a401c0000000001021102000000379100000010200030042000000000000046485ca0000000183000a401c0000000011001102000000361700000031021131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000047485ca0000000103000a43000000000011001110000000261700000031021133142000000000000048485ca00000000e3000a43000000000011001110000000261700000031021133142000000000000047485ca00000000c3000a4600000000001100112000000026170000003102113314200000000000016d7012100000000a300047020000000001100130200000367100000001123004010200000000000016d70121000000008300047020000000001100130200000367100000001123004010200000000000016d70121000000006c00047020000000001200130200000367100000001123004010300000008204b5482b8cb000000018300007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c708ca0000000003034a401c000000000102110200000037910000001020003004200000000000016c68121000000000300047020000000000100130200000367100000000123004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008204b1482b4cb0000000003000070000000000001000100000021765300000004321505460000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000046485aa0000000003000a401c0000000001001102000000361700000001021131142000000000000044605aa0000000003000a7300000000000100111000000026170000000102133314300000008204b1441b4cb0000000000000a7000000000000000110000002876130000000432150516000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000043485ca0000000184000ab020000000001100120200000036170000003102113114300000008204b5482b8c3000000018400007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a0000000004034ab020000000000102120200000037910000001020003004200000000000006d701210000000164000470200000000021001302000003671000000011230040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485ca0000000104000ab3000000000011001210000000261700000031021133142000000000000043485ca00000000e4000ab3000000000011001210000000261700000031021133142000000000000043485ca00000000c4000ab600000000001100122000000026170000003102113314200000000000006d7012100000000a4000470200000000011001302000003671000000011230040102000000000000045485ca000000008b001071800000000012001110000000162700000031021131342000000000000043485ca0000000184000ab020000000001100120200000036170000003102113114300000008204b5482b8c3000000018400007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a0000000004034ab020000000000102120200000037910000001020003004200000000000006c68121000000000400047020000000000100130200000367100000000123004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008204b1482b4c30000000004000070000000000001000100000021765300000004321505460000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa0000000004000ab0200000000001001202000000361700000001021131142000000000000043605aa0000000004000a73000000000001001110000000261700000001021333142000000000000045485aa000000000400107180000000000100111000000016270000000302113134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000043485ca00000001850016401c000000001100210200000036170000003102113114300000008204b5485b8c3000000018500007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a00000000050256401c000000000102210200000037910000001020003004200000000000006d701210000000165000470200000000021001302000003671000000011230040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485ca0000000105001643000000000011002110000000261700000031021133142000000000000043485ca00000000e5001643000000000011002110000000261700000031021133142000000000000043485ca00000000c5001646000000000011002120000000261700000031021133142000000000000044485ca00000000ab00107180000000001200111000000016270000003102113134200000000000006d701210000000085000470200000000011001302000003671000000011230040102000000000000043485ca00000001850016401c000000001100210200000036170000003102113114300000008204b5485b8c3000000018500007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a00000000050256401c000000000102210200000037910000001020003004200000000000006c68121000000000500047020000000000100130200000367100000000123004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008204b1485b4c30000000005000070000000000001000100000021765300000004321505460000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa00000000050016401c0000000001002102000000361700000001021131142000000000000043605aa0000000005001673000000000001002110000000261700000001021333142000000000000044485aa000000000500107180000000000100111000000016270000000302113134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485ca000000006600107600000000001100112000000016270000003102113134300000008204b5453386b000000018000104000000000002000110000001876230000001432150156000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a0000000006024a401c0000000003021102000000379100000010200030042000000000000043485ca0000000186000a401c000000001300110200000036170000003102113114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000016d70121000000010600044000a00000001100130020000367200000001123004100200000000000016d7012100000000e600044000a00000001100130020000367200000001123004100200000000000016d7012100000000cc00044000a000000012001300200003672000000011230041002000000000000044485ca00000000a6001071800000000011001110000000162700000031021131342000000000000045485ca0000000086001071800000000011001110000000162700000031021131342000000000000044485ca000000006600107600000000001100112000000016270000003102113134300000008204b5453386b000000018000104000000000002000110000001876230000001432150156000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a0000000006024a401c000000000302110200000037910000001020003004200000000000016c68121000000000000044020a00000000000130220000367800000000123004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008204b1453346b0000000000001040000000000000001100000018762300000004321501560000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa0000000006000a401c000000000300110200000036170000000102113114300000008204b1453346b0000000000001040000000000000001100000018762300000004321501562000000000000045605aa000000000600104180000000000100111000000016270000000102133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485ca00000000670010b600000000001100122000000016270000003102113134300000008204b54543866000000018700004000000000001100010000001276530000001432150456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a40200000000002021102000000379100000010200030042000000000000045685ca0000000187001041800000000021001110000000162700000031021331340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485ca000000010b000a43000000000012001110000000261700000031021133142000000000000043485ca00000000eb000a43000000000012001110000000261700000031021133142000000000000043485ca00000000cb000a46000000000012001120000000261700000031021133142000000000000044485ca00000000a70010b1800000000011001210000000162700000031021131342000000000000045485ca00000000870010b1800000000011001210000000162700000031021131342000000000000044485ca00000000670010b600000000001100122000000016270000003102113134300000008204b54543866000000018700004000000000001100010000001276530000001432150456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a402000000000020211020000003791000000102000300420000000000000cc68121000000000700044000a00000000100130020000367200000000123004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008204b145434660000000007000040000000000001000100000012765300000004321504560000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa000000000b000a40200000000002001102000000361700000001021131142000000000000043485aa0000000007000a43000000000001001110000000261700000003021133142000000000000045605aa000000000700104180000000000100111000000016270000000102133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485ca000000006800167600000000001100212000000016270000003102113134300000008204b5455b866000000018800004000000000001100010000001276530000001432150456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a401c00000000020211020000003791000000102000300420000000000000cd70121000000016800044000a000000021001300200003672000000011230041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485ca000000010b000a43000000000012001110000000261700000031021133142000000000000043485ca00000000eb000a43000000000012001110000000261700000031021133142000000000000043485ca00000000cb000a46000000000012001120000000261700000031021133142000000000000044485ca00000000a8001671800000000011002110000000162700000031021131342000000000000045485ca0000000088001671800000000011002110000000162700000031021131342000000000000044485ca000000006800167600000000001100212000000016270000003102113134300000008204b5455b866000000018800004000000000001100010000001276530000001432150456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a401c00000000020211020000003791000000102000300420000000000000cc68121000000000800044000a00000000100130020000367200000000123004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008204b1455b4660000000008000040000000000001000100000012765300000004321504560000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa000000000b000a401c0000000002001102000000361700000001021131142000000000000043485aa0000000008000a43000000000001001110000000261700000003021133142000000000000045605aa000000000800164180000000000100211000000016270000000102133134000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000c972da10000000060000a401c000000001100110200000367100000001023114110200000000000006972da10000000180000a401c000000002100110200000367100000001023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000016d70d21000000018000044020a00000001000130220000367800000001123004000200000000000018d70d21000000016000044020a00000001000130220000367800000001123004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006972da10000000180000a401c000000002100110200000367100000001023114110200000000000006972da10000000180000a4020000000002100110200000367100000001023114110200000000000006972da100000000c0000a401c000000003100110200000367100000001023114110200000000000006972da100000000a00018401c000000001100210200000367100000001023114110200000000000006972da10000000080000ac02000000000110012020000036710000000102311411020000000000000c972da10000000060000a401c000000001100110200000367100000001023114110200000000000006972da10000000180000a401c000000002100110200000367100000001023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000016d70d21000000018000044020a00000001000130220000367800000001123004000200000000000016c68d21000000000000044020a0000000000013022000036780000000012300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000696ad810000000000000a401c000000000100110200000367100000000023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000b605aa000000000000044020a0000000000013022000003687000000010244344420000000000000696ad810000000000000a401c00000000010011020000036710000000002311411020000000000000696ad810000000000000a401c000000000100110200000367100000000023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000044485ca000000006b001076000000000012001120000000162700000031021131343000000082021d4543866000000018b02400000000000002101000000001274530000001132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a401c0000000002021102000000379100000010200030042000000000000069701a10000000182000a401c0000000021001102000003671000000010231141100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485ca000000010b000a43000000000012001110000000261700000031021133142000000000000043485ca00000000eb000a43000000000012001110000000261700000031021133142000000000000043485ca00000000cb000a46000000000012001120000000261700000031021133142000000000000044485ca00000000ab001071800000000012001110000000162700000031021131342000000000000045485ca000000008b001071800000000012001110000000162700000031021131342000000000000044485ca000000006b001076000000000012001120000000162700000031021131343000000082021d4543866000000018b02400000000000002101000000001274530000001132120456000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c7086a000000000b024a401c0000000002021102000000379100000010200030043000000082021d4543466000000000b024000000000000001010000000012745300000001321204560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000069681810000000002000a401c0000000001001102000003671000000000231141100000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000043485aa000000000b000a401c0000000002001102000000361700000001021131142000000000000069681810000000002000a401c0000000001001102000003671000000000231141102000000000000069681810000000002000a401c000000000100110200000367100000000023114110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000016d70121000000006c00047020000000001200130200000367100000001123004010300000008204b5482b8cb000000018300007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c708ca0000000003034a401c0000000001021102000000379100000010200030042000000000000046485ca0000000183000a401c0000000011001102000000361700000031021131140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000047485ca0000000103000a43000000000011001110000000261700000031021133142000000000000048485ca00000000e3000a43000000000011001110000000261700000031021133142000000000000047485ca00000000c3000a4600000000001100112000000026170000003102113314200000000000016d7012100000000a300047020000000001100130200000367100000001123004010200000000000016d70121000000008300047020000000001100130200000367100000001123004010200000000000016d70121000000006c00047020000000001200130200000367100000001123004010300000008204b5482b8cb000000018300007000000000001100010000002176530000001432150546000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000c708ca0000000003034a401c000000000102110200000037910000001020003004200000000000016c68121000000000300047020000000000100130200000367100000000123004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008204b1482b4cb0000000003000070000000000001000100000021765300000004321505460000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000046485aa0000000003000a401c0000000001001102000000361700000001021131142000000000000044605aa0000000003000a7300000000000100111000000026170000000102133314300000008204b1441b4cb0000000000000a7000000000000000110000002876130000000432150516000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000697354b00000001800004130080000000200011102000006827000000120344114420000000000000497354b00000001800010130080000000200011102000006827000000120314114420000000000000297354b000000018000047300a0000000200011102000006827000000120341114400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000697354b00000001000004130080000000100011102000006827000000120344114420000000000000697354b00000000e00004130080000000100011102000006827000000120344114420000000000000697354b00000000c00004160080000000100011202000006827000000120344114420000000000000497354b00000001800010130080000000200011102000006827000000120314114420000000000000297354b000000018000047300a0000000200011102000006827000000120341114420000000000000697354b00000001800004130080000000200011102000006827000000120344114420000000000000497354b00000001800010130080000000200011102000006827000000120314114420000000000000297354b000000018000047300a0000000200011102000006827000000120341114400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000496b14b00000000000010130080000000000011102000006827000000020314114420000000000000296b14b000000000000047300a0000000000011102000006827000000020341114400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000696b14b0000000000000413008000000000001110200000682700000002034411443000000316a088042b4e8000000000002400300000000000002001000074580120000000360450012000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000897354b00000000600004161c00000000100011220000006817000000120344141420000000000000497354b0000000180000a119c00000000200011120000006817000000120314141420000000000000297354b0000000180000441a000000000200011120000006817000000120341141400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000180000a119c00000000200011120000006817000000120314141420000000000000297354b0000000180000441a000000000200011120000006817000000120341141420000000000000897354b00000001800004119c00000000200011120000006817000000120344141420000000000000897354b00000000a00004119c00000000100011120000006817000000120344141420000000000000a97354b00000000800004119c00000000100011120000006817000000120344141420000000000000897354b00000000600004161c00000000100011220000006817000000120344141420000000000000497354b0000000180000a119c00000000200011120000006817000000120314141420000000000000297354b0000000180000441a000000000200011120000006817000000120341141400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000496b14b0000000000000a119c00000000000011120000006817000000020314141420000000000000296b14b0000000000000441a00000000000001112000000681700000002034114140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000316a088074348500000000000240018000000000000200100007458021000000036045010220000000000000296b14b0000000000000441a0000000000000111200000068170000000203411414000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000497354b0000000060000a162000000000100011220000006817000000120314111420000000000000497354b0000000180000a11980000000020001112000000681700000012031411143000000356a2a0043b86600000001800244000000000000100110000007128043000000136021045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000180000a119800000000200011120000006817000000120314111420000000000000497354b00000000e0000a119800000000300011120000006817000000120314111420000000000000497354b0000000180000a11a000000000200011120000006817000000120314111420000000000000497354b00000000a00018119800000000100021120000006817000000120314111420000000000000497354b0000000080000a119800000000100011120000006817000000120314111420000000000000497354b0000000060000a162000000000100011220000006817000000120314111420000000000000497354b0000000180000a11980000000020001112000000681700000012031411143000000356a2a0043b86600000001800244000000000000100110000007128043000000136021045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000496b14b0000000000000a11980000000000001112000000681700000002031411143000000316a2a0043b46600000000000244000000000000000110000007128043000000036021045200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000496b14b0000000000000a119800000000000011120000006817000000020314111420000000000000496b14b0000000000000a1198000000000000111200000068170000000203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297354b00000000600004461c0000000010001122000000681700000012034111143000000356a21c054386600000001800240100000000000100101000007128053000000136012045220000000000000297354b00000001800004419800000000200011120000006817000000120341111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297354b00000001000004419800000000300011120000006817000000120341111420000000000000297354b00000001800004419800000000200011120000006817000000120341111420000000000000297354b00000001800004419c00000000200011120000006817000000120341111420000000000000297354b00000000a00004419800000000100011120000006817000000120341111420000000000000297354b00000000800004c19800000000100012120000006817000000120341111420000000000000297354b00000000600004461c0000000010001122000000681700000012034111143000000356a21c054386600000001800240100000000000100101000007128053000000136012045220000000000000297354b0000000180000441980000000020001112000000681700000012034111140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000316a21c054346600000000000240100000000000000101000007128053000000036012045220000000000000296b14b00000000000004419800000000000011120000006817000000020341111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000296b14b00000000000004419800000000000011120000006817000000020341111420000000000000296b14b000000000000044198000000000000111200000068170000000203411114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3000000396a2a0043bc6600000035800244000000000002100110000007128043000001136021045200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b0000003420000a419800000002100011120000006817000001420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b0000003420000a419800000002100011120000006817000001420311111420000000000000497b94b0000003420000a419800000002100011120000006817000001420311111420000000000000497b94b0000003420000a419c00000002100011120000006817000001420311111420000000000000497b94b0000001420001a419800000001100021120000006817000001420311111420000000000000497b94b0000001020000ad19800000001100012120000006817000001420311111420000000000000497b94b0000000c20000a469c00000001100011220000006817000001420311111420000000000000497b94b0000003420000a41980000000210001112000000681700000142031111143000000396a2a0043bc660000003580024400000000000210011000000712804300000113602104520000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a2a0043b86600000001800244000000000000100110000007128043000000136021045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000020000a419800000000100011120000006817000000420311111420000000000000497354b0000000020000a419800000000100011120000006817000000420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000020000ac19800000000100012120000006817000000420314111420000000000000497354b0000000020000ac198000000001000121200000068170000004203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297b94b0000003440000a419800000002100011120000006817000001420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297b94b0000003440000a419800000002100011120000006817000001420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297b94b0000003440000a419800000002100011120000006817000001420311111420000000000000297b94b0000003440000a419800000002100011120000006817000001420311111420000000000000297b94b0000003440000a419c00000002100011120000006817000001420311111420000000000000297b94b0000001440001a419800000001100021120000006817000001420311111420000000000000297b94b0000001040000ad19800000001100012120000006817000001420311111420000000000000297b94b0000000c40000a469c0000000110001122000000681700000142031111143000000396a21c0543c6600000035800240100000000002100101000007128053000001136012045220000000000000297b94b0000003440000a41980000000210001112000000681700000142031111140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a21c054386600000001800240100000000000100101000007128053000000136012045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297354b0000000040000a419800000000100011120000006817000000420311111420000000000000297354b0000000040000a419800000000100011120000006817000000420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297354b0000000040000a419800000000100011120000006817000000420311111420000000000000297354b0000000040000a4198000000001000111200000068170000004203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297b94b000000346000047300a0000002300011102000006827000001420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297b94b000000346000047300a0000002300011102000006827000001420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000e97b94b00000020600004130080000001300011102000006827000001420344114420000000000001097b94b0000001c600004130080000001300011102000006827000001420344114420000000000000e97b94b00000018600004168080000001300011202000006827000001420344114420000000000000497b94b00000034600010130080000002300011102000006827000001420314114420000000000000297b94b000000346000047300a000000230001110200000682700000142034111443000000396a088042bce80000000da00240030000000001200200100007458012000001136045001220000000000000497b94b00000034600010130080000002300011102000006827000001420314114420000000000000297b94b000000346000047300a000000230001110200000682700000142034111440000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a088042b8e800000000600240030000000000100200100007458012000000136045001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b00000000600010130080000000300011102000006827000000420314114420000000000000297354b000000006000047300a0000000300011102000006827000000420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297354b000000006000047300a000000030001110200000682700000042034111443000000356a088042b8e8000000006002400300000000001002001000074580120000001360450012000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297b94b000000348000047300a0000002300011102000006827000001420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297b94b000000348000047300a0000002300011102000006827000001420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000697b94b000000218000041300a0000001200011102000006827000001420344114420000000000000697b94b0000001d8000041300a0000001200011102000006827000001420344114420000000000000697b94b000000198000041680a0000001200011202000006827000001420344114420000000000000497b94b00000035800010130080000002200011103000006827000001420314114420000000000000497b94b0000001180000a119800000001200011120000006817000001420314111420000000000000297b94b000000348000047300a0000002300011102000006827000001420341114420000000000000497b94b00000035800010130080000002200011103000006827000001420314114420000000000000297b94b000000348000047300a000000230001110200000682700000142034111440000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a0880c2b8e800000000800240030000000000100200100007458012000000136045001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b00000001800010130080000000200011103000006827000000420314114420000000000000297354b000000008000047300a0000000300011102000006827000000420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297354b000000008000047300a0000000300011102000006827000000420341114420000000000000497354b0000000180000a1198000000002000111200000068170000004203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297b94b000000358000047300a0000002200011103000006827000001420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b00000034a00010130080000002300011102000006827000001420314114400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000697b94b00000021800004130080000001200011102000006827000001420344114420000000000000697b94b0000001d800004130080000001200011102000006827000001420344114420000000000000697b94b00000019800004168080000001200011202000006827000001420344114420000000000000297b94b00000015800004419800000001200011120000006817000001420341111420000000000000297b94b000000358000047300a0000002200011103000006827000001420341114420000000000000297b94b000000358000047300a0000002200011103000006827000001420341114420000000000000497b94b00000034a00010130080000002300011102000006827000001420314114420000000000000297b94b000000358000047300a000000220001110300000682700000142034111440000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a08804638e800000000a00240030000000000100200100007458012000000136045001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b00000000a00010130080000000300011102000006827000000420314114420000000000000297354b000000018000047300a0000000200011103000006827000000420341114400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297354b000000018000047300a0000000200011103000006827000000420341114420000000000000297354b000000018000044198000000002000111200000068170000004203411114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297b94b00000034c0000441a000000002300011120000006817000001420341141400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297b94b00000034c0000441a000000002300011120000006817000001420341141400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b00000034c0000a119c00000002300011120000006817000001420314141420000000000000297b94b00000034c0000441a00000000230001112000000681700000142034114143000000396a0880743c8500000019a00240018000000001200200100007458021000001136045010220000000000000897b94b00000014c00004119c00000001300011120000006817000001420344141420000000000000a97b94b00000010c00004119c00000001300011120000006817000001420344141420000000000000897b94b0000000cc00004169c00000001300011220000006817000001420344141420000000000000497b94b00000034c0000a119c00000002300011120000006817000001420314141420000000000000297b94b00000034c0000441a00000000230001112000000681700000142034114140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a088074388500000000c00240018000000000100200100007458021000000136045010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b00000000c0000a119c00000000300011120000006817000000420314141420000000000000297354b00000000c0000441a00000000030001112000000681700000042034114140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a088074388500000000c00240018000000000100200100007458021000000136045010220000000000000297354b00000000c0000441a0000000003000111200000068170000004203411414000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297b94b00000034e0000441a000000002300011120000006817000001420341141400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297b94b00000034e0000441a000000002300011120000006817000001420341141400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b0000003580000a119c00000002200011130000006817000001420314141420000000000000497b94b0000001d80000a119800000003200011120000006817000001420314111420000000000000297b94b00000034e0000441a000000002300011120000006817000001420341141420000000000000897b94b0000001580000411a000000001200011120000006817000001420344141420000000000000a97b94b0000001180000411a000000001200011120000006817000001420344141420000000000000897b94b0000000d80000416a000000001200011220000006817000001420344141420000000000000497b94b0000003580000a119c00000002200011130000006817000001420314141420000000000000297b94b00000034e0000441a00000000230001112000000681700000142034114140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a0880c4388500000000e00240018000000000100200100007458021000000136045010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000180000a119c00000000200011130000006817000000420314141420000000000000297354b00000000e0000441a000000000300011120000006817000000420341141400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000180000a119800000000200011120000006817000000420314111420000000000000297354b00000000e0000441a0000000003000111200000068170000004203411414000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000297b94b0000003580000441a000000002200011130000006817000001420341141400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b0000003500000a119c00000002300011120000006817000001420314141400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297b94b00000021800004419800000003200011120000006817000001420341111420000000000000297b94b0000003580000441a000000002200011130000006817000001420341141420000000000000297b94b0000003580000441a000000002200011130000006817000001420341141420000000000000897b94b00000015800004119c00000001200011120000006817000001420344141420000000000000a97b94b00000011800004119c00000001200011120000006817000001420344141420000000000000897b94b0000000d800004169c00000001200011220000006817000001420344141420000000000000497b94b0000003500000a119c00000002300011120000006817000001420314141420000000000000297b94b0000003580000441a00000000220001113000000681700000142034114140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a088076388500000001000240018000000000100200100007458021000000136045010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000100000a119c00000000300011120000006817000000420314141420000000000000297354b0000000180000441a000000000200011130000006817000000420341141400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000297354b00000001800004419800000000200011120000006817000000420341111420000000000000297354b0000000180000441a0000000002000111300000068170000004203411414000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3000000396a2a0043bc6600000035800244000000000002100110000007128043000001136021045200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b0000003420000a419800000002100011120000006817000001420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497b94b0000003420000a419800000002100011120000006817000001420311111420000000000000497b94b0000003420000a419800000002100011120000006817000001420311111420000000000000497b94b0000003420000a419c00000002100011120000006817000001420311111420000000000000497b94b0000001420001a419800000001100021120000006817000001420311111420000000000000497b94b0000001020000ad19800000001100012120000006817000001420311111420000000000000497b94b0000000c20000a469c00000001100011220000006817000001420311111420000000000000497b94b0000003420000a41980000000210001112000000681700000142031111143000000396a2a0043bc660000003580024400000000000210011000000712804300000113602104520000000000000000000000000000000000000000000000000000000000000000000000000000000003000000356a2a0043b86600000001800244000000000000100110000007128043000000136021045200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000020000a419800000000100011120000006817000000420311111420000000000000497354b0000000020000a419800000000100011120000006817000000420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000497354b0000000020000ac19800000000100012120000006817000000420314111420000000000000497354b0000000020000ac198000000001000121200000068170000004203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001ae5a401000000006000044320000000001000113200000678100000001234010010300000008016a54543887000000018b00000300000000001100001000001276540000001032104456200000000000002e6094b0000000000034a4198000000000001111200000078910000001230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008e588010000000180034a0198000000001001101200000178400000001234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b401000000010000047300a00000001000111020000678200000001234011100200000000000012e5b40100000000e00004c300a00000001000121020000678200000001234011100200000000000012e5b40100000000c000047600a0000000100011202000067820000000123401110020000000000001ae5a40100000000a000044320000000001000113200000678100000001234010010200000000000008e588010000000180034a019800000000100110120000017840000000123441444020000000000001ae5a401000000006000044320000000001000113200000678100000001234010010300000008016a54543887000000018b00000300000000001100001000001276540000001032104456200000000000002e6094b0000000000034a419800000000000111120000007891000000123000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000495814d0000000000000a4198000000000000111200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008016254543487000000000b00000300000000000100001000001276540000000032104456200000000000008d588010000000000030a019800000000000110120000017840000000023441444000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000492014d000000000b000a7180000000000200111000000062170000000203121214200000000000018d5a401000000000000044320000000000000113200000678100000000234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000012e5b401000000006000044620000000001000112200000678100000001234011010300000008016a5482b8e4000000018b00000180000000001100001000002176540000001032104546200000000000002e6094b0000000000024a4198000000000002111200000078910000001230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008e588010000000180024a019800000000100210120000017840000000123441444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a401000000010000047180a00000001000113020000678200000001234010100200000000000008e588010000000180024a019800000000100210120000017840000000123441444020000000000001ae5a40100000000c000047180a00000001000113020000678200000001234010100200000000000012e5b40100000000a0000441a0000000001000111200000678100000001234011010200000000000012e5b40100000000800004c1a0000000001000121200000678100000001234011010200000000000012e5b401000000006000044620000000001000112200000678100000001234011010300000008016a5482b8e4000000018b00000180000000001100001000002176540000001032104546200000000000002e6094b0000000000024a419800000000000211120000007891000000123000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000495814d0000000000000a419800000000000011120000006817000000020311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000801625482b4e4000000000b00000180000000000100001000002176540000000032104546200000000000008d588010000000000024a0198000000000002101200000178400000000234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018d5a401000000000000047180a00000000000113020000678200000000234010100200000000000012d5b0010000000000000441a0000000000000111200000678100000000234011010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001ae5a401000000006000044320000000001000113200000678100000001234010010300000008011994543887000000018b02400000000000001101000000001273540000001032102456200000000000002e6094b0000000000024a4198000000000002111200000078910000001230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018e588010000000000024a419800000000000211120000017890000000123444444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a401000000010000047180a0000000100011302000067820000000123401010020000000000001ae5a40100000000e00004c180a0000000100012302000067820000000123401010020000000000001ae5a40100000000c000047180a0000000100011302000067820000000123401010020000000000001ae5a40100000000a00004432000000000100011320000067810000000123401001020000000000001ae5a40100000000800004c32000000000100012320000067810000000123401001020000000000001ae5a401000000006000044320000000001000113200000678100000001234010010300000008011994543887000000018b02400000000000001101000000001273540000001032102456200000000000002e6094b0000000000024a419800000000000211120000007891000000123000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000495814d0000000000000a4198000000000000111200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008011994543487000000000b02400000000000000101000000001273540000000032102456200000000000018d5a4010000000000000401a0a00000000000103220000678400000000234010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018d5a401000000000000047180a00000000000113020000678200000000234010100200000000000018d5a401000000000000044320000000000000113200000678100000000234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000012e5b40100000000600004461c000000001000112200000678100000001234011110300000008011994543887000000018b02400000000000001101000000001273540000001032102456200000000000002e6094b0000000000024a4198000000000002111200000078910000001230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018e588010000000000024a4198000000000002111200000178900000001234444440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b401000000010000044198000000003000111200000678100000001234011110200000000000012e5b401000000018000044198000000002000111200000678100000001234011110200000000000012e5b40100000001800004419c000000002000111200000678100000001234011110200000000000012e5b40100000000a000044198000000001000111200000678100000001234011110200000000000012e5b40100000000800004c198000000001000121200000678100000001234011110200000000000012e5b40100000000600004461c000000001000112200000678100000001234011110300000008011994543887000000018b02400000000000001101000000001273540000001032102456200000000000002e6094b0000000000024a419800000000000211120000007891000000123000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000495814d0000000000000a4198000000000000111200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008011994543487000000000b02400000000000000101000000001273540000000032102456200000000000012d5b001000000000000044198000000000000111200000678100000000234011110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d5b001000000000000044198000000000000111200000678100000000234011110200000000000012d5b001000000000000044198000000000000111200000678100000000234011110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000ae5a54d000000006000044320000000001000113200000078160000001230414414300000008011994543887000000018b02400000000000001101000000001273540000001032102456200000000000002e6254d0000000000000441a0a00000000000133220000078960000001230444444000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018e5a54d0000000000000441a0a00000000000133220000078960000001230444444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008e5a54d000000010000047180a00000001000113020000078260000001230414144200000000000008e5a54d00000000e00004c180a00000001000123020000078260000001230414144200000000000008e5a54d00000000c000047180a00000001000113020000078260000001230414144200000000000006e5a54d00000000a000044320000000001000113200000078160000001230414414200000000000006e5a54d00000000800004c32000000000100012320000007816000000123041441420000000000000ae5a54d000000006000044320000000001000113200000078160000001230414414300000008011994543887000000018b02400000000000001101000000001273540000001032102456200000000000002e6254d0000000000000441a0a0000000000013322000007896000000123044444400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000495814d0000000000000a4198000000000000111200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008011994543487000000000b02400000000000000101000000001273540000000032102456200000000000008d5a54c0000000000000401a0a0000000000010322000007846000000023041444400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000492058b0000000000680a718000000000001011100000006218000000002312121420000000000000491858b000000000068104300000000000010111000000061280000000023121124000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf6240b0000003400000441a0a0000001000013322000067890000001123400000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6a40b0000003000000441a0a00000010000133220000678900000011234000000200000000000012f5b80c0000003420000a4198000000021000111200000678100000010234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80c0000003420000a4198000000021000111200000678100000010234111110200000000000012f5b80c0000003420000a4198000000021000111200000678100000010234111110200000000000012f5b80c0000003420000a419c000000021000111200000678100000010234111110200000000000012f5b80c0000001420001a4198000000011000211200000678100000010234111110200000000000012f5b80c0000001020000ad198000000011000121200000678100000010234111110200000000000012f5b80c0000000c20000a469c000000011000112200000678100000010234111110200000000000012f5b80c0000003420000a419800000002100011120000067810000001023411111020000000000001cf6240b0000003400000441a0a0000001000013322000067890000001123400000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae6240b0000000000000441a0a00000000000133220000678900000001234000000200000000000002d6014e0000000000000441a0a00000000000133220000068970000001203444444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b0000000180024a4198000000002002111200000078a10000010230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b8010000003440000a4198000000021000111200000678100000010234111110200000000000008f588010000003580024a0198000000012002101200000178400000014234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008f588010000002180024a7180000000012002111000000178200000014234414140200000000000008f588010000001d80024ad180000000012002121000000178200000014234414140200000000000008f588010000001980024a7180000000012002111000000178200000014234414140200000000000006f58801000000158002504300000000012002111000000278100000014234414410200000000000006f5880100000011800250d30000000001200212100000027810000001423441441020000000000000af588010000000d8002504300000000012002111000000278100000014234414410300000008011994543c87000000358b02400000000000021101000000001273540000011032102456200000000000002f6894b0000000180024a4198000000002002111200000078a10000010230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008011994543887000000018b0240000000000000110100000000127354000000103210245620000000000000495814e0000000180000a4198000000002000111200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b4010000000040000a4198000000001000111200000678100000000234111110200000000000012e5b4010000000040000a4198000000001000111200000678100000000234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b4010000000040000a4198000000001000111200000678100000000234111110200000000000012e5b4010000000040000a4198000000001000111200000678100000000234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b0000000060038a461c000000001002112200000078a10000010230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b801000000346000047300a00000023000111020000678200000010234011100200000000000008f588010000003460038a0620000000011002102200000178400000014234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b801000000206000047300a00000013000111020000678200000010234011100200000000000012f5b8010000001c600004d300a00000013000121020000678200000010234011100200000000000012f5b801000000186000047680a0000001300011202000067820000001023401110020000000000001cf5a401000000146000044320000000011000113200000678100000011234010010200000000000008f588010000003460038a062000000001100210220000017840000001423441444020000000000000af588010000000d8002504300000000012002111000000278100000014234414410300000008014b9482bce4000000346b00000300000000011100001000002176540000014032105546200000000000002f6894b0000000060038a461c000000001002112200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40100000000600004432000000000100011320000067810000000123401001020000000000000495814e0000000060000a461c000000001000112200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008014b5482b8e4000000006b00000300000000001100001000002176540000004032105546200000000000008e588010000000060034a062000000000100210220000017840000000423441444000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000492014e000000006b000a760000000000120011200000006217000000120312121420000000000001ae5a401000000006000044320000000001000113200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b0000000080024ac198000000001002121200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000ef588010000003480024a019800000001100210120000017840000001423441444020000000000000ef588010000003480024a0198000000011002101200000178400000014234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b801000000208000047300a00000013000111020000678200000010234011100200000000000012f5b8010000001c800004d300a00000013000121020000678200000010234011100200000000000012f5b801000000188000047680a0000001300011202000067820000001023401110020000000000001cf5a40100000014800004c32000000001100012320000067810000001123401001020000000000001cf5a40100000011a00004c320000000012000133200000678100000011234010010200000000000012f5b801000000348000047300a00000023000111020000678200000010234011100300000008014b9482bcec000000348b00000300000000011100001000002176540000014032105546200000000000002f6894b0000000080024ac198000000001002121200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40100000000800004c32000000000100012320000067810000000123401001020000000000000495814e0000000080000ac198000000001000121200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008014b5482b8ec000000008b0000030000000000110000100000217654000000403210554620000000000000ee588010000000080024a019800000000100210120000017840000000423441444000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000493014e000000008b000a718000000000120011100000006217000000120312121420000000000001ae5a40100000000800004c320000000001000123200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b00000000a002584198000000001002211200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40100000030a000044320000000021000113200000678100000011234010010200000000000008f5880100000034a002580198000000011002201200000178400000014234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b801000000218000047300a00000012000111030000678200000010234011100200000000000012f5b8010000001d800004d300a00000012000121030000678200000010234011100200000000000012f5b801000000198000047680a00000012000112030000678200000010234011100200000000000006f58801000000158002504300000000012002111000000278100000014234414410200000000000008f5880100000034a002580198000000011002201200000178400000014234414440200000000000012f5b801000000358000047300a00000022000111030000678200000010234011100300000008014b94863ce400000034ab00000300000000011100001000002176540000014032105546200000000000002f6894b00000000a002584198000000001002211200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40100000000a00004432000000000100011320000067810000000123401001020000000000000495814e00000000a000184198000000001000211200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008014b548638e400000000ab00000300000000001100001000002176540000004032105546200000000000008e5880100000000a00258019800000000100220120000017840000000423441444000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000492014e00000000ab00187180000000001200211000000062170000001203121214200000000000012e5b401000000018000044198000000002000111200000678100000000234011110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b0000000180024a419c000000002002111200000078a10000010230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80100000034c0000441a0000000023000111200000678100000010234011010200000000000008f588010000003580024a01a000000001200210120000017840000001423441444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40100000020c000047180a00000011000113020000678200000011234010100200000000000008f588010000003580024a01a0000000012002101200000178400000014234414440200000000000008f588010000001980024a7180000000012002111000000178200000014234414140200000000000012f5b80100000014c0000441a0000000013000111200000678100000010234011010200000000000012f5b80100000010c00004d1a0000000013000121200000678100000010234011010200000000000012f5b8010000000cc0000446a0000000013000112200000678100000010234011010300000008014b94543c8700000034cb00000180000000011100001000001276540000014032105456200000000000002f6894b0000000180024a419c000000002002111200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40100000000c000047180a0000000100011302000067820000000123401010020000000000000495814e0000000180000a419c000000002000111200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008014b5454388700000000cb00000180000000001100001000001276540000004032105456200000000000008e588010000000180024a01a000000000200210120000017840000000423441444000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40100000000c000047180a0000000100011302000067820000000123401010020000000000000491814e00000000cb00104600000000001200112000000061270000001203121124000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b0000000180024a4198000000002002111200000078a10000010230000004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008f5880100000034e0024a0198000000013002101200000178400000014234414440200000000000008f5880100000034e0024a019800000001300210120000017840000001423441444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40100000020e00004c180a0000001100012302000067820000001123401010020000000000001cf5a4010000001da00004c180a00000012000133020000678200000011234010100200000000000012f5b80100000034e0000441a0000000023000111200000678100000010234011010200000000000012f5b80100000014e0000441a0000000013000111200000678100000010234011010200000000000012f5b80100000010e00004d1a0000000013000121200000678100000010234011010200000000000012f5b8010000000ce0000446a0000000013000112200000678100000010234011010300000008014b94543c8c00000034eb00000180000000011100001000001276540000014032105456200000000000002f6894b0000000180024a4198000000002002111200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40100000000e00004c180a0000000100012302000067820000000123401010020000000000000495814e0000000180000a4198000000002000111200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008014b5454388c00000000eb00000180000000001100001000001276540000004032105456200000000000008e5880100000000e0024a019800000000300210120000017840000000423441444000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40100000000e00004c180a0000000100012302000067820000000123401010020000000000000491814e00000000eb00104300000000001200111000000061270000001203121124000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b0000000180024a4198000000002002111200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a401000000310000047180a00000021000113020000678200000011234010100200000000000008f588010000003580024a0198000000012002101200000178400000014234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008f588010000002180024a7180000000012002111000000178200000014234414140200000000000008f588010000003580024a0198000000012002101200000178400000014234414440200000000000012f5b8010000003580000441a0000000022000111300000678100000010234011010200000000000012f5b8010000001580000441a0000000012000111300000678100000010234011010200000000000012f5b80100000011800004d1a0000000012000121300000678100000010234011010200000000000012f5b8010000000d80000446a0000000012000112300000678100000010234011010300000008014b94563c87000000350b00000180000000011100001000001276540000014032105456200000000000002f6894b0000000180024a4198000000002002111200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a401000000010000047180a0000000100011302000067820000000123401010020000000000000495814e0000000180000a4198000000002000111200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008014b54563887000000010b00000180000000001100001000001276540000004032105456200000000000008e588010000000180024a0198000000002002101200000178400000004234414440000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40100000001800004419800000000200011120000067810000000023401111020000000000000491814e000000010b00184300000000001200211000000061270000001203121124000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f6894b0000000180024a4198000000002002111200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a4010000003580000401a0a0000001200010322000067840000001123401000020000000000001af588010000000180024a4198000000002002111200000178a0000001423444444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a401000000218000047180a0000001200011302000067820000001123401010020000000000001cf5a4010000001d800004d180a0000001300012302000067820000001123401010020000000000001cf5a401000000198000047180a0000001200011302000067820000001123401010020000000000001cf5a40100000015800004432000000001200011320000067810000001123401001020000000000001cf5a40100000011800004d32000000001300012320000067810000001123401001020000000000001cf5a4010000000d8000044320000000012000113200000678100000011234010010300000008011994543c87000000358b02400000000000011201000000001273540000010032102456200000000000002f6894b0000000180024a4198000000002002111200000078a1000001023000000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a4010000000000000441a0a0000000000013322000067890000000123400000020000000000000495814e0000000180000a4198000000002000111200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000008011994543887000000018b0240000000000000120100000000127354000000003210245620000000000001ae5a4010000000180000401a0a0000000100010322000067840000000123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a401000000018000047180a0000000200011302000067820000000123401010020000000000001ae5a401000000018000044320000000002000113200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf6240b0000003400000441a0a0000001000013322000067890000001123400000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6a40b0000003000000441a0a00000010000133220000678900000011234000000200000000000012f5b80c0000003420000a4198000000021000111200000678100000010234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80c0000003420000a4198000000021000111200000678100000010234111110200000000000012f5b80c0000003420000a4198000000021000111200000678100000010234111110200000000000012f5b80c0000003420000a419c000000021000111200000678100000010234111110200000000000012f5b80c0000001420001a4198000000011000211200000678100000010234111110200000000000012f5b80c0000001020000ad198000000011000121200000678100000010234111110200000000000012f5b80c0000000c20000a469c000000011000112200000678100000010234111110200000000000012f5b80c0000003420000a419800000002100011120000067810000001023411111020000000000001cf6240b0000003400000441a0a0000001000013322000067890000001123400000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae6240b0000000000000441a0a00000000000133220000678900000001234000000200000000000002d6014e0000000000000441a0a00000000000133220000068970000001203444444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110200000000000012e5b40c0000000020000a4198000000001000111200000678100000000234111110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000295814c00000001c0000a431c000000001000113200000068170000000203111114200000000000012e5b403000000018000101300800000002000111020000678200000001234101100200000000000012e5b403000000018000047300a0000000200011102000067820000000123401110000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000291814b00000001c0000a431c000000001000113200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b403000000010000041300800000001000111020000678200000001234001100200000000000012e5b40300000000e000041300800000001000111020000678200000001234001100200000000000012e5b40300000000c00004160080000000100011202000067820000000123400110020000000000001ae1a40b00000000a000044320000000001000113200000678100000001234010010200000000000012e5b403000000018000047300a0000000200011102000067820000000123401110020000000000000295814c00000001c0000a431c000000001000113200000068170000000203111114200000000000012e5b403000000018000101300800000002000111020000678200000001234101100200000000000012e5b403000000018000047300a0000000200011102000067820000000123401110000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000291814d0000000000000a431c000000000000113200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d5b003000000000000101300800000000000111020000678200000000234101100200000000000012d5b003000000000000047300a00000000000111020000678200000000234011100000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d5b003000000000000041300800000000000111020000678200000000234001100200000000000018d1a40b000000000000044320000000000000113200000678100000000234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000295814c000000006070107300000000001020111000000068210000000203111104200000000000004e1854b0000000180034a7300000000002001111000000078120000001230100014200000000000002e1894b000000018003504300000000002001111000000078120000001230010014000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40300000001800004101c800000001000110220000678300000001234001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e1854b0000000180034a7300000000002001111000000078120000001230100014200000000000002e1894b000000018003504300000000002001111000000078120000001230010014200000000000012e5b40300000001800004101c80000000100011022000067830000000123400100020000000000000295814300000000a07010730000000000102011100000006821000000020311110420000000000000295814300000000807010730000000000102011100000006821000000020311110420000000000000295814c000000006070107300000000001020111000000068210000000203111104200000000000004e1854b0000000180034a7300000000002001111000000078120000001230100014200000000000002e1894b00000001800350430000000000200111100000007812000000123001001400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000291814d0000000000000a431c000000000000113200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004d1854b0000000000030a7300000000000001111000000078120000000230100014200000000000002d1894b0000000000031043000000000000011110000000781200000002300100140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000194b0880743485000000000302400000000000000101000000034570210000000036456102200000000000004958143000000000068104300000000000010111000000068210000000203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000295814c000000006070107300000000001020111000000068210000000203111104200000000000012e5b40300000001800010130080000000200011102000067820000000123410110020000000000001ae1a40b000000018000044320000000002000113200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b403000000018000101300800000002000111020000678200000001234101100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b403000000010000041300800000001000111020000678200000001234001100200000000000012e5b40300000000e000041300800000001000111020000678200000001234001100200000000000012e5b40300000000c00004160080000000100011202000067820000000123400110020000000000000295814300000000a07010730000000000102011100000006821000000020311110420000000000000295814300000000807010730000000000102011100000006821000000020311110420000000000000295814c000000006070107300000000001020111000000068210000000203111104200000000000012e5b40300000001800010130080000000200011102000067820000000123410110020000000000001ae1a40b00000001800004432000000000200011320000067810000000123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000291814d0000000000000a431c000000000000113200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d5b003000000000000101300800000000000111020000678200000000234101100200000000000018d1a40b000000000000044320000000000000113200000678100000000234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d5b00300000000000010130080000000000011102000067820000000023410110010000000000001805092d0000000003000a15a0000000000100112200000006710000000012030003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000295814c00000000607010730000000000102011100000006821000000020311110420000000000001ae1a40b0000000180000a131c00000000200011320000067810000000123410001010000000000001a05052e00000001830004459c00000000210011220000000671000000001230000300000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05052e00000001630004461c000000002100113200000006710000000012300003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b403000000010000041300800000001000111020000678200000001234001100200000000000012e5b40300000000e000041300800000001000111020000678200000001234001100200000000000012e5b40300000000c00004160080000000100011202000067820000000123400110020000000000000295814300000000a07010730000000000102011100000006821000000020311110420000000000000295814300000000807010730000000000102011100000006821000000020311110420000000000000295814c00000000607010730000000000102011100000006821000000020311110420000000000001ae1a40b0000000180000a131c00000000200011320000067810000000123410001010000000000001a05052e00000001830004459c00000000210011220000000671000000001230000300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000291814d0000000000000a431c000000000000113200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018d1a40b0000000000000a131c00000000000011320000067810000000023410001010000000000001805052d00000000030004459c00000000010011220000000671000000001230000300000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001805052d00000000030004459c00000000010011220000000671000000001230000310000000000001805052d00000000030004459c000000000100112200000006710000000012300003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000295814c000000006070107300000000001020111000000068210000000203111104200000000000004e1a54d0000000180000a131c000000002000113200000078160000001230144414200000000000002e1a54d00000001800004432000000000200011320000007816000000123041441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000291814b00000001c0000a431c000000001000113200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e1a54d0000000180000a131c000000002000113200000078160000001230144414200000000000002e1a54d0000000180000443200000000020001132000000781600000012304144143000000254d088074388500000000c30000060000000000110000200006457021000000103645110220000000000000295814300000000a07010730000000000102011100000006821000000020311110420000000000000295814300000000807010730000000000102011100000006821000000020311110420000000000000295814c000000006070107300000000001020111000000068210000000203111104200000000000004e1a54d0000000180000a131c000000002000113200000078160000001230144414200000000000002e1a54d00000001800004432000000000200011320000007816000000123041441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000291814d0000000000000a431c000000000000113200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004d1a54c0000000000000a131c000000000000113200000078160000000230144414200000000000002d1a54c0000000000000443200000000000001132000000781600000002304144140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000254c0880743485000000000300000300000000000100001000064570210000000036451102200000000000004958143000000000068104300000000000010111000000068210000000203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf1a40b00000035800004432000000003200011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001c05092f0000003423000a459c00000002110011220000000671000000301200000320000000000000291814b0000003d80000a431c000000012000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80300000020200004c300a00000011000121020000678200000010234001100200000000000012f5b8030000001c200004c300a00000011000121020000678200000010234001100200000000000012f5b80300000018200004c680a0000001100012202000067820000001023400110020000000000001cf1a40b00000015800004432000000001200011320000067810000001123401001020000000000001cf1a40b00000011800004d32000000001300012320000067810000001123401001020000000000001cf6a40b0000000d8000044320000000012000113200000678100000011234010010200000000000012f5b80300000034200010c30080000002100012103000067820000001023410110020000000000001cf1a40b00000035800004432000000003200011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b00000001800004432000000000200011320000067810000000123401001020000000000000291814e0000000180000a431c000000002000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40300000000200010c30080000000100012103000067820000000023410110020000000000001ae1a40b00000001800004432000000000200011320000067810000000123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05092e0000000023000a459c00000000110011220000000671000000301200000310000000000001a05092e0000000023000ac5a0000000001100122200000006710000003012030003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000001c05052f0000003443000a459c00000002110011220000000671000000301200000300000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001c05052f0000003443000a459c00000002110011220000000671000000301200000320000000000000291814b0000003d80000a431c000000012000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b803000000204000181300800000011000211020000678200000010234001100200000000000012f5b8030000001c4000181300800000011000211020000678200000010234001100200000000000012f5b80300000018400018168080000001100021202000067820000001023400110020000000000000295814300000015807810730000000001202011100000006821000000120311110420000000000000295814300000011807810730000000001202011100000006821000000120311110420000000000000295814d0000000d807810730000000001202011100000006821000000120311110420000000000001cf1a40b0000003580000a131c00000003200011320000067810000001123410001010000000000001c05052f0000003443000a459c00000002110011220000000671000000301200000300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b0000000180000a131c00000000200011320000067810000000123410001020000000000000291814e0000000180000a431c00000000200011320000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05052e0000000043000a459c000000001100112200000006710000003012000003200000000000002e1894b00000001800250430000000000200211100000007812000000023001001400000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05052e0000000043000a459c00000000110011220000000671000000301200000310000000000001a05052e0000000043000a459c000000001100112200000006710000003012000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf6240b00000034600004432000000002100011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000295814d0000003c60000a431c00000001100011320000006817000000120311111420000000000000296014b0000003c60000a431c000000011000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80c000000206000041300800000013000111020000678200000010234001100200000000000012f5b80c0000001c6000041300800000013000111020000678200000010234001100200000000000012f5b80c00000018600004168080000001300011202000067820000001023400110020000000000001cf6240b00000014600004131c00000001100011320000067810000001123400001020000000000001cf6240b00000010600004131c00000001100011320000067810000001123400001020000000000001cf6240b0000000da00004131c00000001200011320000067810000001123400001020000000000001cf6240b0000003460000a131c00000002100011320000067810000001123410001020000000000001cf6240b00000034600004432000000002100011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae6240b00000000600004131c00000000100011320000067810000000123400001020000000000000295814e0000000060000a431c00000000100011320000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae6240b0000000060000a131c00000000100011320000067810000000123410001020000000000001ae6240b000000006000044320000000001000113200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40c000000006000047300a0000000300011102000067820000000023401110020000000000001ae6240b000000006000044320000000001000113200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf1a40b00000034800004c32000000003100012320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf1a40b00000030800004131c00000002100011320000067810000001123400001020000000000000291814b0000003c80000ac320000000011000123200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b803000000218000041300a00000012000111020000678200000010234001100200000000000012f5b8030000001d8000041300a00000012000111020000678200000010234001100200000000000012f5b803000000198000041680a0000001200011202000067820000001023400110020000000000001cf1a40b00000014800004131c00000001100011320000067810000001123400001020000000000000295814300000011807810730000000001202011100000006821000000120311110420000000000000295814d0000003c80000ac32000000001100012320000006817000000120311111420000000000001cf1a40b0000003480000a131c00000002100011320000067810000001123410001020000000000001cf1a40b00000034800004c32000000003100012320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b00000000800004131c00000000100011320000067810000000123400001020000000000000291814e0000000080000ac32000000000100012320000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b0000000080000a131c00000000100011320000067810000000123410001020000000000001ae1a40b00000000800004c320000000001000123200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b403000000008000047300a0000000300011102000067820000000023401110010000000000001a05092e0000000183000a15a0000000002100112200000006710000003012030003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf1a40b00000034a00004432000000002100011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf1a40b00000030a00004131c00000002100011320000067810000001123400001020000000000000291814b0000003ca00018431c000000011000213200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b803000000218000041300800000012000111020000678200000010234001100200000000000012f5b8030000001d8000041300800000012000111020000678200000010234001100200000000000012f5b80300000019800004168080000001200011202000067820000001023400110020000000000000295814300000015807810730000000001202011100000006821000000120311110420000000000001cf1a40b00000010a00004131c00000001100011320000067810000001123400001020000000000000295814d0000003ca00018431c00000001100021320000006817000000120311111420000000000001cf1a40b00000034a00018131c00000003100021320000067810000001123410001020000000000001cf1a40b00000034a00004432000000002100011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b00000000a00004131c00000000100011320000067810000000123400001020000000000000291814e00000000a00018431c00000000100021320000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b00000000a00018131c00000000100021320000067810000000123410001020000000000001ae1a40b00000000a000044320000000001000113200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b403000000018000047300a0000000200011103000067820000000023401110020000000000001ae1a40b00000000a000044320000000001000113200000678100000001234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f1894b00000034c003904600000000021002112000000078120000010230010014000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80300000034c00004101c800000013000110220000678300000010234001000200000000000012f5b80300000034c00004101c80000001300011022000067830000001023400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000295814300000034c0780a760000000002103011200000006821000000120301110420000000000000495814300000034c0781046000000000210301120000000682100000012031011043000000354b0880743c8500000019830240000000000001110100000003457021000001603645610220000000000000295814300000014c07810760000000001102011200000006821000000120311110420000000000000295814300000010c07810760000000001102011200000006821000000120311110420000000000000295814d0000000cc078107600000000011020112000000068210000001203111104200000000000004f1854b00000034c0038a7600000000021002112000000078120000010230100014200000000000002f1894b00000034c0039046000000000210021120000000781200000102300100140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000314b088074388500000000c30240000000000000110100000003457021000000103645610220000000000000291814e00000000c0000a461c00000000300011420000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000295814300000000c0700a760000000000102011200000006821000000120301110420000000000000495814300000000c0701046000000000010201120000000682100000012031011040000000000000000000000000000000000000000000000000000000000000000000000000000000003000000194b088074388500000001830240000000000000110100000003457021000000603645610220000000000000495814300000000c070104600000000001010112000000068210000001203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f1894b00000034e00250430000000002100211100000007812000001023001001400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000495814300000034e078104300000000021030111000000068210000001203101104200000000000012f5b803000000358000041020800000012000110220000678300000010234001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b803000000218000041300800000012000111020000678200000010234001100200000000000012f5b8030000001d8000041300800000012000111020000678200000010234001100200000000000012f5b80300000035800004102080000001200011022000067830000001023400100020000000000000295814300000014e07810c30000000001102012100000006821000000120311110420000000000000295814300000010e07810c30000000001102012100000006821000000120311110420000000000000295814d0000000ce07810c300000000011020121000000068210000001203111104200000000000012f5b803000000358000101300800000022000111020000678200000010234101100200000000000002f1894b00000034e00250430000000002100211100000007812000001023001001400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b00000001800004432000000000200011320000067810000000123401001020000000000000291814e0000000180000a4320000000002000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40300000001800010130080000000200011102000067820000000023410110020000000000000495814300000000e070104300000000001020111000000068210000001203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40300000001800010130080000000200011102000067820000000023410110020000000000000495814300000000e070104300000000001010111000000068210000001203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f1894b0000003500025843000000000210022110000000781200000102300100140000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000029581430000003500780a7300000000021030111000000068210000001203011104200000000000012f5b80300000035800004101c800000012000110220000678300000010234001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b803000000218000041300800000012000111020000678200000010234001100200000000000004958143000000350078184300000000021030211000000068210000001203101104200000000000012f5b80300000035800004101c80000001200011022000067830000001023400100020000000000000295814300000015007818730000000001102021100000006821000000120311110420000000000000295814300000011007818730000000001102021100000006821000000120311110420000000000000295814d0000000d0078187300000000011020211000000068210000001203111104200000000000004f1854b0000003500024a7300000000021002111000000078120000010230100014200000000000002f1894b00000035000258430000000002100221100000007812000001023001001400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b0000000180000a131c00000000200011320000067810000000123410001020000000000000291814e0000000180000a431c0000000020001132000000681700000012031111140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000029581430000000100700a7300000000001020111000000068210000001203011104200000000000004958143000000010070184300000000001020211000000068210000001203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d1812b0000000180700a4300000000002010111000000068120000001203110014200000000000004958143000000010070184300000000001010211000000068210000001203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f1894b00000035800250430000000002200211100000007812000001023001001400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40300000030000004131c80000001000011322000067890000001123400000020000000000000291814b0000003d80000a431c000000014000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004f1854b0000003580024a7300000000022002111000000078120000010230100014200000000000002f1894b0000003580025043000000000220021110000000781200000102300100143000000254b0880743c8500000019c30000068000000001110000200006457021000001603645110220000000000000295814300000015807810730000000001202011100000006821000000120311110420000000000000295814300000011807810730000000001202011100000006821000000120311110420000000000000295814d0000000d8078107300000000012020111000000068210000001203111104200000000000004f1854b0000003580024a7300000000022002111000000078120000010230100014200000000000002f1894b00000035800250430000000002200211100000007812000001023001001400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40300000000000004131c80000000000011322000067890000000123400000020000000000000291814e0000000180000a431c000000004000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e1854b0000000180024a7300000000002002111000000078120000000230100014200000000000002e1894b0000000180025043000000000020021110000000781200000002300100140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000194b0880743885000000018302400000000000001101000000034570210000006036456102200000000000004958143000000018070104300000000002010111000000068210000001203101104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf1a40b00000035800004432000000003200011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001c05092f0000003423000a459c00000002110011220000000671000000301200000320000000000000291814b0000003d80000a431c000000012000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80300000020200004c300a00000011000121020000678200000010234001100200000000000012f5b8030000001c200004c300a00000011000121020000678200000010234001100200000000000012f5b80300000018200004c680a0000001100012202000067820000001023400110020000000000001cf1a40b00000015800004432000000001200011320000067810000001123401001020000000000001cf1a40b00000011800004d32000000001300012320000067810000001123401001020000000000001cf6a40b0000000d8000044320000000012000113200000678100000011234010010200000000000012f5b80300000034200010c30080000002100012103000067820000001023410110020000000000001cf1a40b00000035800004432000000003200011320000067810000001123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae1a40b00000001800004432000000000200011320000067810000000123401001020000000000000291814e0000000180000a431c000000002000113200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b40300000000200010c30080000000100012103000067820000000023410110020000000000001ae1a40b00000001800004432000000000200011320000067810000000123401001000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05092e0000000023000a459c00000000110011220000000671000000301200000310000000000001a05092e0000000023000ac5a0000000001100122200000006710000003012030003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001ae2240b0000000060000a131c00000000100011320000067810000000123410001020000000000001ae2240b0000000180000a131c000000002000113200000678100000001234100010200000000000002e589440000000180034a0198000000001001101200000078410000001230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002e589440000000180034a0198000000001001101200000078410000001230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e5b404000000010000047300a00000001000111020000678200000001234011100200000000000012e5b40400000000e00004c300a00000001000121020000678200000001234011100200000000000012e5b40400000000c000047600a0000000100011202000067820000000123401110020000000000000295814400000000a07010730000000000102011100000006821000000020311110420000000000001ae6240b0000000080000a131c00000000100011320000067810000000123410001020000000000001ae2240b0000000060000a131c00000000100011320000067810000000123410001020000000000001ae2240b0000000180000a131c000000002000113200000678100000001234100010200000000000002e589440000000180034a019800000000100110120000007841000000123001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014d0000000000000a7198000000000000131200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018d2240b0000000000000a131c000000000000113200000678100000000234100010200000000000002d589440000000000030a0198000000000001101200000078410000000230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d589440000000000030a7180000000000001111000000078210000000230010104200000000000018d2240b0000000000000a131c000000000000113200000678100000000234100010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000012e2340b00000000600004161c000000001000112200000678100000001234001010200000000000012e2340b0000000180000a119c000000002000111200000678100000001234101010200000000000002e589440000000180024a019800000000100210120000007841000000123001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014b00000001c0000a719800000000100013120000006817000000020311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a404000000010000047180a00000001000113020000678200000001234010100200000000000002e589440000000180024a0198000000001002101200000078410000001230010004200000000000012e2340b00000001800004119c000000002000111200000678100000001234001010200000000000012e2340b00000000a00004119c000000001000111200000678100000001234001010200000000000012e6340b00000000800004119c000000001000111200000678100000001234001010200000000000012e2340b00000000600004161c000000001000112200000678100000001234001010200000000000012e2340b0000000180000a119c000000002000111200000678100000001234101010200000000000002e589440000000180024a019800000000100210120000007841000000123001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014d0000000000000a7198000000000000131200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d2300b0000000000000a119c000000000000111200000678100000000234101010200000000000002d589440000000000024a0198000000000002101200000078410000000230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018d5a404000000000000047180a00000000000113020000678200000000234010100200000000000012d2300b0000000000000a119c000000000000111200000678100000000234101010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000012e2340b0000000060000a1620000000001000112200000678100000001234101110200000000000012e2340b0000000180000a119800000000200011120000067810000000123410111020000000000001ae5a4040000000180000401a0a0000000100010322000067840000000123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a4040000000180000401a0a00000001000103220000678400000001234010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b0000000180000a1198000000002000111200000678100000001234101110200000000000012e2340b00000000e0000a1198000000003000111200000678100000001234101110200000000000012e2340b0000000180000a11a0000000002000111200000678100000001234101110200000000000012e2340b00000000a000181198000000001000211200000678100000001234101110200000000000012e6340b0000000080000a1198000000001000111200000678100000001234101110200000000000012e2340b0000000060000a1620000000001000112200000678100000001234101110200000000000012e2340b0000000180000a119800000000200011120000067810000000123410111020000000000001ae5a4040000000180000401a0a0000000100010322000067840000000123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014d0000000000000a7198000000000000131200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d2300b0000000000000a1198000000000000111200000678100000000234101110200000000000018d5a4040000000000000401a0a00000000000103220000678400000000234010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012d2300b0000000000000a1198000000000000111200000678100000000234101110200000000000012d2300b0000000000000a1198000000000000111200000678100000000234101110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000295814400000000607010730000000000102011100000006821000000020311110420000000000001ae2240b0000000180000a131c00000000200011320000067810000000123410001010000000000001a05052e00000001840004b19800000000310012120000000671000000001230000300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014b00000001c0000a7198000000001000131200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002e589440000000100024a7180000000001002111000000078210000001230010104200000000000002e5894400000000e0024ac180000000001002121000000078210000001230010104200000000000002e5894400000000c0024a718000000000100211100000007821000000123001010420000000000000295814400000000a07010730000000000102011100000006821000000020311110420000000000000295814c00000000807010730000000000102011100000006821000000020311110420000000000000295814400000000607010730000000000102011100000006821000000020311110420000000000001ae2240b0000000180000a131c00000000200011320000067810000000123410001010000000000001a05052e00000001840004b19800000000310012120000000671000000001230000300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014d0000000000000a7198000000000000131200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000018d2240b0000000000000a131c000000000000113200000678100000000234100010200000000000002d589440000000000024a019800000000000210120000007841000000023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001805052d00000000040004b19800000000010012120000000671000000001230000310000000000001805052d00000000040004b198000000000100121200000006710000000012300003000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002958144000000006070107300000000001020111000000068210000000203111104200000000000004e2254d0000000180000a131c000000002000113200000078160000001230144414200000000000002e5a54d0000000180000401a0a0000000100010322000007846000000123041444400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014b00000001c0000a7198000000001000131200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002e5a54d000000010000047180a00000001000113020000078260000001230414144200000000000002e5a54d00000000e00004c180a00000001000123020000078260000001230414144200000000000002e5a54d00000000c000047180a0000000100011302000007826000000123041414420000000000000295814400000000a07010730000000000102011100000006821000000020311110420000000000000295814c000000008070107300000000001020111000000068210000000203111104200000000000002958144000000006070107300000000001020111000000068210000000203111104200000000000004e2254d0000000180000a131c000000002000113200000078160000001230144414200000000000002e5a54d0000000180000401a0a0000000100010322000007846000000123041444400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000292014d0000000000000a7198000000000000131200000068170000000203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004d2254c0000000000000a131c000000000000113200000078160000000230144414200000000000002d5a54c0000000000000401a0a0000000000010322000007846000000023041444400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000492014b0000000000680a71800000000000101110000000681200000002031010142000000000000029581440000000000680a7300000000000010111000000068210000000203011104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf5a4040000003580000401a0a0000002100010322000067840000001123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001c05092f0000003424000ab19800000003110012120000000671000000301200000320000000000000292014b0000003d80000a719800000001400013120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a404000000218000047180a0000001200011302000067820000001123401010020000000000001cf5a4040000001d800004d180a0000001300012302000067820000001123401010020000000000001cf5a404000000198000047180a0000001200011302000067820000001123401010020000000000000295814400000015807810730000000001202011100000006821000000120311110420000000000000295814d0000001180781073000000000120201110000000682100000012031111042000000000000029581440000000d807810730000000001202011100000006821000000120311110410000000000001c05092f0000003424000ab19800000002110012120000000671000000301200000320000000000001cf5a4040000003580000401a0a0000002100010322000067840000001123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a4040000000180000401a0a0000000100010322000067840000000123401000020000000000000292014e0000000180000a719800000000400013120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05092e0000000024000ab19800000000110012120000000671000000301200000320000000000001ae5a4040000000180000401a0a00000001000103220000678400000001234010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b0000000020000ac198000000001000121200000678100000000234101110200000000000012e2340b0000000020000ac198000000001000121200000678100000000234101110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000001c05052f0000003444000ab19800000003110012120000000671000000301200000300000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001c05052f0000003444000ab19800000002110012120000000671000000301200000320000000000000292014b0000003d80000a7198000000012000131200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002f589440000002180024a7180000000012002111000000078210000010230010104200000000000002f589440000001d80024ad180000000012002121000000078210000010230010104200000000000002f589440000001980024a718000000001200211100000007821000001023001010420000000000000295814400000015807810730000000001202011100000006821000000120311110420000000000000295814d0000001180781073000000000120201110000000682100000012031111042000000000000029581440000000d807810730000000001202011100000006821000000120311110420000000000001cf2240b0000003580000a131c00000003200011320000067810000001123410001010000000000001c05052f0000003444000ab19800000003110012120000000671000000301200000300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae2240b0000000180000a131c00000000200011320000067810000000123410001020000000000000292014e0000000180000a719800000000200013120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05052e0000000044000ab198000000001100121200000006710000003012000003200000000000002e589440000000180024a019800000000200210120000007841000000023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05052e0000000044000ab19800000000110012120000000671000000301200000320000000000001ae2240b0000000180000a131c000000002000113200000678100000001234100010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f589440000003460038a062000000001100210220000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf2240b00000030600004131c00000002100011320000067810000001123400001020000000000000292014b0000003c60000a7620000000011000132200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b804000000206000047300a00000013000111020000678200000010234011100200000000000012f5b8040000001c600004d300a00000013000121020000678200000010234011100200000000000012f5b804000000186000047680a0000001300011202000067820000001023401110020000000000001cf2240b00000014600004131c00000001100011320000067810000001123400001020000000000000295814d0000003c60000a76200000000110001322000000681700000012031111142000000000000029581440000000d807810730000000001202011100000006821000000120311110420000000000001cf2240b0000003460000a131c000000021000113200000678100000011234100010200000000000002f589440000003460038a062000000001100210220000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae2240b00000000600004131c00000000100011320000067810000000123400001020000000000000292014e0000000060000a762000000000100013220000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae2240b0000000060000a131c000000001000113200000678100000001234100010200000000000002e589440000000060034a062000000000100210220000007841000000023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000492014b0000000060700a760000000000101011200000006812000000120310101420000000000001ae2240b0000000060000a131c000000001000113200000678100000001234100010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f5894c0000003480024a019800000001100210120000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000295814d0000003c80000a719800000001100013120000006817000000120311111420000000000000296014b0000003c80000a7198000000011000131200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b80c000000208000047300a00000013000111020000678200000010234011100200000000000012f5b80c0000001c800004d300a00000013000121020000678200000010234011100200000000000012f5b80c000000188000047680a0000001300011202000067820000001023401110020000000000001cf6240b00000014800004131c00000001100011320000067810000001123400001020000000000001cf6240b00000011a00004131c00000001200011320000067810000001123400001020000000000001cf6240b0000000c800004131c00000001100011320000067810000001123400001020000000000001cf6240b0000003480000a131c000000021000113200000678100000011234100010200000000000002f5894c0000003480024a019800000001100210120000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae6240b00000000800004131c00000000100011320000067810000000123400001020000000000000295814e0000000080000a719800000000100013120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae6240b0000000080000a131c000000001000113200000678100000001234100010200000000000002e5894c0000000080024a019800000000100210120000007841000000023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000496014b0000000080700a718000000000101011100000006812000000120310101420000000000001ae6240b0000000080000a131c000000001000113200000678100000001234100010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f5894400000034a00258019800000001100220120000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf2240b00000030a00004131c00000002100011320000067810000001123400001020000000000000292014b0000003ca000187198000000011000231200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f5b804000000218000047300a00000012000111030000678200000010234011100200000000000012f5b8040000001d800004d300a00000012000121030000678200000010234011100200000000000012f5b804000000198000047680a0000001200011203000067820000001023401110020000000000000295814400000015807810730000000001202011100000006821000000120311110420000000000000295814d0000003ca00018719800000001100023120000006817000000120311111420000000000001cf2240b0000000ca00004131c00000001100011320000067810000001123400001020000000000001cf2240b00000034a00018131c000000031000213200000678100000011234100010200000000000002f5894400000034a00258019800000001100220120000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae2240b00000000a00004131c00000000100011320000067810000000123400001020000000000000292014e00000000a00018719800000000100023120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae2240b00000000a00018131c000000001000213200000678100000001234100010200000000000002e5894400000000a00258019800000000100220120000007841000000023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000492014b00000000a07018718000000000101021100000006812000000120310101420000000000000295814400000000a070107300000000001010111000000068210000000203111104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f589440000003580024a01a0000000012002101200000078410000010230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2380b00000034c0000a119c000000023000111200000678100000010234101010200000000000002f589440000003580024a01a0000000012002101200000078410000010230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2380b00000034c0000a119c000000023000111200000678100000010234101010200000000000002f589440000003580024a01a0000000012002101200000078410000010230010004200000000000002f589440000001980024a7180000000012002111000000078210000010230010104200000000000012f2380b00000014c00004119c000000013000111200000678100000010234001010200000000000012f6b80b00000010c00004119c000000013000111200000678100000010234001010200000000000012f2380b0000000cc00004169c000000013000112200000678100000010234001010200000000000012f2380b00000034c0000a119c000000023000111200000678100000010234101010200000000000002f589440000003580024a01a000000001200210120000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40400000000c000047180a0000000100011302000067820000000123401010020000000000000292014e0000000180000a71a0000000002000131200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b00000000c0000a119c000000003000111200000678100000000234101010200000000000002e589440000000180024a01a000000000200210120000007841000000023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40400000000c000047180a0000000100011302000067820000000123401010020000000000000295814400000000c0700a7600000000001010112000000068210000001203011104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f5894400000034e0024a0198000000013002101200000078410000010230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002f5894400000034e0024a0198000000013002101200000078410000010230010004200000000000002f5894400000034e0024a0198000000013002101200000078410000010230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2380b0000003580000a119c000000022000111300000678100000010234101010200000000000012f2380b0000001d80000a1198000000032000111200000678100000010234101110200000000000012f2380b0000003580000a119c000000022000111300000678100000010234101010200000000000012f2380b0000001580000411a0000000012000111200000678100000010234001010200000000000012f6b80b0000001180000411a0000000012000111200000678100000010234001010200000000000012f2380b0000000d80000416a0000000012000112200000678100000010234001010200000000000012f2380b0000003580000a119c000000022000111300000678100000010234101010200000000000002f5894400000034e0024a019800000001300210120000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40400000000e00004c180a0000000100012302000067820000000123401010020000000000000292014e00000000e0000ac198000000003000141200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b0000000180000a119c000000002000111300000678100000000234101010200000000000002e5894400000000e0024a0198000000003002101200000078410000000230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b0000000180000a119800000000200011120000067810000000023410111020000000000000295814400000000e0700ac300000000001010121000000068210000001203011104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000002f589440000003580024a0198000000012002101200000078410000010230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2380b0000003500000a119c000000023000111200000678100000010234101010200000000000002f589440000003580024a0198000000012002101200000078410000010230010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002f589440000002180024a7180000000012002111000000078210000010230010104200000000000002f589440000003580024a0198000000012002101200000078410000010230010004200000000000012f2380b0000003500000a119c000000023000111200000678100000010234101010200000000000012f2380b00000015800004119c000000012000111200000678100000010234001010200000000000012f6b80b00000011800004119c000000012000111200000678100000010234001010200000000000012f2380b0000000d800004169c000000012000112200000678100000010234001010200000000000012f2380b0000003500000a119c000000023000111200000678100000010234101010200000000000002f589440000003580024a019800000001200210120000007841000001023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a404000000010000047180a0000000100011302000067820000000123401010020000000000000292014e0000000180000a7198000000002000131200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b0000000100000a119c000000003000111200000678100000000234101010200000000000002e589440000000180024a019800000000200210120000007841000000023001000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a404000000010000047180a000000010001130200006782000000012340101002000000000000029581440000000100700a7300000000001010111000000068210000001203011104000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf5a4040000003580000401a0a0000001100010322000067840000001123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40400000030000004131ca0000001000011322000067890000001123400000020000000000000292014b0000003d80000a719800000001400013120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a404000000218000047180a0000001200011302000067820000001123401010020000000000001cf5a4040000001d800004d180a0000001300012302000067820000001123401010020000000000001cf5a404000000198000047180a0000001200011302000067820000001123401010020000000000000295814400000015807810730000000001202011100000006821000000120311110420000000000000295814d0000001180781073000000000120201110000000682100000012031111042000000000000029581440000000d8078107300000000012020111000000068210000001203111104200000000000012f2380b0000003580000a119800000002200011120000067810000001023410111020000000000001cf5a4040000003580000401a0a0000001100010322000067840000001123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a40400000000000004131ca0000000000011322000067890000000123400000020000000000000292014e0000000180000a7198000000004000131200000068170000001203111114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b0000000180000a119800000000200011120000067810000000023410111020000000000001ae5a4040000000180000401a0a0000000100010322000067840000000123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a404000000018000047180a00000002000113020000678200000001234010100200000000000012e2340b0000000180000a1198000000002000111200000678100000000234101110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf5a4040000003580000401a0a0000002100010322000067840000001123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001c05092f0000003424000ab19800000003110012120000000671000000301200000320000000000000292014b0000003d80000a719800000001400013120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a404000000218000047180a0000001200011302000067820000001123401010020000000000001cf5a4040000001d800004d180a0000001300012302000067820000001123401010020000000000001cf5a404000000198000047180a0000001200011302000067820000001123401010020000000000000295814400000015807810730000000001202011100000006821000000120311110420000000000000295814d0000001180781073000000000120201110000000682100000012031111042000000000000029581440000000d807810730000000001202011100000006821000000120311110410000000000001c05092f0000003424000ab19800000002110012120000000671000000301200000320000000000001cf5a4040000003580000401a0a0000002100010322000067840000001123401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae5a4040000000180000401a0a0000000100010322000067840000000123401000020000000000000292014e0000000180000a719800000000400013120000006817000000120311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001a05092e0000000024000ab19800000000110012120000000671000000301200000320000000000001ae5a4040000000180000401a0a00000001000103220000678400000001234010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e2340b0000000020000ac198000000001000121200000678100000000234101110200000000000012e2340b0000000020000ac198000000001000121200000678100000000234101110000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000000091b94b0000000040000a431c00000000100011320000006817000000420311111420000000000000091b94b0000000020000a431c00000000100011320000006817000000420311111420000000000000291b94b0000000000000a431c00000000100011320000006817000000420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001800004431c00000000200011320000006817000000420341111420000000000000091b94b0000000180000a13200000000020001132000000681700000042031411143000000394b089a74248500000000c30000060000000000110000200007456021000000106345110220000000000000091b94b00000001800004431c00000000200011320000006817000000420341111420000000000000091b94b0000000180000a132000000000200011320000006817000000420314111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000040000a431c00000000100011320000006817000000420311111420000000000000091b94b0000000020000a431c00000000100011320000006817000000420311111420000000000000291b94b0000000000000a431c00000000100011320000006817000000420311111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b54b00000000000004431c00000000000011320000006817000000020341111420000000000000091b54b0000000000000a13200000000000001132000000681700000002031411140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000354b089874248500000000030000030000000000010000100007456021000000006345110200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b54b0000000000000a431c000000000000113200000068170000000203111114,
  0x20000000000000091b94b0000000040000a431c00000000100011320000006817000000420311111420000000000000091b94b0000000020000a431c0000000010001132000000681700000042031111142000000000000009705ab0000000183000a401c00000000110011020000006731000000102300100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001800004431c00000000200011320000006817000000420341111420000000000000091b94b0000000180000a13200000000020001132000000681700000042031411142000000000000009705ab0000000183000a401c00000000110011020000006731000000102300100420000000000000091b94b00000001800004431c00000000200011320000006817000000420341111420000000000000091b94b0000000180000a132000000000200011320000006817000000420314111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000040000a431c00000000100011320000006817000000420311111420000000000000091b94b0000000020000a431c0000000010001132000000681700000042031111142000000000000009705ab0000000183000a401c00000000110011020000006731000000102300100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b54b00000000000004431c00000000000011320000006817000000020341111420000000000000091b54b0000000000000a13200000000000001132000000681700000002031411140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000354b089274308500000000030000000000000000010000100007456021000000006345210200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b54b0000000000000a431c000000000000113200000068170000000203111114,
  0x200000000000002d1b94b00000000400018401800000000100021120000006817000000420341441420000000000000091b94b0000000020000a431c000000001000113200000068170000004203111114200000000000002d1b94b0000000000000446200000000010001122000000681700000042034144140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009705ab0000000103000a43000000000011001110000000672100000010230011042000000000000009705ab00000000e3000a43000000000011001110000000672100000010230011042000000000000009705ab00000000c3000a4600000000001100112000000067210000001023001104200000000000002d1b94b00000001800004401800000000200011120000006817000000420341441420000000000000091b94b0000000180000a1320000000002000113200000068170000004203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d1b94b00000000400018401800000000100021120000006817000000420341441420000000000000091b94b0000000020000a431c000000001000113200000068170000004203111114200000000000002d1b94b00000000000004462000000000100011220000006817000000420341441400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b54b00000000000004431c00000000000011320000006817000000020341111420000000000000091b54b0000000000000a1320000000000000113200000068170000000203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002c1b54b00000000000004401800000000000011120000006817000000020341441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b54b0000000000000a431c000000000000113200000068170000000203111114,
  0x200000000000004d7012b00000001830000431c00000000110001320000006751000000102310000420000000000000091b94b0000000020000a431c000000001000113200000068170000004203111114200000000000002d1b94b0000000000000a46180000000010001123000000681700000042031144140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009705ab0000000103000a43000000000011001110000000672100000010230011042000000000000009705ab00000000e3000a43000000000011001110000000672100000010230011042000000000000009705ab00000000c3000a4600000000001100112000000067210000001023001104200000000000004d7012b00000001830000431c000000001100013200000067510000001023100004200000000000004d1b94b0000000180000a1018000000002000111200000068170000004203144414000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004d7012b00000001830000431c00000000110001320000006751000000102310000420000000000000091b94b0000000020000a431c000000001000113200000068170000004203111114200000000000002d1b94b0000000000000a4618000000001000112300000068170000004203114414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004c6812b00000000030000431c000000000100013200000067510000000023100004200000000000004c1b54b0000000000000a1018000000000000111200000068170000000203144414000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002c1b54b0000000000000a401800000000000011120000006817000000020311441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b54b0000000000000a431c000000000000113200000068170000000203111114,
  0x20000000000000091bd4b0000000580000a431c00000001400011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000014000113200000068170000041203111114200000000000000e7852b0000003003000a431c00000001010011320000006791000001102300000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b00000035800004431c00000002400011320000006817000004120341111420000000000000091bd4b0000003580000a132000000002400011320000006817000004120314111430000003d4b089c74248500000018030000068000000001110000200007456021000001206345110220000000000000091bd4b00000035800004431c00000002400011320000006817000004120341111420000000000000091bd4b0000003580000a132000000002400011320000006817000004120314111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000980001a431c00000001400021320000006817000004120341111420000000000000091bd4b0000000580000a431c00000001400011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000014000113200000068170000041203111114200000000000000d7052b0000000003000a431c00000000010011320000006791000000102300000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001800004431c00000000400011320000006817000000120341111420000000000000091b94b0000000180000a13200000000040001132000000681700000012031411140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000394b088074188500000001830240000000000000110100000007453021000000306345310200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000180000a431c000000004000113200000068170000001203111114,
  0x20000000000000091bd4b0000000580000a431c00000001200011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000012000113200000068170000041203111114200000000000002e7812b0000003003000a431c0000000101001132000000679100000110230000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009785cb0000002183000a43000000000121001110000000672100000100230011042000000000000009785cb0000001d83000a43000000000121001110000000672100000100230011042000000000000009785cb0000001983000a4680000000012100112000000067210000010023001104200000000000002e1bd4b000000358000044018000000022000111200000068170000041203414414200000000000002e7812b0000003583000a032000000001110010320000006741000001102301000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000980001a431c00000001200021320000006817000004120341111420000000000000091bd4b0000000580000a431c00000001200011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000012000113200000068170000041203111114200000000000002d7012b0000000003000a431c00000000010011320000006791000000102300000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001800004431c00000000200011320000006817000000120341111420000000000000091b94b0000000020000ac320000000001000123200000068170000004203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d1b94b00000001800004401800000000200011120000006817000000120341441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000180000a431c000000002000113200000068170000001203111114,
  0x20000000000000091bd4b0000000580000a431c00000001200011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000012000113200000068170000041203111114200000000000004e7812b00000035830000431c0000000121000132000000675100000110231000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009785cb0000002183000a43000000000121001110000000672100000100230011042000000000000009785cb0000001d83000a43000000000121001110000000672100000100230011042000000000000009785cb0000001983000a4680000000012100112000000067210000010023001104200000000000004e7812b00000035830000431c000000011100013200000067510000011023100004200000000000004e1bd4b0000003580000a101800000002200011120000006817000004120314441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000980000a431c00000001200011320000006817000004120311111420000000000000091bd4b0000000580000a431c00000001200011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000012000113200000068170000041203111114200000000000004d7012b0000000003000a431c000000000100113200000067910000001023000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004d7012b00000001830000431c000000001100013200000067510000001023100004200000000000004d1b94b0000000180000a1018000000002000111200000068170000001203144414000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d1b94b0000000180000a401800000000200011120000006817000000120311441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000180000a431c000000002000113200000068170000001203111114,
  0x20000000000000091bd4b0000000480000ad32000000001100012320000006817000004120314111420000000000000291bd4b0000000080000ac320000000011000123200000068170000041203111114100000000000012f515cb0000003483000410180000000211001112000000067100000300123333030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009785cb0000002083000ac3000000000111001210000000672100000100230011042000000000000009785cb0000001c83000ac3000000000111001210000000672100000100230011042000000000000009785cb0000001883000ac680000000011100122000000067210000010023001104100000000000012f515cb000000348300041018000000021100111200000006710000030012333303200000000000002e7812b0000003583000a032000000002110010320000006741000001102301000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000880000ac32000000001100012320000006817000004120311111420000000000000091bd4b0000000480000ad32000000001100012320000006817000004120314111420000000000000291bd4b0000000080000ac320000000011000123200000068170000041203111114200000000000002d7012b0000000183000a0320000000001100103200000067410000001023010004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000012e515ab000000008300041018000000001100111200000006710000000012333303100000000000012e515ab000000008300041018000000001100111200000006710000000012333303000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000012e515ab00000000830004101800000000110011120000000671000000001233330300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000080000ac320000000001000123200000068170000001203111114,
  0x20000000000000091bd4b00000004a00018d32000000001100022430000006817000004120314111420000000000000291bd4b00000000a00018431c000000011000213200000068170000041203111114100000000000012f511cb00000034a3000410180000000211001112000000067100000300123333030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009785cb00000020a3001843000000000111002110000000672100000100230011042000000000000009785cb0000001ca3001843000000000111002110000000672100000100230011042000000000000009785cb00000018a300184680000000011100212000000067210000010023001104200000000000004e7812b00000035830000431c000000021100013200000067510000011023100004100000000000012f511cb00000034a30004101800000002110011120000000671000003001233330300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b00000008a00018431c00000001100021320000006817000004120311111420000000000000091bd4b00000004a00018d32000000001100022430000006817000004120314111420000000000000291bd4b00000000a00018431c000000011000213200000068170000041203111114200000000000004d7012b00000001830000431c000000001100013200000067510000001023100004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000012e511ab00000000a300041018000000001100111200000006710000000012333303100000000000012e511ab00000000a300041018000000001100111200000006710000000012333303000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000012e511ab00000000a30004101800000000110011120000000671000000001233330300000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000000a00018431c000000001000213200000068170000001203111114,
  0x20000000000000091bd4b00000004c0000a461c0000000130001142000000681700000412031111142000000000000009785cb00000034c3000a401c0000000131001102000000673100000100230010042000000000000009785cb00000034c3000a401c00000001310011020000006731000001002300100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b00000034c00004461c00000002300011420000006817000004120341111420000000000000091bd4b00000034c0000a162000000002300011420000006817000004120314111430000003d4b088074348500000019830240000000000001110100000007453021000001306345310220000000000000091bd4b00000034c00004461c00000002300011420000006817000004120341111420000000000000091bd4b00000034c0000a162000000002300011420000006817000004120314111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b00000008c0000a461c00000001300011420000006817000004120311111420000000000000091bd4b00000004c0000a461c0000000130001142000000681700000412031111142000000000000009785cb00000034c3000a401c0000000131001102000000673100000100230010043000000394b089274348500000000c30000000000000000110000100007456021000000106345210200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000000c00004461c00000000300011420000006817000000120341111420000000000000091b94b00000000c0000a16200000000030001142000000681700000012031411140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000394b088074188500000001830240000000000000110100000007453021000000306345310200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000000c0000a461c000000003000114200000068170000001203111114,
  0x20000000000000091bd4b0000000580000a43200000000120001132000000681700000412031111142000000000000009785cb0000003583000a402000000001210011020000006731000001002300100420000000000000091bd4b00000034e0000a132000000002300011320000006817000004120314111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b00000035800004431c0000000220001143000000681700000412034111142000000000000009785cb0000001d83000a43000000000121001110000000672100000100230011042000000000000009785cb0000003583000a402000000001210011020000006731000001002300100420000000000000091bd4b00000035800004431c00000002200011430000006817000004120341111420000000000000091bd4b00000034e0000a132000000002300011320000006817000004120314111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000980000a432000000001200011320000006817000004120311111420000000000000091bd4b0000000580000a43200000000120001132000000681700000412031111142000000000000009785cb0000003583000a4020000000012100110200000067310000010023001004200000000000002d7012b0000000183000a032000000000110010320000006741000000102301000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001800004431c00000000200011430000006817000000120341111420000000000000091b94b00000000e0000a1320000000003000113200000068170000001203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d1b94b00000001800004401800000000200011120000006817000000120341441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000180000a4320000000002000113200000068170000001203111114,
  0x20000000000000091bd4b0000000580000a431c0000000120001132000000681700000412031111142000000000000009785cb0000003583000a401c00000001210011020000006731000001002300100420000000000000091bd4b00000035000004431c0000000230001132000000681700000412034111140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009785cb0000002183000a43000000000121001110000000672100000100230011042000000000000009785cb0000001d83000a43000000000121001110000000672100000100230011042000000000000009785cb0000003583000a401c00000001210011020000006731000001002300100420000000000000091bd4b00000035000004431c00000002300011320000006817000004120341111420000000000000091bd4b0000003580000a132000000002200011430000006817000004120314111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000980000a431c00000001200011320000006817000004120311111420000000000000091bd4b0000000580000a431c0000000120001132000000681700000412031111142000000000000009785cb0000003583000a401c000000012100110200000067310000010023001004200000000000004d7012b00000001830000431c00000000110001320000006751000000102310000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001000004431c00000000300011320000006817000000120341111420000000000000091b94b0000000180000a1320000000002000114300000068170000001203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d1b94b0000000180000a401800000000200011120000006817000000120311441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000180000a431c000000002000113200000068170000001203111114,
  0x20000000000000091bd4b0000000580000a431c00000001400011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000014000113200000068170000041203111114200000000000000e7852b0000003003000a431c00000001010011320000006791000001102300000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b00000035800004431c00000002400011320000006817000004120341111420000000000000091bd4b0000003580000a132000000002400011320000006817000004120314111430000003d4b089c74248500000018030000068000000001110000200007456021000001206345110220000000000000091bd4b00000035800004431c00000002400011320000006817000004120341111420000000000000091bd4b0000003580000a132000000002400011320000006817000004120314111400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000980001a431c00000001400021320000006817000004120341111420000000000000091bd4b0000000580000a431c00000001400011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000014000113200000068170000041203111114200000000000000d7052b0000000003000a431c00000000010011320000006791000000102300000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001800004431c00000000400011320000006817000000120341111420000000000000091b94b0000000180000a13200000000040001132000000681700000012031411140000000000000000000000000000000000000000000000000000000000000000000000000000000003000000394b088074188500000001830240000000000000110100000007453021000000306345310200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000180000a431c000000004000113200000068170000001203111114,
  0x20000000000000091bd4b0000000580000a431c00000001200011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000012000113200000068170000041203111114200000000000002e7812b0000003003000a431c0000000101001132000000679100000110230000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000009785cb0000002183000a43000000000121001110000000672100000100230011042000000000000009785cb0000001d83000a43000000000121001110000000672100000100230011042000000000000009785cb0000001983000a4680000000012100112000000067210000010023001104200000000000002e1bd4b000000358000044018000000022000111200000068170000041203414414200000000000002e7812b0000003583000a032000000001110010320000006741000001102301000400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091bd4b0000000980001a431c00000001200021320000006817000004120341111420000000000000091bd4b0000000580000a431c00000001200011320000006817000004120311111420000000000000291bd4b0000000180000a431c000000012000113200000068170000041203111114200000000000002d7012b0000000003000a431c00000000010011320000006791000000102300000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b00000001800004431c00000000200011320000006817000000120341111420000000000000091b94b0000000020000ac320000000001000123200000068170000004203141114000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002d1b94b00000001800004401800000000200011120000006817000000120341441400000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000091b94b0000000180000a431c000000002000113200000068170000001203111114,
  0x200000000000012f0a96e000000340000047300a00000021000111020000680270000012304211122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f1a96e000000200000041300800000011000111020000680270000012304221122200000000000012f1a96e0000001c0000041300800000011000111020000680270000012304221122200000000000012f1a96e000000180000041680800000011000112020000680270000012304221122200000000000012f1296e000000340000101300800000021000111020000680270000012304121122200000000000012f0a96e000000340000047300a00000021000111020000680270000012304211122200000000000012f1a96e000000340000041300800000021000111020000680270000012304221122200000000000012f1296e000000340000101300800000021000111020000680270000012304121122200000000000012f0a96e000000340000047300a00000021000111020000680270000012304211122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e1296d000000000000101300800000001000111020000680270000002304121122200000000000002d0396c000000000002447300a00000000002111020000279080000002034144411000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000006d0396c0000000000024413008000000000021110200002790800000020341144113000000396c3a1442b422000000000002400300000000001002001000084572100000000632452210000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000012f0a96e0000003400000441a0000000021000111200000680170000012304211212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f1296e0000003400000a119c000000021000111200000680170000012304121212200000000000012f0a96e0000003400000441a0000000021000111200000680170000012304211212200000000000012f2296e00000034000004119c000000021000111200000680170000012304221212200000000000012f2296e00000014000004119c000000011000111200000680170000012304221212200000000000012f2a96e00000010000004119c000000011000111200000680170000012304221212200000000000012f2296e0000000c000004169c000000011000112200000680170000012304221212200000000000012f1296e0000003400000a119c000000021000111200000680170000012304121212200000000000012f0a96e0000003400000441a0000000021000111200000680170000012304211212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e1296d0000000000000a119c000000001000111200000680170000002304121212200000000000002d0396c0000000000024441a00000000000021112000001790800000020341441410000000000000000000000000000000000000000000000000000000000000000000000000000000003000000396c2154743422000000000002400180000000001002001000084571200000000632452120200000000000004d0396c0000000000024a119c000000000002111200000179080000002034414141000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x30000003d6c199443b8a8000000340002440000000000011001100000081273400000010632012450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f1296e0000003400000a1198000000021000111200000680170000012304121112200000000000012f1296e0000001c00000a1198000000031000111200000680170000012304121112200000000000012f1296e0000003400000a11a0000000021000111200000680170000012304121112200000000000012f1296e0000001400001a1198000000011000211200000680170000012304121112200000000000012f1296e0000001000000a1198000000011000111200000680170000012304121112200000000000012f1296e0000000c00000a16a0000000011000112200000680170000012304121112200000000000012f1296e0000003400000a119800000002100011120000068017000001230412111230000003d6c199443b8a8000000340002440000000000011001100000081273400000010632012450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012e1296d0000000000000a11980000000010001112000006801700000023041211123000000396c199443b4a8000000000002440000000000001001100000081273400000000632012450000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004d0396c0000000000024a1198000000000002111200000179080000002034414441200000000000004d0396c0000000000024a1198000000000002111200000179080000002034414441000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000012f0a96e000000340000044198000000021000111200000680170000012304211112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2296e000000200000041198000000031000111200000680170000012304221112200000000000012f2296e0000001c0000041198000000031000111200000680170000012304221112200000000000012f2296e000000340000041198000000021000111300000680170000012304221112200000000000012f2296e000000140000041198000000011000111200000680170000012304221112200000000000012f2a96e000000100000041198000000011000111200000680170000012304221112200000000000012f2296e0000000c000004169800000001100011230000068017000001230422111230000003d6c1994543887000000340002401000000000011001010000081273500000010632102450200000000000012f0a96e0000003400000441980000000210001112000006801700000123042111120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000396c1994543487000000000002401000000000001001010000081273500000000632102450200000000000002d0396c000000000002444198000000000002111200000179080000002034144441000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008d0396c000000000002441198000000000002111200000179080000002034114441200000000000008d0396c000000000002441198000000000002111200000179080000002034114441000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001301296f0000070400000a4198000000211000111200000680170000122304111112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004f0416c0000070400024a4198000000210002111200000179080000412034444441200000000000004f0416c0000070400024a4198000000210002111200000179080000412034444441200000000000004f0416c0000070400024a419c000000210002111200000179080000412034444441200000000000004f0416c0000028400025c4198000000110002211200000179080000412034444441200000000000004f0416c0000020400024ae198000000110002121200000179080000412034444441200000000000004f0416c0000018400024a471c00000011000311220000017908000041203444444120000000000001301296f0000070400000a41980000002110001112000006801700001223041111123000000416c199443bca800000734000244000000000021100110000008127340000011063201245000000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c199443b8a8000000340002440000000000011001100000081273400000010632012450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000000400024a4198000000010002111200000179080000012034444441200000000000004e03d6c0000000400024a4198000000010002111200000179080000012034444441000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000000400024a4198000000010002111200000179080000012034444441200000000000004e03d6c0000000400024a4198000000010002111200000179080000012034444441000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001300a96f0000070800000a4198000000211000111200000680170000122304111112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002f0416c0000070800024a4198000000210002111200000179080000412034444441200000000000002f0416c0000070800024a4198000000210002111200000179080000412034444441200000000000002f0416c0000070800024a419c000000210002111200000179080000412034444441200000000000002f0416c0000028800025c4198000000110002211200000179080000412034444441200000000000002f0416c0000020800024ae198000000110002121200000179080000412034444441200000000000002f0416c0000018800024a471c0000001100031122000001790800004120344444413000000416c1994543c8700000734000240100000000021100101000008127350000011063210245020000000000001300a96f0000070800000a419800000021100011120000068017000012230411111200000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c1994543887000000340002401000000000011001010000081273500000010632102450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002e03d6c0000000800024a4198000000010002111200000179080000012034444441200000000000002e03d6c0000000800024a4198000000010002111200000179080000012034444441000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002e03d6c0000000800024a4198000000010002111200000179080000012034444441200000000000002e03d6c0000000800024a4198000000010002111200000179080000012034444441000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001301296f0000070c000010130080000023100011102000068027000012230412112200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001301296f0000040c00001c130080000013100021102000068027000012230412112220000000000001301296f0000038c000010130080000013100011102000068027000012230412112220000000000001303a96f0000030c000004170080000013100011202000068027000012230422112220000000000001301296f0000070c000010130080000023100011102000068027000012230412112220000000000001300a96f0000070c0000047300a000002310001110200006802700001223042111223000000416c3a1442bc22000001b8000240030000000012100200100008457210000011063245221020000000000001301296f0000070c000010130080000023100011102000068027000012230412112220000000000001300a96f0000070c0000047300a0000023100011102000068027000012230421112200000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c3a1442b8220000000c0002400300000000011002001000084572100000010632452210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000000c0002501300800000030002111020000279080000012034414411200000000000002e03d6c0000000c0002447300a00000030002111020000279080000012034144411000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000000c000250130080000003000211102000027908000001203441441130000003d6c3a1442b8220000000c0002400300000000011002001000084572100000010632452210000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001300a96f000007100000047300a0000023100011102000068027000012230421112200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001301296f0000043400001c130080000012100021103000068027000012230412112220000000000001301296f000003b4000010130080000012100011103000068027000012230412112220000000000001301a96f000003340000041700a0000012100011202000068027000012230422112220000000000001301296f00000734000010130080000022100011103000068027000012230412112220000000000001301296f0000023400000a119800000012100011120000068017000012230412111220000000000001301296f00000734000010130080000022100011103000068027000012230412112220000000000001301296f00000734000010130080000022100011103000068027000012230412112220000000000001300a96f000007100000047300a0000023100011102000068027000012230421112200000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c19d446b8a1000000000002440300000000001002101000081472a00000010632042250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c000000340002501300800000020002111030000279080000012034414411200000000000002e03d6c000000100002447300a00000030002111020000279080000012034144411000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c000000340002501300800000020002111030000279080000012034414411200000000000004e03d6c0000003400024a1198000000020002111200000179080000012034414441000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001301296f00000714000010130080000023100011102000068027000012230412112200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001301296f0000041400001c130080000013100021102000068027000012230412112220000000000001301296f00000394000010130080000013100011102000068027000012230412112220000000000001301a96f00000334000004170080000012100011202000068027000012230422112220000000000001302296f000002b4000004119800000012100011120000068017000012230422111220000000000001302a96f00000234000004119800000012100011120000068017000012230422111220000000000001301296f00000714000010130080000023100011102000068027000012230412112220000000000001301296f00000714000010130080000023100011102000068027000012230412112220000000000001300a96f000007340000047300a0000022100011103000068027000012230421112200000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c1a1456b882000000000002401300000000001002011000081572a00000010632402250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c000000140002501300800000030002111020000279080000012034414411200000000000002e03d6c000000340002447300a00000020002111030000279080000012034144411000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c000000140002501300800000030002111020000279080000012034414411200000000000008e03d6c000000340002441198000000020002111200000179080000012034114441000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001301296f0000071800000a119c00000023100011120000068017000012230412121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001301296f0000071800000a119c00000023100011120000068017000012230412121220000000000001300a96f0000071800000441a00000002310001112000006801700001223042112123000000416c2154743c2200000338000240018000000012100200100008457120000011063245212020000000000001302296f00000298000004119c00000013100011120000068017000012230422121220000000000001301296f0000021800000a119c00000013100011120000068017000012230412121220000000000001302296f00000198000004171c00000013100011220000068017000012230422121220000000000001301296f0000071800000a119c00000023100011120000068017000012230412121220000000000001300a96f0000071800000441a000000023100011120000068017000012230421121200000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c2154743822000000180002400180000000011002001000084571200000010632452120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000001800024a119c000000030002111200000179080000012034414141200000000000002e03d6c0000001800024441a000000003000211120000017908000001203414414100000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c2154743822000000180002400180000000011002001000084571200000010632452120200000000000004e03d6c0000001800024a119c000000030002111200000179080000012034414141000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001300a96f0000071c00000441a000000023100011120000068017000012230421121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001301296f0000073400000a119c00000022100011130000068017000012230412121220000000000001301296f000003b400000a119800000032100011120000068017000012230412111220000000000001301296f0000073400000a119c00000022100011130000068017000012230412121220000000000001302296f000002b400000411a000000012100011120000068017000012230422121220000000000001301296f0000023400000a119c00000012100011130000068017000012230412121220000000000001302296f000001b4000004172000000012100011220000068017000012230422121220000000000001301296f0000073400000a119c00000022100011130000068017000012230412121220000000000001300a96f0000071c00000441a000000023100011120000068017000012230421121200000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c311476b901000000000002440180000000001002101000082471a00000010632042520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000003400024a119c000000020002111300000179080000012034414141200000000000002e03d6c0000001c00024441a0000000030002111200000179080000012034144141000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000003400024a1198000000020002111200000179080000012034414441200000000000004e03d6c0000003400024a119c000000020002111300000179080000012034414141000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001301296f0000072000000a119c00000023100011120000068017000012230412121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001302296f00000434000004119800000032100011120000068017000012230422111220000000000001302296f000003b4000004119800000032100011120000068017000012230422111220000000000001301296f0000072000000a119c00000023100011120000068017000012230412121220000000000001302296f000002b4000004119c00000012100011120000068017000012230422121220000000000001301296f0000022000000a119c00000013100011120000068017000012230412121220000000000001302296f000001b4000004171c00000012100011220000068017000012230422121220000000000001301296f0000072000000a119c00000023100011120000068017000012230412121220000000000001300a96f0000073400000441a000000022100011130000068017000012230421121200000000000000000000000000000000000000000000000000000000000000000000000000000000030000003d6c315486b8e2000000000002401180000000001002011000082571a00000010632402520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000004e03d6c0000002000024a119c000000030002111200000179080000012034414141200000000000002e03d6c0000003400024441a0000000020002111300000179080000012034144141000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008e03d6c000000340002441198000000020002111200000179080000012034114441200000000000004e03d6c0000002000024a119c000000030002111200000179080000012034414141000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000200078047180a0000001002011302000068902000000230410101120000000000001200a96c0000001c007804d180a0000001002012302000068902000000230410101120000000000001200a96c000000180078047180a0000001002011302000068902000000230410101120000000000001200a96c00000014007804432000000001002011320000068901000000230410110120000000000001200a96c0000003400780401a0a0000001002010322000068904000000230410111120000000000001200a96c0000000c0078044320000000010020113200000689010000002304101101300000009617254543c8700000035800000030000000001110000100000127654000001063210445620000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96e0000000000000441a0a00000000000133220000689070000002304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009616a5454388700000001800000030000000000110000100000127654000000063210445620000000000001200a96c0000000000700401a0a0000000001010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000000070047180a0000000001011302000068902000000230410101120000000000001200a96c000000000070044320000000000010113200000689010000002304101101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000200078047180a0000001002011302000068902000000230410101120000000000001200a96c0000003400780401a0a0000001002010322000068904000000230410111120000000000001200a96c000000180078047180a0000001002011302000068902000000230410101120000000000001200a96c00000014007804432000000001002011320000068901000000230410110120000000000001200a96c00000010007804d32000000001002012320000068901000000230410110120000000000001200a96c0000000c007804432000000001002011320000068901000000230410110130000000961725482bce400000035800000018000000001110000100000217654000001063210454620000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96e0000000000000441a0a00000000000133220000689070000002304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009616a5482b8e400000001800000018000000000110000100000217654000000063210454620000000000001200a96c0000000000700401a0a0000000001010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000000070047180a0000000001011302000068902000000230410101120000000000001a00a56c0000000000700441a0000000000010111200000689010000002304100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000200078047180a0000001002011302000068902000000230410101120000000000001200a96c0000001c007804d180a0000001002012302000068902000000230410101120000000000001200a96c000000180078047180a0000001002011302000068902000000230410101120000000000001200a96c00000014007804432000000001002011320000068901000000230410110120000000000001200a96c00000010007804d32000000001002012320000068901000000230410110120000000000001200a96c0000000c0078044320000000010020113200000689010000002304101101300000009611994543c8700000035800240000000000001110100000000127354000001063210245620000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96e0000000000000441a0a0000000000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000961199454388700000001800240000000000000110100000000127354000000063210245620000000000001200a96c0000000000700401a0a0000000001010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000000070047180a0000000001011302000068902000000230410101120000000000001200a96c000000000070044320000000000010113200000689010000002304101101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a56c00000020007804419800000003004011120000068901000000230410000120000000000001c00a56c00000034007804419800000002003011120000068901000000230410000120000000000001c00a56c00000034007804419c00000002003011120000068901000000230410000120000000000001c00a56c00000014007804419800000001002011120000068901000000230410000120000000000001c00a56c00000010007804d19800000001002012120000068901000000230410000120000000000001c00a56c0000000c007804469c000000010020112200000689010000002304100001300000009611994543c8700000035800240000000000001110100000000127354000001063210245620000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96e0000000000000441a0a0000000000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000961199454388700000001800240000000000000110100000000127354000000063210245620000000000001a00a56c00000000007004419800000000002011120000068901000000230410000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001a00a56c00000000007004419800000000003011120000068901000000230410000120000000000001a00a56c000000000070044198000000000010111200000689010000002304100001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000200078047180a0000001002011302000068902000000230410101120000000000001200a96c0000001c007804d180a0000001002012302000068902000000230410101120000000000001200a96c000000180078047180a0000001002011302000068902000000230410101120000000000001200a96c00000014007804432000000001002011320000068901000000230410110120000000000001200a96c00000010007804d32000000001002012320000068901000000230410110120000000000001200a96c0000000c0078044320000000010020113200000689010000002304101101300000009611994543c8700000035800240000000000001110100000000127354000001063210245620000000000001206296d0000003c00000441a0a0000001000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96e0000000000000441a0a0000000000013322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000961199454388700000001800240000000000000110100000000127354000000063210245620000000000001200a96c0000000000700401a0a0000000001010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000000070047180a0000000001011302000068902000000230410101120000000000001200a96c000000000070044320000000000010113200000689010000002304101101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001206296e0000080400000441a0a0000011000013322000068907000001230411111120000000000001206a96c0000080400000441a0a0000011000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e06a56c0000070400800a419800000021003011120000068901000001230400000120000000000001e06a56c0000070400800a419800000021003011120000068901000001230400000120000000000001e06a56c0000070400800a419c00000021003011120000068901000001230400000120000000000001e06a56c0000028400801c419800000011002021120000068901000001230400000120000000000001e06a56c0000020400800ae19800000011002012120000068901000001230400000120000000000001e06a56c0000018400800a471c000000110020112200000689010000012304000001200000000000013063d6d0000070400000a419800000021010011120000067910000010203411111020000000000001f06a56c0000070000000441a0a00000100100133220000679a0000011203400000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6a56c0000000000000441a0a00000000100133220000679a0000001203400000020000000000001206296f0000000400000441a0a0000001000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c06a56c0000000400780a419800000001002011120000068901000001230400000120000000000001c06a56c0000000400780a419800000001002011120000068901000001230400000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c06a56c0000000400780a419800000001003011120000068901000001230400000120000000000001c06a56c0000000400780a4198000000010010111200000689010000012304000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200000000000013063d610000070800000a419800000021010011120000067910000010203411111020000000000001200a96c0000080800001a41a0a0000011000024433000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a56c0000070800800a419800000021003011120000068901000001230400000120000000000001e00a56c0000070800800a419800000021003011120000068901000001230400000120000000000001e00a56c0000070800800a419c00000021003011120000068901000001230400000120000000000001e00a56c0000028800801c419800000011002021120000068901000001230400000120000000000001e00a56c0000020800800ae19800000011002012120000068901000001230400000120000000000001e00a56c0000018800800a471c00000011002011220000068901000001230400000130000000961199454408700000735800240000000000021110100000000127354000011063210245620000000000001206296e0000080800001a41a0a00000110000244330000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009611994543c8700000035800240000000000001110100000000127354000001063210245620000000000001200a96f0000000800001a41a0a0000001000024433000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a56c0000000800780a419800000001002011120000068901000001230400000120000000000001c00a56c0000000800780a419800000001002011120000068901000001230400000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a56c0000000800780a419800000001003011120000068901000001230400000120000000000001c00a56c0000000800780a4198000000010010111200000689010000012304000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a56c0000070c0080047300a0000023003011102000068902000001230410001120000000000001200a96c0000080c0000044320a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a56c0000040c0080047300a0000013002011102000068902000001230410001120000000000001200a96c0000070c0080040320a00000130020103220000689040000012304101111200000000000013063d610000030c0000047700a0000013010011202000067920000010203401110020000000000001f0625610000028c000004432000000011010011320000067910000011203401001020000000000001e00a56c0000070c0080047300a0000023003011102000068902000001230410001120000000000001200a96c000001b40080044320000000140020113200000689010000012304101101300000009614bd482c0e40000070d800000030000000011110000100000217654000014063210554620000000000001206296e0000080c0000044320a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf625610000000c000004432000000001010011320000067910000001203401001020000000000001200a96f0000000c0000044320a00000030000133220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009614b9482bce40000000d800000030000000001110000100000217654000004063210554620000000000001c00a56c0000000c0078047300a0000003002011102000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a56c0000000c0078047300a0000003001011102000068902000001230410001120000000000001200a96c0000000c0078044320000000010010113200000689010000002304101101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a56c000007100080047300a0000023003011102000068902000001230410001120000000000001200a96c0000081000000471a0a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a56c000004100080047300a0000013002011102000068902000001230410001120000000000001200a96c0000071000800401a0a00000130020103220000689040000012304101111200000000000013063d61000003100000047700a0000013010011202000067920000010203401110020000000000001f06256100000290000004d32000000011010012320000067910000011203401001020000000000001f0625610000073400000401a0a0000021010010322000067940000011203401000020000000000001e00a56c000007100080047300a00000230030111020000689020000012304100011300000009614bd482c0ed00000711800000030000000011110000100000217654000014063210554620000000000001206296e0000081000000471a0a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6256100000010000004d32000000001010012320000067910000001203401001020000000000001200a96f0000001000000471a0a00000030000133220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009614b9482bced00000011800000030000000001110000100000217654000004063210554620000000000001c00a56c000000100078047300a0000003002011102000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a56c000000100078047300a0000003001011102000068902000001230410001120000000000001cf6256100000010000004d320000000010100123200000679100000012034010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f06256100000694000004432000000021010011320000067910000011203401001020000000000001200a96c000008340000047320a0000012000013323000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a56c000004340080047300a0000012002011103000068902000001230410001120000000000001200a96c000007340080040320a00000120020103230000689040000012304101111200000000000013063d61000003340000047700a0000012010011203000067920000010203401110020000000000001e00a56c000002b4008004419800000012002011120000068901000001230410000120000000000001e00a56c000007340080047300a0000022003011103000068902000001230410001120000000000001e00a56c000007340080047300a00000220030111030000689020000012304100011300000009614bd486c0e400000715800000030000000011110000100000217654000014063210554620000000000001206296e000008340000047320a0000012000013323000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6256100000014000004432000000001010011320000067910000001203401001020000000000001200a96f000000340000047320a00000020000133230000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009614b9486bce400000015800000030000000001110000100000217654000004063210554620000000000001c00a56c000000340078047300a0000002002011103000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a56c000000340078047300a0000002001011103000068902000001230410001120000000000001c00a56c000000340078044198000000020010111200000689010000012304100001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a56c0000071800800441a000000023003011120000068901000001230410010120000000000001200a96c0000081800000441a0a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f062561000004180000047180a0000011010011302000067920000011203401010020000000000001e00a56c0000071800800441a000000023003011120000068901000001230410010120000000000001200a96c000003340080047180a00000140020113020000689020000012304101011200000000000013063d610000029800000441a000000013010011120000067910000010203401101020000000000001200a96c0000071800800401a0a00000130020103220000689040000012304101111200000000000013063d61000001980000044720000000130100112200000679100000102034011010300000009614bd454408700000719800000018000000011110000100000127654000014063210545620000000000001206296e0000081800000441a0a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf62561000000180000047180a0000001010011302000067920000001203401010020000000000001200a96f0000001800000441a0a00000030000133220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009614b94543c8700000019800000018000000001110000100000127654000004063210545620000000000001c00a56c0000001800780441a000000003002011120000068901000001230410010100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200a96c000000180078047180a0000001001011302000068902000000230410101120000000000001c00a56c0000001800780441a0000000030010111200000689010000012304100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a56c0000071c00800441a000000023003011120000068901000001230410010120000000000001200a96c0000081c00000441a0a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f0625610000041c000004d180a0000011010012302000067920000011203401010020000000000001f0625610000073400000401a0a0000021010010322000067940000011203401000020000000000001e00a56c0000071c00800441a0000000230030111200000689010000012304100101200000000000013063d610000029c00000441a000000013010011120000067910000010203401101020000000000001200a96c0000071c00800401a0a00000130020103220000689040000012304101111200000000000013063d610000019c0000044720000000130100112200000679100000102034011010300000009614bd454408d0000071d800000018000000011110000100000127654000014063210545620000000000001206296e0000081c00000441a0a0000013000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf625610000001c000004d180a0000001010012302000067920000001203401010020000000000001200a96f0000001c00000441a0a00000030000133220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009614b94543c8d0000001d800000018000000001110000100000127654000004063210545620000000000001c00a56c0000001c00780441a000000003002011120000068901000001230410010100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf625610000001c000004d180a0000001010012302000067920000001203401010020000000000001c00a56c0000001c00780441a0000000030010111200000689010000012304100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f062561000006a00000047180a0000021010011302000067920000011203401010020000000000001200a96c0000083400000441a0a0000012000013332000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a56c00000434008004419800000032004011120000068901000001230410000120000000000001e00a56c0000073400800441a000000022003011130000068901000001230410010120000000000001e00a56c0000073400800441a0000000220030111300000689010000012304100101200000000000013063d61000002b400000441a000000012010011130000067910000010203401101020000000000001200a96c0000073400800401a0a00000120020103320000689040000012304101111200000000000013063d61000001b40000044720000000120100112300000679100000102034011010300000009614bd456c08700000721800000018000000011110000100000127654000014063210545620000000000001206296e0000083400000441a0a0000012000013332000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf62561000000200000047180a0000001010011302000067920000001203401010020000000000001200a96f0000003400000441a0a00000020000133320000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009614b9456bc8700000021800000018000000001110000100000127654000004063210545620000000000001c00a56c0000003400780441a000000002002011130000068901000001230410010100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a56c00000034007804419800000002003011120000068901000001230410000120000000000001c00a56c0000003400780441a0000000020010111300000689010000012304100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f0625610000068000000441a0a00000100100133220000679a0000011203400000020000000000001200a96c0000083400000441a0a0000014000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f062561000004340000047180a0000012010011302000067920000011203401010020000000000001f0625610000073400000401a0a0000011010010322000067940000011203401000020000000000001f062561000003340000047180a0000012010011302000067920000011203401010020000000000001f062561000002b4000004432000000012010011320000067910000011203401001020000000000001f0625610000073400000401a0a0000011010010322000067940000011203401000020000000000001f062561000001b4000004432000000012010011320000067910000011203401001030000000961199454408700000735800240000000000011210100000000127354000010063210245620000000000001206296e0000083400000441a0a0000014000013322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf625610000000000000441a0a00000000100133220000679a0000001203400000020000000000001200a96f0000003400000441a0a00000040000133220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000009611994543c8700000035800240000000000001210100000000127354000000063210245620000000000001cf625610000003400000401a0a0000001010010322000067940000001203401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf62561000000340000047180a0000002010011302000067920000001203401010020000000000001cf62561000000340000044320000000020100113200000679100000012034010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001202296c0000003400780401a0a0000001002010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c0000003c000004131ca000000100001132200006890700000023041111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000120629640000003400780a131c00000002003011320000068901000000230401110120000000000001202296c0000001c007804d180a0000001002012302000068902000000230410101120000000000001202296c000000180078047180a0000001002011302000068902000000230410101120000000000001cf2256c0000001400001a131c00000001010021320000067910000001203410001020000000000001206296d0000003c000004131ca000000100001132200006890700000023041111112000000000000120629640000000c00780a131c0000000100201132000006890100000023040111012000000000000120629640000003400780a131c00000002003011320000068901000000230401110120000000000001202296c0000003400780401a0a0000001002010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296e00000000000004131ca0000000000011322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae2256c0000000000000a131c00000000010011320000067910000000203410001020000000000001202296c0000000000700401a0a0000000001010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c000000000070047180a000000000101130200006890200000023041010112000000000000120629640000000000700a131c000000000010113200000689010000002304011101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001202296c000000340078047180a0000002003011302000068902000000230410101100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c0000003c000004131ca0000001000011322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c0625640000003400780a119c00000002003011120000068901000000230401010120000000000001202296c0000003400780401a0a00000010020103220000689040000002304101111200000000000012f2396c00000034000004119c00000002010011120000067910000001203400101020000000000001206296400000014007804131c00000001002011320000068901000000230411110120000000000001206296d00000010007804131c0000000100201132000006890100000023041111012000000000000120629640000000c007804131c00000001002011320000068901000000230411110120000000000001c0625640000003400780a119c00000002003011120000068901000000230401010120000000000001202296c000000340078047180a0000002003011302000068902000000230410101100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296e00000000000004131ca0000000000011322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001a0625640000000000700a119c00000000002011120000068901000000230401010120000000000001202296c0000000000700401a0a0000000001010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c000000000070047180a0000000001011302000068902000000230410101120000000000001a0625640000000000700a119c000000000010111200000689010000002304010101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001cf625640000003400000401a0a0000001010010322000067940000001203401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c0000003c000004131ca0000001000011322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c0625640000003400780a119800000002003011120000068901000000230401000120000000000001c0625640000001c00780a119800000003004011120000068901000000230401000120000000000001c0625640000003400780a11a000000002003011120000068901000000230401000120000000000001206296400000014007804131c00000001002011320000068901000000230411110120000000000001206296d00000010007804131c0000000100201132000006890100000023041111012000000000000120629640000000c007804131c00000001002011320000068901000000230411110120000000000001c0625640000003400780a119800000002003011120000068901000000230401000120000000000001cf625640000003400000401a0a0000001010010322000067940000001203401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296e00000000000004131ca0000000000011322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001a0625640000000000700a119800000000002011120000068901000000230401000120000000000001ae625640000000000000401a0a0000000010010322000067940000000203401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001a0625640000000000700a119800000000003011120000068901000000230401000120000000000001a0625640000000000700a1198000000000010111200000689010000002304010001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000014e5a5e100000034800004c19800000003110012120000006701000000012310000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c0000003c000004131ca00000010000113220000689070000002304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2396c000000200000041198000000030100111200000679100000012034001110200000000000012f2396c0000001c0000041198000000030100111200000679100000012034001110200000000000012f2396c00000034000004119800000002010011130000067910000001203400111020000000000001206296400000014007804131c00000001002011320000068901000000230411110120000000000001206296d00000010007804131c0000000100201132000006890100000023041111012000000000000120629640000000c007804131c00000001002011320000068901000000230411110120000000000001cf2256c0000003400000a131c000000020100113200000679100000012034100010100000000000014e5a5e100000034800004c19800000003110012120000006701000000012310000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296e00000000000004131ca0000000000011322000068907000000230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001ae2256c0000000000000a131c000000000100113200000679100000002034100010100000000000014d5a5c100000000800004c19800000000110012120000006701000000012310000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001a06256400000000007004119800000000003011120000068901000000230411000120000000000001a062564000000000070041198000000000010111200000689010000002304110001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001202296c0000003400780401a0a0000001002010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c0000003c000004131ca00000010000113220000689070000002304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000025ca389862910d0000003c000000118000000001010001100006259017000000320642151220000000000001202296c0000001c007804d180a0000001002012302000068902000000230410101120000000000001202296c000000180078047180a0000001002011302000068902000000230410101120000000000001206296400000014007804131c00000001002011320000068901000000230411110120000000000001206296d00000010007804131c0000000100201132000006890100000023041111012000000000000120629640000000c007804131c0000000100201132000006890100000023041111012000000000000120629640000003400780a131c00000002003011320000068901000000230401110120000000000001202296c0000003400780401a0a0000001002010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296e00000000000004131ca000000000001132200006890700000023041111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000120629640000000000700a131c00000000002011320000068901000000230401110120000000000001202296c0000000000700401a0a0000000001010322000068904000000230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c000000000070047180a000000000101130200006890200000023041010112000000000000120629640000000000700a131c000000000010113200000689010000002304011101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000014f5a6020000070480000ac19800000031110012120000006701000001012300000120000000000001202296c00000804000004d1a0a00000110000123220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000014f5a6020000070480000ac19800000021110012120000006701000001012300000120000000000001e0625640000038400800ad19800000031004012120000068901000001230401000120000000000001202296c000003040080047180a00000110020113020000689020000012304101011100000000000014f5a6020000028480001cc19800000011110022120000006701000001012300000120000000000001206296e00000804000004d1a0a0000011000012322000068907000001230411111120000000000001206296400000184008004d320000000110020123200000689010000012304111101100000000000014f5a6020000070480000ac19800000021110012120000006701000001012300000120000000000001f0625640000073400000401a0a0000021010010322000067940000011203401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf625640000003400000401a0a0000001010010322000067940000001203401000020000000000001202296f00000004000004d1a0a00000010000123220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000014e5a5e20000000480000ac198000000011100121200000067010000010123000001100000000000014e5a5e20000000480000ac198000000011100121200000067010000010123000001000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000014e5a5e20000000480000ac19800000001110012120000006701000001012300000120000000000001c0625640000000400780ad198000000010010121200000689010000012304010001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000014f5a6010000070880000ac19800000021110012120000006701000001012300000120000000000001202296c0000080800001a131ca00000110000213230000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000014f5a6010000070880000ac19800000021110012120000006701000001012300000120000000000001e0625640000038800800a119800000031004011120000068901000001230401000120000000000001202296c0000030800801a7180a00000110020214030000689020000012304101011100000000000014f5a6010000028880001cc19800000011110022120000006701000001012300000120000000000001206296e0000080800001a131ca000001100002132300006890700000123041111112000000000000120629640000018800801a131c00000011002021320000068901000001230411110120000000000001f02256c0000073400000a131c000000320100113200000679100000112034100010100000000000014f5a6010000070880000ac19800000031110012120000006701000001012300000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf2256c0000003400000a131c00000002010011320000067910000001203410001020000000000001202296f0000000800001a131ca00000010000213230000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000014e5a5e10000000880000ac198000000011100121200000067010000010123000001100000000000014e5a5e10000000880000ac198000000011100121200000067010000010123000001000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000014e5a5e10000000880000ac19800000001110012120000006701000001012300000120000000000001c0625640000000800780a1198000000010010111200000689010000012304010001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f02256c0000068c000004131c00000021010011320000067910000011203400001020000000000001202296c0000080c000004131ca0000013000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f02256c0000070c00000a131c00000021010011320000067910000011203410001020000000000001202296c0000070c0080040320a00000130020103220000689040000012304101111200000000000013063d640000030c0000047700a0000013010011202000067920000010203401110020000000000001f02256c0000028c000004131c00000011010011320000067910000011203400001020000000000001206296e0000080c000004131ca00000130000113220000689070000012304111111200000000000012062964000001b4008004131c00000014002011320000068901000001230411110120000000000001f02256c0000070c00000a131c00000021010011320000067910000011203410001020000000000001e02256c0000070c0080047300a0000023003011102000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf2256c0000000c000004131c00000001010011320000067910000001203400001020000000000001202296f0000000c000004131ca0000003000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf2256c0000000c00000a131c00000001010011320000067910000001203410001020000000000001c02256c0000000c0078047300a0000003002011102000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c02256c0000000c0078047300a000000300101110200006890200000123041000112000000000000120629640000000c00780a131c000000010010113200000689010000002304011101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001206296e00000810000004131ca0000013000011322000068907000001230411111120000000000001206a96c00000810000004131ca0000013000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f06a56c0000071000000a131c00000021010011320000067910000011203410001020000000000001206a96c0000071000800401a0a00000130020103220000689040000012304101111200000000000013063d6d000003100000047700a0000013010011202000067920000010203401110020000000000001f06a56c00000290000004131c00000011010011320000067910000011203400001020000000000001f06a56c00000700000004131ca00000100100113220000679a0000011203400000020000000000001f06a56c00000190000004131c00000011010011320000067910000011203400001020000000000001f06a56c0000071000000a131c00000021010011320000067910000011203410001020000000000001e06a56c000007100080047300a0000023003011102000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6a56c00000010000004131c00000001010011320000067910000001203400001020000000000001206296f00000010000004131ca0000003000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6a56c0000001000000a131c00000001010011320000067910000001203410001020000000000001c06a56c000000100078047300a0000003002011102000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c06a56c000000100078047300a0000003001011102000068902000001230410001120000000000001cf6a56c0000001000000a131c000000010100113200000679100000012034100010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f02256c00000694000004131c00000021010011320000067910000011203400001020000000000001202296c00000834000004131ca0000012000011323000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f02256c0000071400001a131c00000031010021320000067910000011203410001020000000000001e062564000003b4008004119800000032004011120000068901000001230411000120000000000001e06256400000734008004119800000022003011130000068901000001230411000120000000000001e062564000002b4008004119800000012002011120000068901000001230411000120000000000001206296e00000834000004131ca0000012000011323000068907000001230411111120000000000001f02256c00000194000004131c00000011010011320000067910000011203400001020000000000001f02256c0000071400001a131c00000031010021320000067910000011203410001020000000000001e02256c000007340080047300a0000022003011103000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf2256c00000014000004131c00000001010011320000067910000001203400001020000000000001202296f00000034000004131ca0000002000011323000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf2256c0000001400001a131c00000001010021320000067910000001203410001020000000000001c02256c000000340078047300a0000002002011103000068902000001230410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c06256400000034007804119800000002003011120000068901000001230411000120000000000001c062564000000340078041198000000020010111200000689010000012304110001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e0625640000071800800a119c00000023003011120000068901000001230401010120000000000001202296c00000818000004119ca0000013000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e0625640000071800800a119c00000023003011120000068901000001230401010120000000000001202296c0000071800800401a0a0000013002010322000068904000001230410111120000000000001202296c000003340080047180a00000140020113020000689020000012304101011200000000000013023d6c0000029800001c119c00000013010021120000067910000010203410101020000000000001206296e00000818000004119ca00000130000113220000689070000012304111111200000000000013023d6c00000198000004171c00000013010011220000067910000010203400101020000000000001e0625640000071800800a119c00000023003011120000068901000001230401010120000000000001202296c0000071800800401a0a0000013002010322000068904000001230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf62564000000180000047180a0000001010011302000067920000001203401010020000000000001202296f00000018000004119ca00000030000113220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2396c0000001800000a119c00000003010011120000067910000000203410101020000000000001202296c000000180078047180a0000001002011302000068902000000230410101100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001202296c000000180078047180a0000001001011302000068902000000230410101120000000000001c0625640000001800780a119c000000030010111200000689010000012304010101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001202296c0000071c00800401a0a0000013002010322000068904000001230410111120000000000001202296c0000083400000411a0a0000012000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e0625640000073400800a119c00000022003011130000068901000001230401010120000000000001e062564000003b400800a119800000032004011120000068901000001230401000120000000000001e0625640000073400800a119c000000220030111300000689010000012304010101200000000000013023d6c000002b400001c119c00000012010021130000067910000010203410101020000000000001206296e0000083400000411a0a00000120000113220000689070000012304111111200000000000013023d6c000001b4000004172000000012010011220000067910000010203400101020000000000001e0625640000073400800a119c00000022003011130000068901000001230401010120000000000001202296c0000071c00800401a0a0000013002010322000068904000001230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf625640000001c000004d180a0000001010012302000067920000001203401010020000000000001202296f0000003400000411a0a00000020000113220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2396c0000003400000a119c00000002010011130000067910000000203410101020000000000001202296c0000001c007804d180a0000001003012302000068902000000230410101100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c0625640000003400780a119800000002003011120000068901000001230401000120000000000001c0625640000003400780a119c000000020010111300000689010000012304010101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e0625640000072000800a119c00000023003011120000068901000001230401010120000000000001202296c00000834000004131ca0000012000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e06256400000434008004119800000032004011120000068901000001230411000120000000000001e062564000003b4008004119800000032004011120000068901000001230411000120000000000001e0625640000072000800a119c000000230030111200000689010000012304010101200000000000013023d6c000002a000001c119c00000013010021120000067910000010203410101020000000000001206296e00000834000004131ca00000120000113220000689070000012304111111200000000000013023d6c000001b4000004171c00000012010011220000067910000010203400101020000000000001e0625640000072000800a119c00000023003011120000068901000001230401010120000000000001202296c0000073400800401a0a0000012002010332000068904000001230410111100000000000000000000000000000000000000000000000000000000000000000000000000000000030000003949389686bcc5000000008000001180000000001100011000062570a1000001023642050220000000000001202296f00000034000004131ca00000020000113220000689070000012304111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012f2396c0000002000000a119c00000003010011120000067910000000203410101020000000000001202296c000000200078047180a0000001002011302000068902000000230410101100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c06256400000034007804119800000002003011120000068901000001230411000120000000000001c0625640000002000780a119c000000030010111200000689010000012304010101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f06256400000680000004131ca00000100100113220000679a0000011203400000020000000000001202296c00000834000004131ca0000012000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e0625640000073400800a119800000022003011120000068901000001230401000120000000000001e062564000003b400800a119800000032004011120000068901000001230401000120000000000001e0625640000073400800a11a000000022003011120000068901000001230401000120000000000001e062564000002b400801c119800000012002021120000068901000001230401000120000000000001206296e00000834000004131ca00000120000113220000689070000012304111111200000000000012062964000001b4008004131c00000012002011320000068901000001230411110120000000000001e0625640000073400800a119800000022003011120000068901000001230401000120000000000001f0625640000073400000401a0a0000011010010322000067940000011203401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf6256400000000000004131ca00000000100113220000679a0000001203400000020000000000001202296f00000034000004131ca0000002000011322000068907000001230411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c0625640000003400780a119800000002002011120000068901000001230401000120000000000001cf625640000003400000401a0a0000001010010322000067940000001203401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c0625640000003400780a119800000002003011120000068901000001230401000120000000000001c0625640000003400780a1198000000020010111200000689010000012304010001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x300000005ec7254540087000000340b00040300000000010100101000091276040000066032104451000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012b0a9ac0000003c00000441a0a0000001000013322000068907000000230411111120000000000001af5940c000000002003844198000000001001111200000178a00000010234044440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000008f5940c000000202003847180000000011001111000000178200000010234014140200000000000008f5940c0000001c200384d180000000011001121000000178200000010234014140200000000000008f5940c00000018200384718000000001100111100000017820000001023401414020000000000001200b9ec000000140b00044320000000010200113200000679010000002034101101200000000000008f5940c00000034200384019800000001100110120000017840000001023401444020000000000001200b9ec0000000c0b000443200000000102001132000006790100000020341011013000000080c7254543c87000000342b00000300000000011100001000001276540000016032104456300000005ec7254540087000000340b00040300000000010100101000091276040000066032104451000000000000000000000000000000000000000000000000000000000000000000000000000000000300000005cc6a54540087000000000b0004030000000000010010100009127604000000603210445120000000000000a00adcc0000000000034441980000000000011112000001790800000020341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c6a54543887000000002b0000030000000000110000100000127654000000603210445620000000000000a0091cc000000000b0344019800000000010110120000017904000000203410444100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000a0091cc000000000b0344718000000000020111100000017902000000203410404120000000000001200b5cc000000000b00044320000000000200113200000679010000002034101101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x300000005ec72548280e4000000340b00040180000000010100101000092176040000066032104541000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012b0a9ac0000003c00000441a0a0000001000013322000068907000000230411111120000000000001af5940c000000002002444198000000001002111200000178a0000001023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200b9ec000000200b00047180a00000010200113020000679020000002034101011200000000000008f5940c00000034200244019800000001100210120000017840000001023401444020000000000001200b9ec000000180b00047180a00000010200113020000679020000002034101011200000000000006f5a00c000000142003844300000000011001111000000278100000010234014410200000000000006f5a00c00000010200384d30000000001100112100000027810000001023401441020000000000000ef5a00c0000000c20038443000000000110011110000002781000000102340144103000000080c725482bce4000000342b00000180000000011100001000002176540000016032104546300000005ec72548280e4000000340b00040180000000010100101000092176040000066032104541000000000000000000000000000000000000000000000000000000000000000000000000000000000300000005cc6a548280e4000000000b0004018000000000010010100009217604000000603210454120000000000000a00adcc0000000000024441980000000000021112000001790800000020341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c6a5482b8e4000000002b0000018000000000110000100000217654000000603210454620000000000000a0091cc000000000b0244019800000000010210120000017904000000203410444100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200b5cc000000000b00047180a0000000020011302000067902000000203410101120000000000001a00a5cc000000000b000441a0000000000200111200000679010000002034100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x300000005ec1994540087000000340b02440000000000010101100000091273040000066032102451000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012b0a9ac0000003c00000441a0a0000001000013322000068907000000230411111120000000000001af5940c000000002002444198000000001002111200000178a0000001023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200b9ec000000200b00047180a0000001020011302000067902000000203410101120000000000001200b9ec0000001c0b0004d180a0000001030012302000067902000000203410101120000000000001200b9ec000000180b00047180a0000001020011302000067902000000203410101120000000000001200b9ec000000140b0004432000000001020011320000067901000000203410110120000000000001200b9ec000000100b0004d32000000001030012320000067901000000203410110120000000000001200b9ec0000000c0b000443200000000102001132000006790100000020341011013000000080c1994543c87000000342b02400000000000011101000000001273540000016032102456300000005ec1994540087000000340b02440000000000010101100000091273040000066032102451000000000000000000000000000000000000000000000000000000000000000000000000000000000300000005cc1994540087000000000b0244000000000000010110000009127304000000603210245120000000000000a00adcc0000000000024441980000000000021112000001790800000020341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c1994543887000000002b0240000000000000110100000000127354000000603210245620000000000001200b5cc000000000b000401a0a0000000010010322000067904000000203410111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200b5cc000000000b00047180a0000000020011302000067902000000203410101120000000000001200b5cc000000000b00044320000000000200113200000679010000002034101101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x300000005ec1994540087000000340b02440000000000010101100000091273040000066032102451000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012b0a9ac0000003c00000441a0a00000010000133220000689070000002304111111200000000000012f5b80c00000034200004419800000002100011120000067810000001023401111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a5ec000000200b0004419800000003020011120000067901000000203410000120000000000001c00a5ec000000340b0004419800000002020011120000067901000000203410000120000000000001c00a5ec000000340b0004419c00000002020011120000067901000000203410000120000000000001c00a5ec000000140b0004419800000001020011120000067901000000203410000120000000000001c00a5ec000000100b0004d19800000001030012120000067901000000203410000120000000000001c00a5ec0000000c0b0004469c0000000102001122000006790100000020341000013000000080c1994543c87000000342b02400000000000011101000000001273540000016032102456300000005ec1994540087000000340b02440000000000010101100000091273040000066032102451000000000000000000000000000000000000000000000000000000000000000000000000000000000300000005cc1994540087000000000b0244000000000000010110000009127304000000603210245120000000000000a00adcc0000000000024441980000000000021112000001790800000020341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c1994543887000000002b0240000000000000110100000000127354000000603210245620000000000001a00a5cc000000000b0004419800000000020011120000067901000000203410000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001a00a5cc000000000b0004419800000000020011120000067901000000203410000120000000000001a00a5cc000000000b00044198000000000200111200000679010000002034100001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x300000005ec1994540087000000340b02440000000000010101100000091273040000066032102451000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000012b0a9ac0000003c00000441a0a0000001000013322000068907000000230411111120000000000001200b96c0000003c00000441a0a0000001000013322000067908000003203411111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200b96c000000200078047180a0000001002011302000062908000003203413131120000000000001200b96c0000001c007804d180a0000001002012302000062908000003203413131120000000000001200b96c000000180078047180a0000001002011302000062908000003203413131120000000000001200b96c00000014007804432000000001002011320000061908000003203413113120000000000001200b96c00000010007804d32000000001002012320000061908000003203413113120000000000001200b96c0000000c00780443200000000100201132000006190800000320341311313000000080c1994543c87000000342b02400000000000011101000000001273540000016032102456300000005ec1994540087000000340b02440000000000010101100000091273040000066032102451000000000000000000000000000000000000000000000000000000000000000000000000000000000300000005cc1994540087000000000b0244000000000000010110000009127304000000603210245120000000000001200b5cc0000000000000441a0a000000000001332200006790800000020341111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c1994543887000000002b0240000000000000110100000000127354000000603210245620000000000001200b56c0000000000700401a0a0000000001010322000064908000000203413111100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200b56c000000000070047180a0000000001011302000062908000000203413131120000000000001200b56c000000000070044320000000000010113200000619080000002034131131000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001305bc0c0000070820000a4198000000211000111200000678100000100234111110200000000000012b0a9cc0000080800001a41a0a0000011000024433000068907000001230411111120000000000001305bc0c0000070820000a419800000021100011120000067810000010023411111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a60c000007080b000a419800000021020011120000067901000001203400000120000000000001e00a60c000007080b000a419800000021020011120000067901000001203400000120000000000001e00a60c000007080b000a419c00000021020011120000067901000001203400000120000000000001e00a60c000002880b001c419800000011020021120000067901000001203400000120000000000001e00a60c000002080b000ae19800000011030012120000067901000001203400000120000000000001e00a60c000001880b000a471c0000001102001122000006790100000120340000013000000080c1994544087000007342b024000000000002111010000000012735400001160321024563000000060c1994540087000007080b025a00000000001101012000000912730400006160321024510000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c1994543c87000000342b02400000000000011101000000001273540000016032102456300000005ec1994540087000000080b025a000000000001010120000009127304000001603210245120000000000001a00adec0000000800024a419800000001000211120000017908000001203444444100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a5ec000000080b000a419800000001020011120000067901000001203400000120000000000001c00a5ec000000080b000a419800000001020011120000067901000001203400000100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a5ec000000080b000a419800000001020011120000067901000001203400000120000000000001c00a5ec000000080b000a4198000000010200111200000679010000012034000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a60c0000070c0b00047300a00000230200111020000679020000012034100011200000000000012b0a9cc0000080c0000044320a0000013000013322000068907000001230411111120000000000001d05940c0000000c2003c4469c000000011002112200000178b0000014023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a60c0000040c0b00047300a0000013020011102000067902000001203410001120000000000001f05a40c0000070c200004432000000021100011320000067810000011023401001020000000000001305bc0c0000030c2000047700a0000013100011202000067820000010023401110020000000000001f05a40c0000028c200004432000000011100011320000067810000011023401001020000000000001e00a60c0000070c0b00047300a0000023020011102000067902000001203410001120000000000000f05a00c000001b420024443000000001210021110000002781000001402340144103000000080c4bd482c0e40000070c2b000003000000001111000010000021765400001460321055463000000060c4bd48280e40000070c0b0004030000000011010010100009217604000064603210554100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c0000000c2000044320000000011000113200000678100000010234010010300000005ec4b948280e40000000c0b0004030000000001010010100009217604000004603210554120000000000000a00adec0000000c000384469c0000000100021122000001790800000420341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c4b9482bce40000000c2b0000030000000001110000100000217654000004603210554620000000000001c00a5ec0000000c0b00047300a0000003020011102000067902000001203410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a5ec0000000c0b00047300a0000003020011102000067902000001203410001120000000000001200b9ec0000000c0b00044320000000010200113200000679010000002034101101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a60c000007100b00047300a00000230200111020000679020000012034100011200000000000012b0a9cc0000081000000471a0a0000013000013322000068907000001230411111120000000000001d05940c00000010200244d198000000011002121200000178b0000014023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a60c000004100b00047300a0000013020011102000067902000001203410001120000000000001f05a40c00000710200004d32000000031100012320000067810000011023401001020000000000001305bc0c000003102000047700a0000013100011202000067820000010023401110020000000000001f05a40c00000290200004d32000000011100012320000067810000011023401001020000000000001f05a40c0000073420000401a0a0000021100010322000067840000011023401000020000000000001e00a60c000007100b00047300a000002302001110200006790200000120341000113000000080c4bd482c0ed000007102b000003000000001111000010000021765400001460321055463000000060c4bd48280ed000007100b0004030000000011010010100009217604000064603210554100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c00000010200004d320000000011000123200000678100000010234010010300000005ec4b948280ed000000100b0004030000000001010010100009217604000004603210554120000000000000a00adec00000010000244d1980000000100021212000001790800000420341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c4b9482bced000000102b0000030000000001110000100000217654000004603210554620000000000001c00a5ec000000100b00047300a0000003020011102000067902000001203410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a5ec000000100b00047300a0000003020011102000067902000001203410001120000000000001cf5a40c00000010200004d320000000011000123200000678100000010234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f05a40c000006942000044320000000211000113200000678100000110234010010200000000000012b0a9cc000008340000047320a0000012000013323000068907000001230411111120000000000001d05a00c000000142002444198000000011002111200000178b0000014023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a60c000004340b00047300a0000012020011103000067902000001203410001120000000000001f05a40c00000714200004432000000021100011320000067810000011023401001020000000000001305bc0c000003342000047700a0000012100011203000067820000010023401110020000000000001e00a60c000002b40b0004419800000012020011120000067901000001203410000120000000000001e00a60c000007340b00047300a0000022020011103000067902000001203410001120000000000001e00a60c000007340b00047300a000002202001110300006790200000120341000113000000080c4bd486c0e4000007142b000003000000001111000010000021765400001460321055463000000060c4bd48680e4000007140b0004030000000011010010100009217604000064603210554100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c000000142000044320000000011000113200000678100000010234010010300000005ec4b948680e4000000140b0004030000000001010010100009217604000004603210554120000000000001000adec0000001400024441980000000100021112000001790800000420341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c4b9486bce4000000142b0000030000000001110000100000217654000004603210554620000000000001c00a5ec000000340b00047300a0000002020011103000067902000001203410001100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a5ec000000340b00047300a0000002020011103000067902000001203410001120000000000001c00a5ec000000340b00044198000000020200111200000679010000012034100001000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a60c000007180b000441a0000000230200111200000679010000012034100101200000000000012b0a9cc0000081800000441a0a0000013000013322000068907000001230411111120000000000001d05940c00000034200244419c000000021002111200000178b0000014023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f05a40c000004182000047180a0000011100011302000067820000011023401010020000000000001e00a60c000007180b000441a000000023020011120000067901000001203410010120000000000000905940c00000334200244718000000012100211100000017820000014023401414020000000000001305bc0c0000029820000441a000000013100011120000067810000010023401101020000000000001f05a40c000007182000047180a0000021100011302000067820000011023401010020000000000001305bc0c0000019820000447200000001310001122000006781000001002340110103000000080c4bd4544087000007182b000001800000001111000010000012765400001460321054563000000060c4bd4540087000007180b0004018000000011010010100009127604000064603210545100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c000000182000047180a00000011000113020000678200000010234010100300000005ec4b94540087000000180b0004018000000001010010100009127604000004603210545120000000000000a00adec00000034000244419c0000000200021112000001790800000420341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c4b94543c87000000182b0000018000000001110000100000127654000004603210545620000000000001c00a5ec000000180b000441a000000003020011120000067901000001203410010100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001200b9ec000000180b00047180a0000001020011302000067902000000203410101120000000000001c00a5ec000000180b000441a0000000030200111200000679010000012034100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001e00a60c0000071c0b000441a0000000230200111200000679010000012034100101200000000000012b0a9cc0000081c00000441a0a0000013000013322000068907000001230411111120000000000001d05940c000000342002444198000000021002111200000178b0000014023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f05a40c0000041c200004d180a0000011100012302000067820000011023401010020000000000001f05a40c0000073420000401a0a0000021100010322000067840000011023401000020000000000001e00a60c0000071c0b000441a000000023020011120000067901000001203410010120000000000001305bc0c0000029c20000441a000000013100011120000067810000010023401101020000000000001f05a40c0000071c200004d180a0000031100012302000067820000011023401010020000000000001305bc0c0000019c20000447200000001310001122000006781000001002340110103000000080c4bd454408d0000071c2b000001800000001111000010000012765400001460321054563000000060c4bd454008d0000071c0b0004018000000011010010100009127604000064603210545100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c0000001c200004d180a00000011000123020000678200000010234010100300000005ec4b9454008d0000001c0b0004018000000001010010100009127604000004603210545120000000000000a00adec0000003400024441980000000200021112000001790800000420341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c4b94543c8d0000001c2b0000018000000001110000100000127654000004603210545620000000000001c00a5ec0000001c0b000441a000000003020011120000067901000001203410010100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c0000001c200004d180a0000001100012302000067820000001023401010020000000000001c00a5ec0000001c0b000441a0000000030200111200000679010000012034100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f05a40c000006a02000047180a00000211000113020000678200000110234010100200000000000012b0a9cc0000083400000441a0a0000012000013332000068907000001230411111120000000000001d05940c000000202002444198000000031002111200000178b0000014023404444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001e00a60c000004340b0004419800000032020011120000067901000001203410000120000000000001e00a60c000007340b000441a000000022020011130000067901000001203410010120000000000001e00a60c000007340b000441a000000022020011130000067901000001203410010120000000000001305bc0c000002b420000441a000000012100011130000067810000010023401101020000000000001f05a40c000007202000047180a0000021100011302000067820000011023401010020000000000001305bc0c000001b420000447200000001210001123000006781000001002340110103000000080c4bd456c087000007202b000001800000001111000010000012765400001460321054563000000060c4bd4568087000007200b0004018000000011010010100009127604000064603210545100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c000000202000047180a00000011000113020000678200000010234010100300000005ec4b94568087000000200b0004018000000001010010100009127604000004603210545120000000000000a00adec0000002000024441980000000300021112000001790800000420341444410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c4b9456bc87000000202b0000018000000001110000100000127654000004603210545620000000000001c00a5ec000000340b000441a000000002020011130000067901000001203410010100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001c00a5ec000000340b0004419800000002020011120000067901000001203410000120000000000001c00a5ec000000340b000441a0000000020200111300000679010000012034100101000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20000000000001f05a40c0000068020000441a0a00000101000133220000678a00000110234000000200000000000012b0a9cc0000083400000441a0a0000014000013322000068907000001230411111120000000000001f05a40c0000070020000441a0a00000101000133220000678a0000011023400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001f05a40c000004342000047180a0000012100011302000067820000011023401010020000000000001f05a40c0000073420000401a0a0000011100010322000067840000011023401000020000000000001f05a40c000003342000047180a0000012100011302000067820000011023401010020000000000001f05a40c000002b4200004432000000012100011320000067810000011023401001020000000000001f05a40c0000073420000401a0a0000011100010322000067840000011023401000020000000000001f05a40c000001b420000443200000001210001132000006781000001102340100103000000080c1994544087000007342b024000000000001112010000000012735400001060321024563000000060c1994540087000007340b0244000000000011020110000009127304000060603210245100000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c0000000020000441a0a00000001000133220000678a00000010234000000300000005ec1994540087000000340b0244000000000001020110000009127304000000603210245120000000000001200adec0000003800000441a0a000000100001332200006790800000420341111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000080c1994543c87000000342b0240000000000001120100000000127354000000603210245620000000000001cf5a40c0000003420000401a0a0000001100010322000067840000001023401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000001cf5a40c000000342000047180a0000002100011302000067820000001023401010020000000000001cf5a40c000000342000044320000000021000113200000678100000010234010010000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

private def terminalEntry (rows : Array ℕ) (w a : ℕ) : ℕ :=
  digit rows[w / 4]! 0 324 a

private def NeedChord {k : ℕ} (P : Subgrid k) (i : Fin k) : Prop := ∃ e, P.tag (P.pin i) = Sum.inr e
private instance {k : ℕ} (P : Subgrid k) (i : Fin k) : Decidable (NeedChord P i) :=
  inferInstanceAs (Decidable (∃ _, _))

private def OutsideLine {k : ℕ} (P : Subgrid (k+1)) (i : Fin k) : Prop :=
  ∃ e, P.tag (P.pin i.castSucc) = Sum.inr e ∧ ¬ OnOldLine (P.tag (P.pin (Fin.last k))) e
private instance {k : ℕ} (P : Subgrid (k+1)) (i : Fin k) : Decidable (OutsideLine P i) :=
  inferInstanceAs (Decidable (∃ _, _ ∧ _))

private def firstLink (P : Subgrid 5) (i : Fin 4) := appendArc P.graph (P.pin i.castSucc) (P.pin (Fin.last 4))
private def secondLink (P : Subgrid 6) (i j : Fin 4) :=
  appendArc (appendArc P.graph (P.pin i.castSucc.castSucc) (P.pin (Fin.last 4).castSucc))
    (P.pin j.castSucc.castSucc) (P.pin (Fin.last 5))

private def TerminalSecond (P : Subgrid 5) (i : Fin 4) (w : ℕ) : Prop :=
  if 2^320 ≤ w then shapeCode (firstLink P i) (fun j ↦ P.pin j.castSucc) w else
    let j := Fin.ofNat 4 (w % 4)
    NeedChord P j.castSucc ∧ ∀ b : Fin 25, let Q := P.insert b
      OutsideLine Q j.castSucc →
        shapeCode (secondLink Q i j) (fun t ↦ Q.pin t.castSucc.castSucc) (terminalEntry terminalRows1 w b)

private instance (P : Subgrid 5) (i : Fin 4) (w : ℕ) : Decidable (TerminalSecond P i w) := by
  unfold TerminalSecond; split <;> infer_instance

private def TerminalFirst (P : Subgrid 4) (w : ℕ) : Prop :=
  if 2^320 ≤ w then shapeCode P.graph P.pin w else
    let i := Fin.ofNat 4 (w % 4)
    NeedChord P i ∧ ∀ a : Fin 23, let Q := P.insert a
      OutsideLine Q i → TerminalSecond Q i (terminalEntry terminalRows0 w a)

private instance (P : Subgrid 4) (w : ℕ) : Decidable (TerminalFirst P w) := by
  unfold TerminalFirst; split <;> infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 256000000 in
private theorem terminal_table (i : Fin 64) :
    Function.Injective (atlas4 i).pin ∧ TerminalFirst (atlas4 i) terminalRoots[i.val]! := by
  fin_cases i <;> decide +kernel

end TerminalCertificates

section CapturingTerminals

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}

private theorem Traced.advance {P : Subgrid k} {s : ℕ} (states : Fin s → Subgrid (k+1)) (T : Traced G P)
    (step : ∀ a : Fin (15+2*k), Fresh (P.insert a) → ∃ i w, Renames (P.insert a) (states i) w)
    {z : V} (hz : z ∈ T.drawing.vertices) (new : z ∉ range (T.drawing.point ∘ P.pin)) :
    ∃ (i : Fin s) (U : Traced G (states i)), U.drawing.vertices = T.drawing.vertices ∧
      range (U.drawing.point ∘ (states i).pin) = insert z (range (T.drawing.point ∘ P.pin)) := by
  obtain ⟨a,Q,_,vert,old,last⟩ := T.next z hz
  have fresh : Fresh (P.insert a) := fun i eq ↦ new ⟨i,(old i).symm.trans ((congrArg Q.drawing.point eq.symm).trans last)⟩
  obtain ⟨i,w,hw⟩ := step a fresh
  obtain ⟨U,uv,pins⟩ := Q.relabel hw
  refine ⟨i,U,uv.trans vert,pins.trans ?_⟩
  ext y; constructor
  · rintro ⟨j,rfl⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl last
    | cast j => exact Or.inr ⟨j,(old j).symm⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨Fin.last k,last⟩
  exact ⟨j.castSucc,old j⟩

private theorem capture_four (T : Traced G initialGrid) (C : Set V) (four : C.ncard = 4)
    (cover : C ⊆ T.drawing.vertices) :
    ∃ (i : Fin 64) (U : Traced G (atlas4 i)), range (U.drawing.point ∘ (atlas4 i).pin) = C := by
  classical
  let eq := (Fintype.equivFinOfCardEq (show Fintype.card C = 4 by rwa [← Nat.card_eq_fintype_card])).symm
  let p := eq.toEmbedding.trans (Function.Embedding.subtype (· ∈ C))
  have mem (i) : p i ∈ C := (eq i).2
  obtain ⟨i,U,uv,mu⟩ := T.advance atlas1 (fun a ha ↦ ⟨_,_,transition0 0 a ha⟩) (cover (mem 0))
    (by rintro ⟨j,_⟩; exact Fin.elim0 j)
  have init : range (T.drawing.point ∘ initialGrid.pin) = ∅ := Set.range_eq_empty _
  rw [init,insert_empty_eq] at mu
  obtain ⟨j,W,wv,mw⟩ := U.advance atlas2 (fun a ha ↦ ⟨_,_,transition1 i a ha⟩) (uv ▸ cover (mem 1))
    (by rw [mu]; exact p.injective.ne (by decide))
  obtain ⟨l,D,dv,md⟩ := W.advance atlas3 (fun a ha ↦ ⟨_,_,transition2 j a ha⟩) ((wv.trans uv) ▸ cover (mem 2))
    (by rw [mw,mu]; simp [p.injective.eq_iff])
  obtain ⟨t,F,_,mf⟩ := D.advance atlas4 (fun a ha ↦ ⟨_,_,transition3 l a ha⟩)
    ((dv.trans (wv.trans uv)) ▸ cover (mem 3)) (by rw [md,mw,mu]; simp [p.injective.eq_iff])
  refine ⟨t,F,?_⟩; rw [mf,md,mw,mu]
  have all := four_named four p mem
  rw [all]; ext z; constructor
  · rintro (rfl|rfl|rfl|rfl) <;> exact mem_range_self _
  rintro ⟨i,rfl⟩; fin_cases i <;> simp

private theorem tag_old (P : Subgrid k) (a : ℕ) (j : Fin k) :
    (P.insert a).tag ((P.insert a).pin j.castSucc) = P.tag (P.pin j) := by
  unfold Subgrid.insert; cases P.place a <;> simp [Subgrid.add]

private theorem Traced.add_chord {P : Subgrid k} (T : Traced G P) {i : Fin k} (h : NeedChord P i) :
    ∃ (a : Fin (15+2*k)) (Q : Traced G (P.insert a)), OutsideLine (P.insert a) i ∧
      (∀ j, Q.drawing.point ((P.insert a).pin j.castSucc) = T.drawing.point (P.pin j)) ∧
      G.Adj (Q.drawing.point ((P.insert a).pin i.castSucc)) (Q.drawing.point ((P.insert a).pin (Fin.last k))) := by
  obtain ⟨e,hi⟩ := h
  obtain ⟨z,hz,adj,off⟩ := T.chord e _ (T.internal _ e hi)
  obtain ⟨a,Q,closed,_,old,last⟩ := T.next z hz
  refine ⟨a,Q,⟨e,(tag_old _ _ _).trans hi,fun hh ↦ off ?_⟩,old,?_⟩
  · have mem := Q.onLine _ e hh; rwa [closed,last] at mem
  rwa [old,last]

end CapturingTerminals

section FinalReduction

open SimpleGraph
open private supportV del_full from GroupOptimization.Matroid.TutteGraphic

private theorem traced_exception {r : ℕ} {A : Matrix (Fin r) α F} {x : α} {S : Set α}
    (hr : Regular M) (hA : Represents A M) (hS : S ⊆ M.E) (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b)
    (hx : x ∈ M.E) (hxs : x ∉ S) {t : Fin 64} (T : Traced (edgeGraph A S) (atlas4 t))
    (hz : A.col x = fourVector (T.drawing.point ∘ (atlas4 t).pin)) : HasExceptional M := by
  let P := atlas4 t
  let w := terminalRoots[t.val]!
  have cert : TerminalFirst P w := (terminal_table t).2
  unfold TerminalFirst at cert
  split at cert
  · exact T.drawing.obstruction hr hA hS he hx hxs P.pin hz _ _ _ _ (shape_fits cert)
  let i := Fin.ofNat 4 (w % 4)
  obtain ⟨a,Q,off,old,eq⟩ := T.add_chord cert.1
  let P' := P.insert a
  let w' := terminalEntry terminalRows0 w a
  have next : TerminalSecond P' i w' := cert.2 a off
  unfold TerminalSecond at next
  split at next
  · let D := Q.drawing.link (P'.pin i.castSucc) (P'.pin (Fin.last 4)) eq
    apply D.obstruction hr hA hS he hx hxs (fun j ↦ P'.pin j.castSucc) _ _ _ _ _ (shape_fits next)
    rw [hz]; apply congrArg fourVector; funext j; exact (old j).symm
  let j := Fin.ofNat 4 (w' % 4)
  obtain ⟨b,F,off',old',eq'⟩ := Q.add_chord next.1
  let P'' := P'.insert b
  have ee : (edgeGraph A S).Adj (F.drawing.point (P''.pin i.castSucc.castSucc))
      (F.drawing.point (P''.pin (Fin.last 4).castSucc)) := by rw [old',old']; exact eq
  let D := (F.drawing.link _ _ ee).link (P''.pin j.castSucc.castSucc) (P''.pin (Fin.last 5)) eq'
  apply D.obstruction hr hA hS he hx hxs (fun k ↦ P''.pin k.castSucc.castSucc) _ _ _ _ _ (shape_fits (next.2 b off'))
  rw [hz]; apply congrArg fourVector; funext k; exact ((old' k.castSucc).trans (old k)).symm

private theorem MinimalMixed.large_exception (hm : MinimalMixed M) (hr : Regular M)
    (hlarge : 7 ≤ rank M M.E) : HasExceptional M := by
  classical
  obtain ⟨K,hK,_⟩ := existsUnique_cycleMatroid k33
  obtain ⟨x,r,A,hx,hnc,hA,he,hc,hk,_,hbig⟩ := hm.ordinary_graft hr hK
  rcases four_or_ten hm hr hx.mem_ground hnc hA he hc hK hk hbig with ⟨R,l,hR,eq⟩|⟨_,_,_,_,_,_,_,_,four,_⟩
  · exact Or.inl ⟨R,hR,(full_minor_iff hR.1).mpr ⟨l,eq ▸ Matroid.IsMinor.refl⟩⟩
  let N := M.delete {x}
  have hsize := (show 4 ≤ 9 by decide).trans (copy_size hK.1 hk)
  have rankN : 5 ≤ rank N N.E := by
    have hs : M.Coindep {x} := (show M.dual.IsNonloop x from ⟨hnc,hx.mem_ground⟩).indep
    rw [show rank N N.E = rank M M.E from del_full hs]; omega
  obtain ⟨H,_,color⟩ := exterior_conditions hm hr hx.mem_ground hnc hA he hc four hsize rankN
  obtain ⟨T₀⟩ := subdivision_of_minor (represents_delete hA {x}) he hK hk
  rcases spanning_or_exception hr hA sdiff_subset he hx.mem_ground (fun (hh : x ∈ N.E) ↦ hh.2 rfl)
      H color T₀ with hh|⟨T,cover,min⟩
  · exact hh
  let U := T.traced (fun _ _ _ hz ↦ T.cross_chord H cover min hz)
  have marked : H.color ⊆ U.drawing.vertices := T.drawing_vertices ▸ H.marked_active.trans cover
  obtain ⟨i,D,dp⟩ := capture_four U H.color H.four marked
  let g : Fin 4 ↪ Fin r := (⟨(atlas4 i).pin,(terminal_table i).1⟩ : Fin 4 ↪ Fin (atlas4 i).n).trans D.drawing.point
  apply traced_exception hr hA sdiff_subset he hx.mem_ground (fun (hh : x ∈ N.E) ↦ hh.2 rfl) D
  apply marked_quad (A.col x) g four
  intro j
  change g j ∈ supportV (A.col x)
  rw [← color, ← dp]
  exact ⟨j, rfl⟩

/-- Seymour's labelled exceptional-minor theorem and the four alternatives
for an arbitrary totally unimodular matrix. -/
theorem main : Statement := by
  have h : R12MinorTheorem := by
    apply r12_of_large_minimal
    intro α _ N hm hr h _
    exact hm.large_exception hr h
  exact ⟨h,tuDecomposition_of_r12 h⟩

end FinalReduction

end GroupOptimization.Decomposition
