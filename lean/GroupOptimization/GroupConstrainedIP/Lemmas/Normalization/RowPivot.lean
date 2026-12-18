import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBound
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassRun
import GroupOptimization.RAM.Selection

noncomputable section

/-!
# Greedy selection of a row basis

Use a Gram determinant for each independence test. This describes the
functional algorithm in terms of determinants. No complexity assertion
about a literal expansion of the determinant is intended.
-/

namespace GroupOptimization.IP.Greedy

open Polyhedra Matrix Finset

variable {p n : ℕ} (M : Mat ℚ p n) {S T : Finset (Fin p)} {i : Fin p}

/-- Gram determinant of the indicated rows, including the empty set. -/
def independent (S : Finset (Fin p)) : Bool :=
  let V := M.submatrix (Subtype.val : S → Fin p) id
  decide ((V * Vᵀ).det ≠ 0)

theorem gram {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin n) ℚ) :
    (V * Vᵀ).det ≠ 0 ↔ LinearIndependent ℚ V.row := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
    linearIndependent_iff_card_eq_finrank_span]
  simp only [Set.finrank, ← rank_eq_finrank_span_row, rank_self_mul_transpose]

theorem test (S : Finset (Fin p)) : independent M S ↔ LinearIndepOn ℚ M (S : Set (Fin p)) := by
  simp only [independent, decide_eq_true_eq, gram]
  rfl

/-- Subspace spanned by the row labels. -/
def span (S : Finset (Fin p)) := Submodule.span ℚ (M '' (S : Set (Fin p)))

theorem subset_span (hi : i ∈ S) : M i ∈ span M S :=
  Submodule.subset_span (Set.mem_image_of_mem _ hi)

theorem span_mono (h : S ⊆ T) : span M S ≤ span M T :=
  Submodule.span_mono (Set.image_mono h)

theorem span_le {U : Submodule ℚ (Vec ℚ n)} (h : ∀ i ∈ S, M i ∈ U) : span M S ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

theorem insert_test (hs : LinearIndepOn ℚ M (S : Set (Fin p))) :
    (i ∉ S ∧ independent M (insert i S)) ↔ M i ∉ span M S := by
  erw [test, coe_insert, linearIndepOn_insert_iff, and_iff_right hs]
  exact ⟨fun h he ↦ h.1 (h.2 he), fun h ↦
    ⟨fun he ↦ h (subset_span M he), fun he ↦ (h he).elim⟩⟩

def scan : List (Fin p) → Finset (Fin p) → Finset (Fin p)
  | [], S => S
  | i :: l, S => scan l (if independent M (insert i S) then insert i S else S)

theorem scan_spec (l : List (Fin p)) (hs : LinearIndepOn ℚ M (S : Set (Fin p))) :
    S ⊆ scan M l S ∧ scan M l S ⊆ S ∪ l.toFinset ∧
    LinearIndepOn ℚ M (scan M l S : Set (Fin p)) ∧
    ∀ i ∈ l, M i ∈ span M (scan M l S) := by
  induction l generalizing S with
  | nil => simp [scan, hs]
  | cons i l ih =>
    let T := if independent M (insert i S) then insert i S else S
    have ht : LinearIndepOn ℚ M (T : Set (Fin p)) := by
      unfold T
      split
      · exact (test ..).mp ‹_›
      exact hs
    have hst : S ⊆ T := by unfold T; split <;> simp
    have hts : T ⊆ insert i S := by unfold T; split <;> simp
    have hi : M i ∈ span M T := by
      by_cases h : M i ∈ span M S
      · exact span_mono M hst h
      apply subset_span
      simp [T, ((insert_test M hs).mpr h).2]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih ht
    rw [scan, List.toFinset_cons]
    refine ⟨hst.trans h₁, h₂.trans ?_, h₃, ?_⟩
    · exact (union_subset_union hts (Finset.Subset.refl _)).trans (by simp)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact span_mono M h₁ hi
    exact h₄ _ hj

end GroupOptimization.IP.Greedy

/-!
# An ordered basis extending the retained rows

First scan just the chosen set S. Continue scanning all indices to
complete a basis of the full row space. For spanning S, the first
stage suffices. This works when S is empty or has deficient rank.
-/

namespace GroupOptimization.IP.Greedy

open Polyhedra Matrix Finset

variable {p n : ℕ} (M : Mat ℚ p n) (S : Finset (Fin p))

def basis := scan M ((List.finRange p).filter fun i ↦ decide (i ∈ S)) ∅

theorem basis_spec : basis M S ⊆ S ∧ LinearIndepOn ℚ M (basis M S : Set (Fin p)) ∧
    span M (basis M S) = span M S := by
  obtain ⟨_, hi, hs, he⟩ := scan_spec M ((List.finRange p).filter fun i ↦ decide (i ∈ S))
    (S := ∅) (by rw [coe_empty]; exact linearIndepOn_empty _ _)
  have hh : basis M S ⊆ S := by
    intro i h
    simpa using hi h
  exact ⟨hh, hs, le_antisymm (span_mono M hh)
    (span_le M fun i h ↦ he _ (by simp [h]))⟩

def extend := scan M (List.finRange p) (basis M S)

theorem extend_spec :
    basis M S ⊆ extend M S ∧
    LinearIndepOn ℚ M (extend M S : Set (Fin p)) ∧
    (extend M S).card = M.rank := by
  obtain ⟨hl, _, hs, he⟩ := scan_spec M (List.finRange p) (basis_spec M S).2.1
  have hi : Submodule.span ℚ (Set.range M) = span M (extend M S) := by
    apply le_antisymm _ (Submodule.span_mono (Set.image_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact he i (List.mem_finRange i)
  refine ⟨hl, hs, ?_⟩
  rw [rank_eq_finrank_span_row]
  change _ = Module.finrank ℚ (Submodule.span ℚ (Set.range M))
  erw [hi, span, finrank_span_set_eq_ncard hs.id_image, hs.injOn.ncard_image]
  simp [extend]

theorem extend_nonmem {i : Fin p} (hi : i ∈ extend M S) (hi' : i ∉ S) :
    M i ∉ span M (S ∪ ((extend M S).erase i)) := by
  have h := (extend_spec M S).2.1.notMem_span (i := i) hi
  have e : span M S ≤ span M ((extend M S).erase i) := by
    rw [← (basis_spec M S).2.2]
    apply span_mono
    intro j hj
    refine mem_erase.mpr ⟨?_, (extend_spec M S).1 hj⟩
    exact fun hj' ↦ hi' (hj' ▸ (basis_spec M S).1 hj)
  have hh : span M ((extend M S).erase i) = Submodule.span ℚ
      (M '' ((extend M S : Set (Fin p)) \ {i})) := by simp [span]
  apply mt _ h
  rw [← hh]
  suffices hle : span M (S ∪ (extend M S).erase i) ≤ span M ((extend M S).erase i) from
    fun hm ↦ hle hm
  refine span_le M fun j hj ↦ ?_
  rcases mem_union.mp hj with hj | hj
  · exact e (subset_span M hj)
  exact subset_span M hj

/-- An effective, sorted order of the selected rows. -/
def order {s : ℕ} (h : M.rank = s) : Fin s → Fin p :=
  (extend M S).orderEmbOfFin ((extend_spec M S).2.2.trans h)

theorem order_spec {s : ℕ} (h : M.rank = s) :
    Set.range (order M S h) = (extend M S : Set (Fin p)) ∧
    LinearIndependent ℚ (M ∘ order M S h) := by
  let f := (extend M S).orderEmbOfFin ((extend_spec M S).2.2.trans h)
  have he : Set.range f = (extend M S : Set (Fin p)) := range_orderEmbOfFin _ _
  refine ⟨he, (linearIndepOn_range_iff f.injective M).mp ?_⟩
  rw [he]
  exact (extend_spec M S).2.1

end GroupOptimization.IP.Greedy

/-!
# Independence tests on dynamic row sets

Paper II, Sections 2.1 and 11. The ordered rows are selected by the
increasing list computed from a membership mask. Computing the Gram
determinant of this indexed list implements the existing subtype test.
-/

namespace GroupOptimization

open Polyhedra Matrix IP.Greedy

namespace IP.Greedy

variable {p n : ℕ} (M : Mat ℚ p n) (S : Finset (Fin p))

def selectedRows : Mat ℚ S.card n := M.submatrix (S.orderEmbOfFin rfl) id

theorem selected_independent :
    independent M S ↔ ((selectedRows M S) * (selectedRows M S)ᵀ).det ≠ 0 := by
  rw [test, gram]
  let e := S.orderEmbOfFin rfl
  have h : Set.range e = (S : Set (Fin p)) := Finset.range_orderEmbOfFin _ _
  rw [← h]
  exact linearIndepOn_range_iff e.injective M

end IP.Greedy

namespace GroupSFM.Machine.Run

variable {Ω : Type*} {E : Env Ω} {p n r : Ω → ℕ}
  {M : ∀ u, Mat ℚ (p u) (n u)}
  {R : ∀ u, Fin (r u) → Fin (p u)}
  {S : ∀ u, Finset (Fin (p u))}

theorem pickRows (hM : SP E (fun u ↦ .mat (M u)))
    (hR : SP E (fun u ↦ .indices fun i ↦ (R u i).val)) :
    SP E (fun u ↦ .mat ((M u).submatrix (R u) id)) := by
  refine hR.len.vec fun D l hi ↦ ?_
  exact (hM.pull l).line ((hR.pull l).indexAt hi)

theorem pickColumns {C : ∀ u, Fin (r u) → Fin (n u)}
    (hM : SP E (fun u ↦ .mat (M u)))
    (hC : SP E (fun u ↦ .indices fun i ↦ (C u i).val)) :
    SP E (fun u ↦ .mat ((M u).submatrix id (C u))) := by
  refine hM.len.vec fun D l hi ↦ (hC.len.pull l).vector fun F s hj ↦ ?_
  exact (((hM.pull l).line hi).pull s).entry ((hC.pull (s.trans l)).indexAt hj)

theorem rowGram (hM : SP E (fun u ↦ .mat (M u))) :
    SP E (fun u ↦ .mat (M u * (M u)ᵀ)) := by
  refine hM.len.vec fun D l hi ↦ (hM.len.pull l).vector fun F s hj ↦ ?_
  exact (((hM.pull l).line hi).pull s).dot ((hM.pull (s.trans l)).line hj)

theorem rowIndependent (hM : SP E (fun u ↦ .mat (M u)))
    (hS : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .bit (independent (M u) (S u))) := by
  have hR : SP E (fun u ↦ .mat (selectedRows (M u) (S u))) :=
    hM.pickRows (hS.orderedIndices (r := fun u ↦ (S u).card) fun _ ↦ rfl)
  have h := (hR.rowGram.determinant.eqQ (zeroQ E)).neg
  exact h.congr fun u ↦ by simp [← selected_independent]

end GroupSFM.Machine.Run

end GroupOptimization

/-!
# Strongly polynomial rank and row basis selection

The existing greedy scan is carried out by a counted loop over an
arbitrary explicit list of row indices. Only a mask survives each
iteration. Two passes give an ordered basis of the full matrix
prioritizing the requested subset, without any rank oracle.
-/

namespace GroupOptimization

open Polyhedra IP.Greedy

namespace IP.Greedy

variable {p n : ℕ} (M : Mat ℚ p n)

private theorem scan_append (L R : List (Fin p)) (S : Finset (Fin p)) :
    scan M (L ++ R) S = scan M R (scan M L S) := by
  induction L generalizing S with
  | nil => simp [scan]
  | cons i L ih => rw [List.cons_append, scan, ih, scan]

theorem scan_step (L : List (Fin p)) (S : Finset (Fin p)) (i : Fin L.length) :
    let X := scan M (L.take i.val) S
    let Y := insert (L.get i) X
    scan M (L.take (i.val + 1)) S = if independent M Y then Y else X := by
  rw [List.take_succ_eq_append_getElem i.isLt, scan_append]
  simp [scan]

end IP.Greedy

namespace GroupSFM.Machine.Run

variable {Ω : Type*} {E : Env Ω} {p n r : Ω → ℕ}
  {M : ∀ u, Mat ℚ (p u) (n u)}
  {S : ∀ u, Finset (Fin (p u))} {L : ∀ u, List (Fin (p u))}

theorem greedyScan (hM : SP E (fun u ↦ .mat (M u)))
    (hL : SP E (fun u ↦ .list (fun i ↦ .idx i.val) (L u)))
    (hS : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .mask (IP.Greedy.scan (M u) (L u) (S u))) := by
  let f := fun u j ↦ IP.Greedy.scan (M u) ((L u).take j) (S u)
  have h : SP E (fun u ↦ .mask (f u (L u).length)) := by
    refine hL.len.fold ?_ (Storage.masks hM.len.idx_time) ?_
    · exact hS.congr fun u ↦ by simp [f, IP.Greedy.scan]
    · intro D l hi hx
      have hy := hx.insert ((hL.pull l).listGet hi)
      exact (((hM.pull l).rowIndependent hy).holds.ite hy hx).congr fun i ↦ by
        unfold f
        rw [scan_step _ _ _ i.2]
        split <;> rfl
  exact h.congr fun u ↦ by simp [f]

theorem greedyBasis (hM : SP E (fun u ↦ .mat (M u)))
    (hS : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .mask (basis (M u) (S u))) :=
  hM.greedyScan hS.selectedList hM.len.empty

theorem greedyExtend (hM : SP E (fun u ↦ .mat (M u)))
    (hS : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .mask (extend (M u) (S u))) :=
  hM.greedyScan hM.len.finRange (hM.greedyBasis hS)

theorem greedyOrder (hM : SP E (fun u ↦ .mat (M u)))
    (hS : SP E (fun u ↦ .mask (S u))) (hr : ∀ u, (M u).rank = r u) :
    SP E (fun u ↦ .indices (fun i ↦ (order (M u) (S u) (hr u) i).val)) :=
  (hM.greedyExtend hS).orderedIndices fun u ↦ ((extend_spec (M u) (S u)).2.2.trans (hr u))

theorem matrixRank (hM : SP E (fun u ↦ .mat (M u))) :
    SP E (fun u ↦ .idx (M u).rank) :=
  (hM.greedyExtend hM.len.empty).card.congr fun _ ↦ congrArg Value.idx (extend_spec _ _).2.2

end GroupSFM.Machine.Run

end GroupOptimization
