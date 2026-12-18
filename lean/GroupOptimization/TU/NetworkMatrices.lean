import GroupOptimization.TU.Basic

namespace GroupOptimization.Polyhedra

open Matrix
open scoped BigOperators Matrix

variable {v r s : ℕ}

open scoped Classical in
/-- The head component of each deleted forest edge gives its coordinate functional. -/
noncomputable def cutMatrix (T : Digraph v r) : Mat ℤ r v :=
  fun i a ↦ if T.joined {j | j ≠ i} (T.head i) a then 1 else 0

private theorem cut_mul_incidence (T : Digraph v r) (G : Digraph v s) :
    cutMatrix T * G.incidence = pathMatrix T G := by
  classical
  ext i j
  simp [Matrix.mul_apply, Digraph.incidence, mul_sub, Finset.sum_sub_distrib,
    mul_ite, pathMatrix, cutMatrix]

theorem cut_mul_forest {T : Digraph v r} (hT : T.Forest) :
    cutMatrix T * T.incidence = 1 := by
  classical
  rw [cut_mul_incidence]
  ext i j
  by_cases h : i = j
  · subst j
    have hno : ¬ T.joined {k | k ≠ i} (T.head i) (T.tail i) :=
      fun hc ↦ hT i (.symm _ _ hc)
    have hrefl : T.joined {k | k ≠ i} (T.head i) (T.head i) := .refl _
    simp [pathMatrix, hno, hrefl]
  · have he : T.joined {k | k ≠ i} (T.tail j) (T.head j) :=
      .rel _ _ ⟨j, Ne.symm h, rfl, rfl⟩
    have heq : T.joined {k | k ≠ i} (T.head i) (T.head j) ↔
        T.joined {k | k ≠ i} (T.head i) (T.tail j) :=
      ⟨fun hc ↦ .trans _ _ _ hc (.symm _ _ he), fun hc ↦ .trans _ _ _ hc he⟩
    simp [pathMatrix, heq, h]

private theorem incidence_col (T : Digraph v r) (i : Fin r) :
    T.incidence.col i = Pi.single (T.head i) 1 - Pi.single (T.tail i) 1 := by
  ext a
  simp [Digraph.incidence, Pi.single_apply, eq_comm]

/-- Endpoint differences telescope along any walk using the selected edges. -/
private theorem joined_flow {T : Digraph v r} {S : Set (Fin r)} {a b : Fin v}
    (h : T.joined S a b) :
    ∃ x : Vec ℤ r, T.incidence *ᵥ x = Pi.single b 1 - Pi.single a 1 ∧
      ∀ i ∉ S, x i = 0 := by
  induction h with
  | rel a b hab =>
    obtain ⟨i, hi, rfl, rfl⟩ := hab
    exact ⟨Pi.single i 1, by rw [mulVec_single_one, incidence_col],
      fun k hk ↦ by
        have hki : k ≠ i := fun he ↦ hk (he.symm ▸ hi)
        simp [hki]⟩
  | refl a => exact ⟨0, by simp, by simp⟩
  | symm a b _ ih =>
    obtain ⟨x, hx, hs⟩ := ih
    exact ⟨-x, by rw [mulVec_neg, hx, neg_sub], fun i hi ↦ by simp [hs i hi]⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨x, hx, hs⟩ := ih₁
    obtain ⟨y, hy, ht⟩ := ih₂
    exact ⟨x + y, by rw [mulVec_add, hx, hy]; abel,
      fun i hi ↦ by simp [hs i hi, ht i hi]⟩

theorem incidence_mul_path {T : Digraph v r} {G : Digraph v s} (h : SpanningForest T G) :
    T.incidence * pathMatrix T G = G.incidence := by
  rw [← cut_mul_incidence]
  ext i j
  change (T.incidence *ᵥ (cutMatrix T *ᵥ G.incidence.col j)) i = G.incidence.col j i
  obtain ⟨x, hx, _⟩ := joined_flow (h.2 j)
  rw [← incidence_col] at hx
  rw [← hx, mulVec_mulVec x (cutMatrix T) T.incidence, cut_mul_forest h.1, one_mulVec]

private theorem reduced_mulVec {n e : ℕ} (T : Digraph (n + 1) e) (root : Fin (n + 1))
    (x : Vec ℤ e) :
    T.reducedIncidence root *ᵥ x = (T.incidence *ᵥ x) ∘ root.succAbove := rfl

private theorem connected_rightInverse {n e : ℕ} {T : Digraph (n + 1) e}
    (h : T.Connected) (root : Fin (n + 1)) :
    ∃ U : Mat ℤ e n, T.reducedIncidence root * U = 1 := by
  classical
  choose x hx _ using fun j : Fin n ↦ joined_flow (h root (root.succAbove j))
  refine ⟨fun i j ↦ x j i, ?_⟩
  ext i j
  change (T.incidence *ᵥ x j) (root.succAbove i) = _
  rw [hx]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

private theorem reduced_vecMul_potential {n e : ℕ} (T : Digraph (n + 1) e)
    (root : Fin (n + 1)) (w : Vec ℤ (n + 1)) (hw : w root = 0) (j : Fin e) :
    ((w ∘ root.succAbove) ᵥ* T.reducedIncidence root) j = w (T.head j) - w (T.tail j) := by
  have ht : (w ᵥ* T.incidence) j = w (T.head j) - w (T.tail j) := by
    simp [Matrix.vecMul, dotProduct, Digraph.incidence, mul_sub, Finset.sum_sub_distrib, mul_ite]
  rw [← ht]
  unfold Matrix.vecMul dotProduct
  rw [Fin.sum_univ_succAbove (fun i ↦ w i * T.incidence i j) root]
  simp [hw, Digraph.reducedIncidence]

private theorem connected_of_det {n : ℕ} (T : Digraph (n + 1) n) (root : Fin (n + 1))
    (h : (T.reducedIncidence root).det ≠ 0) : T.Connected := by
  classical
  suffices hc : ∀ a, T.joined Set.univ root a from
    fun a b ↦ .trans _ _ _ (.symm _ _ (hc a)) (hc b)
  intro a
  by_contra ha
  let w (b : Fin (n + 1)) : ℤ := if T.joined Set.univ root b then 0 else 1
  have hr : T.joined Set.univ root root := .refl _
  have hw : w root = 0 := by simp [w, hr]
  have hz : (w ∘ root.succAbove) ᵥ* T.reducedIncidence root = 0 := by
    ext j
    have he : T.joined Set.univ (T.tail j) (T.head j) := .rel _ _ ⟨j, Set.mem_univ _, rfl, rfl⟩
    have heq : T.joined Set.univ root (T.head j) ↔ T.joined Set.univ root (T.tail j) :=
      ⟨fun hc ↦ .trans _ _ _ hc (.symm _ _ he), fun hc ↦ .trans _ _ _ hc he⟩
    simp [reduced_vecMul_potential T root w hw, w, heq]
  have hinj := (T.reducedIncidence root).transpose.mulVec_injective_of_det_ne_zero
    (by simpa using h)
  have hz' : w ∘ root.succAbove = 0 := hinj (by simpa [mulVec_transpose] using hz)
  have har : a ≠ root := fun he ↦ ha (he ▸ hr)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq har
  simpa [w, ha] using congrFun hz' j

private theorem forest_of_det {n : ℕ} (T : Digraph (n + 1) n) (root : Fin (n + 1))
    (h : (T.reducedIncidence root).det ≠ 0) : T.Forest := by
  intro j hj
  obtain ⟨x, hx, hs⟩ := joined_flow hj
  rw [← incidence_col, ← mulVec_single_one] at hx
  have he : x = Pi.single j 1 := (T.reducedIncidence root).mulVec_injective_of_det_ne_zero h
    (by simpa only [reduced_mulVec] using congrArg (fun y ↦ y ∘ root.succAbove) hx)
  have := hs j (by simp)
  simp [he] at this

theorem reduced_det_iff_tree {n : ℕ} (T : Digraph (n + 1) n) (root : Fin (n + 1)) :
    (T.reducedIncidence root).det ≠ 0 ↔ T.Tree := by
  refine ⟨fun h ↦ ⟨forest_of_det T root h, connected_of_det T root h⟩, fun h ↦ ?_⟩
  obtain ⟨U, hU⟩ := connected_rightInverse h.2 root
  exact (isUnit_det_of_right_inverse hU).ne_zero

private theorem unit_mem_sign {a : ℤ} (h : IsUnit a) : a ∈ Set.range SignType.cast := by
  rcases Int.isUnit_iff.mp h with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩

/-- Collapse all unselected vertices to the root. Every square incidence minor
is itself a reduced incidence determinant, even when its columns include loops. -/
theorem incidence_tu {v e : ℕ} (G : Digraph v e) : TotallyUnimodular G.incidence := by
  classical
  intro k f g hf _
  let p (a : Fin v) : Fin (k + 1) := if h : ∃ i, f i = a then h.choose.succ else 0
  have hp (a i) : p a = i.succ ↔ a = f i := by
    by_cases h : ∃ j, f j = a
    · simp only [p, dite_eq_left h, Fin.succ_inj]
      exact ⟨fun he ↦ he ▸ h.choose_spec.symm, fun he ↦ hf (h.choose_spec.trans he)⟩
    · have ha : a ≠ f i := fun he ↦ h ⟨i, he.symm⟩
      simp [p, h, ha, Ne.symm (Fin.succ_ne_zero i)]
  let T : Digraph (k + 1) k := ⟨p ∘ G.tail ∘ g, p ∘ G.head ∘ g⟩
  have hminor : G.incidence.submatrix f g = T.reducedIncidence 0 := by
    ext i j
    simp [T, Digraph.reducedIncidence, Digraph.incidence, hp]
  rw [hminor]
  by_cases hd : (T.reducedIncidence 0).det = 0
  · exact ⟨0, hd.symm⟩
  · obtain ⟨U, hu⟩ := connected_rightInverse (connected_of_det T 0 hd) 0
    exact unit_mem_sign (isUnit_det_of_right_inverse hu)

theorem networkMatrices : NetworkMatrices := by
  classical
  intro n s T G root ht
  let L := T.reducedIncidence root
  let N := G.reducedIncidence root
  let M := pathMatrix T G
  obtain ⟨U, hU⟩ := connected_rightInverse ht.2 root
  have hu : IsUnit L.det := isUnit_det_of_right_inverse hU
  have hLM : L * M = N := by
    have hp := incidence_mul_path (T := T) (G := G) ⟨ht.1, fun j ↦ ht.2 _ _⟩
    exact congrArg (fun A : Mat ℤ (n + 1) s ↦ A.submatrix root.succAbove id) hp
  have he : M = L⁻¹ * N := by
    rw [← hLM, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  refine ⟨Int.isUnit_iff_natAbs_eq.mp hu, hLM, he, ?_⟩
  change TotallyUnimodular M
  rw [he]
  apply tu_basis_coordinates _ _ _ hu
  let H : Digraph (n + 1) (n + s) :=
    ⟨Fin.addCases T.tail G.tail, Fin.addCases T.head G.head⟩
  let g : Fin n ⊕ Fin s → Fin (n + s) := Sum.elim (Fin.castAdd s) (Fin.natAdd n)
  have hB : L.fromCols N = H.incidence.submatrix root.succAbove g := by
    ext i (j | j) <;> simp [L, N, H, g, Digraph.reducedIncidence, Digraph.incidence]
  rw [hB]
  exact (incidence_tu H).submatrix _ _

end GroupOptimization.Polyhedra
