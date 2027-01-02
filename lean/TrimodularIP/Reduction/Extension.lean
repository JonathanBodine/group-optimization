import TrimodularIP.Reduction.SmallMatrix

/-!
# Proposition 2.3 Step 3, adjoining one private variable

Expand along its unit row if present, otherwise along its private column.
A nonzero maximal minor projects to a maximal minor of equal magnitude.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

variable {A : Matrix ι (Fin n) ℤ} {B : Matrix κ (Fin (n+1)) ℤ} {u q : κ}

structure Extension (A : Matrix ι (Fin n) ℤ) (B : Matrix κ (Fin (n+1)) ℤ)
    (u q : κ) : Prop where
  ne : u ≠ q
  unit : B u (Fin.last n) = 1
  zeros : ∀ j : Fin n, B u j.castSucc = 0
  marked : B q (Fin.last n) = -1
  other : ∀ i, i ≠ u → i ≠ q → B i (Fin.last n) = 0
  old : ∀ i, i ≠ u → ∃ k, ∀ j : Fin n, B i j.castSucc = A k j
  lift : ∀ k, ∃ i, i ≠ u ∧ ∀ j : Fin n, B i j.castSucc = A k j

variable {f : Fin (n+1) → κ}

theorem Extension.unit_minor (h : Extension A B u q) {i} (hi : f i = u) :
    |orderedDet B f| =
    |((B.submatrix f id).submatrix i.succAbove (Fin.last n).succAbove).det| := by
  unfold orderedDet
  rw [det_succ_row _ i,sum_eq_single (Fin.last n)]
  · simp [hi,h.unit,abs_mul,abs_pow]
  · intro j _ hj
    induction j using Fin.lastCases with
    | last => contradiction
    | cast j => simp [hi,h.zeros]
  · simp

theorem Extension.minor (h : Extension A B u q) (hf : orderedDet B f ≠ 0) :
    ∃ g, |orderedDet B f| = |orderedDet A g| := by
  suffices ∃ i : Fin (n+1), (∀ j, f (i.succAbove j) ≠ u) ∧ |orderedDet B f| =
      |((B.submatrix f id).submatrix i.succAbove (Fin.last n).succAbove).det| by
    obtain ⟨i,hi,he⟩ := this
    choose g hg using fun j ↦ h.old _ (hi j)
    refine ⟨g,he.trans ?_⟩
    unfold orderedDet
    congr 2
    ext j k
    simp [hg]
  by_cases hx : ∃ i, f i = u
  · obtain ⟨i,hi⟩ := hx
    exact ⟨i,fun j e ↦ Fin.succAbove_ne i j (injective_of_det hf (e.trans hi.symm)),
      h.unit_minor hi⟩
  push Not at hx
  by_cases hy : ∃ i, f i = q
  · obtain ⟨i,hi⟩ := hy
    refine ⟨i,fun j ↦ hx _,?_⟩
    unfold orderedDet
    rw [det_succ_column _ (Fin.last n),sum_eq_single i]
    · simp [hi,h.marked,abs_mul,abs_pow]
    · intro j _ hj
      have hn : f j ≠ q := fun e ↦ hj (injective_of_det hf (e.trans hi.symm))
      simp [h.other (f j) (hx _) hn]
    · simp
  push Not at hy
  exfalso
  apply hf
  unfold orderedDet
  rw [det_succ_column _ (Fin.last n)]
  exact sum_eq_zero (fun i _ ↦ by simp [h.other (f i) (hx _) (hy _)])

theorem Extension.full [Fintype ι] [Fintype κ] (h : Extension A B u q) (ha : Full A) : Full B := by
  obtain ⟨g,hg⟩ := full_iff.mp ha
  choose k _ hk using fun j ↦ h.lift (g j)
  let e : Fin (n+1) → κ := Fin.snoc k u
  have he : e (Fin.last n) = u := by simp [e]
  have he' : (B.submatrix e id).submatrix (Fin.last n).succAbove
      (Fin.last n).succAbove = A.submatrix g id := by
    ext j l
    simp [e,hk]
  refine full_iff.mpr ⟨e,abs_pos.mp ?_⟩
  rw [h.unit_minor he,he']
  exact abs_pos.mpr hg

end GroupOptimization.TrimodularIP.Short
