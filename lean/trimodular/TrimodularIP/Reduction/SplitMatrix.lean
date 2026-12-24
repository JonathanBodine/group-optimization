import TrimodularIP.Reduction.Extension

/-!
# The split matrix and all its full minors, Proposition 2.3 Step 3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

/-- Each private column belongs to one row p j. The columns of A come
first. The row indexed by inl i is the last row of block i in the paper. -/
def splitMatrix (A : Matrix ι (Fin n) ℤ) (p : Fin r → ι) :
    Matrix (ι ⊕ Fin r) (Fin (n+r)) ℤ :=
  Matrix.of fun
    | .inl i => Fin.append (A i) (fun j ↦ if p j = i then -1 else 0)
    | .inr k => Fin.append (fun _ : Fin n ↦ (0 : ℤ)) (fun j ↦ if j = k then 1 else 0)

variable (A : Matrix ι (Fin n) ℤ)

def keep (i : ι ⊕ Fin r) : ι ⊕ Fin (r+1) := Sum.map id Fin.castSucc i

theorem keep_old (p : Fin (r+1) → ι) (i : ι ⊕ Fin r) (j : Fin (n+r)) :
    splitMatrix A p (keep i) j.castSucc =
      splitMatrix A (p ∘ Fin.castSucc) i j := by
  induction j using Fin.addCases with
  | left j =>
    rw [show (j.castAdd r).castSucc = j.castAdd (r+1) from rfl]
    cases i <;> simp [splitMatrix,keep]
  | right j =>
    rw [show (Fin.natAdd n j).castSucc = Fin.natAdd n j.castSucc from rfl]
    cases i <;> simp [splitMatrix,keep]

theorem keep_omit {i : ι ⊕ Fin (r+1)} (hi : i ≠ .inr (Fin.last r)) :
    ∃ j, keep j = i := by
  cases i with
  | inl k => exact ⟨.inl k,rfl⟩
  | inr k =>
    induction k using Fin.lastCases with
    | last => contradiction
    | cast k => exact ⟨.inr k,rfl⟩

theorem split_extension (p : Fin (r+1) → ι) :
    Extension (n := n+r) (splitMatrix (r := r) A (p ∘ Fin.castSucc)) (splitMatrix (r := r+1) A p)
      (.inr (Fin.last r)) (.inl (p (Fin.last r))) := by
  have he : Fin.last (n+r) = Fin.natAdd n (Fin.last r) := rfl
  constructor
  · simp
  · rw [he]
    simp only [splitMatrix,of_apply,Fin.append_right,ite_true]
  · intro j
    induction j using Fin.addCases with
    | left j =>
      rw [show (j.castAdd r).castSucc = j.castAdd (r+1) from rfl]
      simp [splitMatrix]
    | right j =>
      rw [show (Fin.natAdd n j).castSucc = Fin.natAdd n j.castSucc from rfl]
      simp [splitMatrix]
  · rw [he]
    simp only [splitMatrix,of_apply,Fin.append_right,ite_true]
  · intro i hi hi'
    rw [he]
    cases i with
    | inl i =>
      have hn : p (Fin.last r) ≠ i := fun e ↦ hi' (by rw [e])
      simp only [splitMatrix,of_apply,Fin.append_right,ite_eq_right hn]
    | inr k =>
      have hn : Fin.last r ≠ k := fun e ↦ hi (by rw [e])
      simp only [splitMatrix,of_apply,Fin.append_right,ite_eq_right hn]
  · intro i hi
    obtain ⟨k,rfl⟩ := keep_omit hi
    exact ⟨k,keep_old A p k⟩
  · intro k
    exact ⟨keep k,by cases k <;> simp [keep],keep_old A p k⟩

theorem split_zero (p : Fin 0 → ι) (i : ι) (j : Fin n) :
    splitMatrix A p (.inl i) j = A i j := by
  change Fin.append (A i) (fun k ↦ if p k = i then -1 else 0) (Fin.castAdd 0 j) = _
  rw [Fin.append_left]

theorem split_minor {p : Fin r → ι} {f}
    (hf : orderedDet (splitMatrix A p) f ≠ 0) :
    ∃ g, |orderedDet (splitMatrix A p) f| = |orderedDet A g| := by
  induction r with
  | zero =>
    refine ⟨(Sum.elim id Fin.elim0) ∘ f,?_⟩
    unfold orderedDet
    congr 2
    ext i j
    simp only [submatrix_apply,id_eq,Function.comp_apply]
    cases f i with
    | inl k => exact split_zero A p k j
    | inr k => exact k.elim0
  | succ r ih =>
    obtain ⟨g,hg⟩ := (split_extension A p).minor hf
    obtain ⟨k,hk⟩ := ih (abs_pos.mp (hg ▸ abs_pos.mpr hf :
      0 < |orderedDet (splitMatrix A (p ∘ Fin.castSucc)) g|))
    exact ⟨k,hg.trans hk⟩

theorem split_full [Fintype ι] (p : Fin r → ι) (hf : Full A) :
    Full (splitMatrix A p) := by
  induction r with
  | zero =>
    obtain ⟨g,hg⟩ := full_iff.mp hf
    have he : (splitMatrix A p).submatrix (Sum.inl ∘ g) id = A.submatrix g id := by
      ext i j
      exact split_zero A p (g i) j
    exact full_iff.mpr ⟨Sum.inl ∘ g,by unfold orderedDet; rw [he]; exact hg⟩
  | succ r ih => exact (split_extension A p).full (ih _)

end GroupOptimization.TrimodularIP.Short
