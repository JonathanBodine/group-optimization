import GeneralDeltaIP.Paper6.SignedExchange

/-! # Removing artificial unit rows without decreasing a determinant

For a signed basis B with a unit in position j, each entry of adj(B)'s
j-th column is divisible by det(B). Setting all divisible entries to
zero still annihilates every other signed row, and now the j-th as
well. This lets us use a grounded catalogue to prove the lower bound
even for components with no marks. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Function Module Gain.Reading Stable.Clause
open Stable.Box (act atLit)
open scoped Classical

variable {t m : ℕ} {A : Mat ℤ m t} {B : Mat ℤ t t}

def eraseMultiples (d x : ℤ) : ℤ := if d ∣ x then 0 else x

theorem erase_neg (d x : ℤ) : eraseMultiples d (-x) = -eraseMultiples d x := by
  by_cases h : d ∣ x <;> simp [eraseMultiples,h]

theorem unit_erase (d : ℤ) (x : Vec ℤ t) (i : Literal (Fin t)) :
    unit i ⬝ᵥ (eraseMultiples d ∘ x) = eraseMultiples d (unit i ⬝ᵥ x) := by
  rw [unit_dot,unit_dot]
  rcases i with ⟨i,b⟩
  cases b <;> simp [atLit,act,erase_neg]

theorem signed_erase {v : Vec ℤ t} (s : Simple v) (d : ℤ) (x : Vec ℤ t) (h : v ⬝ᵥ x = 0) :
    v ⬝ᵥ (eraseMultiples d ∘ x) = 0 := by
  rcases s with e | ⟨i,e⟩ | ⟨i,j,_,e⟩
  · rw [e,zero_dotProduct]
  · subst v
    rw [unit_erase,h]; simp [eraseMultiples]
  subst v
  rw [add_dotProduct] at h
  rw [add_dotProduct,unit_erase,unit_erase,eq_neg_of_add_eq_zero_left h,erase_neg,neg_add_cancel]

theorem unit_dvd (s : ∀ k, Simple (B k)) (nz : B.det ≠ 0) (j : Fin t)
    (h : ∃ i, B j = unit i) (v : Vec ℤ t) : B.det ∣ (B.updateRow j v).det := by
  let x := B.adjugate.col j
  have z : B *ᵥ (eraseMultiples B.det ∘ x) = 0 := by
    ext k
    change B k ⬝ᵥ (eraseMultiples B.det ∘ x) = 0
    by_cases e : k = j
    · subst k
      obtain ⟨i,hi⟩ := h
      rw [hi,unit_erase,← hi,adj,ite_eq_left rfl]
      simp [eraseMultiples]
    exact signed_erase (s k) _ _ (by rw [adj,ite_eq_right e])
  have eq : eraseMultiples B.det ∘ x = 0 :=
    (mulVec_injective_of_det_ne_zero nz) (z.trans (mulVec_zero _).symm)
  rw [det_update,dotProduct]
  refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _
  change B.det ∣ x i
  by_contra hn
  have e := congrFun eq i
  change eraseMultiples B.det (x i) = 0 at e
  exact hn (by rw [eraseMultiples,ite_eq_right hn] at e; rw [e]; exact dvd_zero _)

theorem removeUnits (h : LinearIndependent ℚ (overQ A).col)
    (s : ∀ k, Simple (A k)) {B : Mat ℤ t t}
    (sup : ∀ k, B k ∈ Set.range A ∨ ∃ i, B k = unit i) (nz : B.det ≠ 0) :
    ∃ J : Fin t → Fin m, B.det.natAbs ≤ (A.submatrix J id).det.natAbs := by
  by_cases empty : missing A B = ∅
  · obtain ⟨J,e⟩ := inside_of_empty empty
    exact ⟨J,by rw [e]⟩
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨i,hn⟩ := replace h nz j
  have simple (k) : Simple (B k) := by
    rcases sup k with ⟨i,e⟩|u
    · rw [← e]; exact s i
    exact Or.inr (Or.inl u)
  have dvd := unit_dvd simple nz j ((sup j).resolve_left (mem_filter.mp hj).2) (A i)
  have next (k) : (B.updateRow j (A i)) k ∈ Set.range A ∨
      ∃ v, (B.updateRow j (A i)) k = unit v := by
    by_cases e : k = j
    · subst k; exact .inl ⟨i,updateRow_self.symm⟩
    rw [updateRow_ne e]
    exact sup _
  obtain ⟨J,le⟩ := removeUnits h s next hn
  exact ⟨J,(Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr dvd)).trans le⟩
termination_by (missing A B).card
decreasing_by exact missing_drop hj i

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
