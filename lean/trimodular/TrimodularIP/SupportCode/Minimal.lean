import TrimodularIP.SupportCode.Test

/-! # One deletion test per position, preserving the global minimum cost -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.SupportCode

open Matrix Finset Function Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM
open GroupSFM.Machine Representatives
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {r : Vec ℤ m} {x : Vec ℚ m} {y : Vec ℝ n}
  {S U : Finset (Fin m)} {b : ℚ}

def trim (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) (b : ℚ)
    (S : Finset (Fin m)) (j : Fin m) :=
  if Accept A r x b (S.erase j) then S.erase j else S

def scan (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) (b : ℚ) : ℕ → Finset (Fin m)
  | 0 => univ
  | k+1 =>
    let S := scan A r x b k
    if h : k < m then trim A r x b S ⟨k,h⟩ else S

theorem scan_step (i : Fin m) :
    scan A r x b (i.val+1) = trim A r x b (scan A r x b i.val) i := by
  simp only [scan,dite_eq_left i.isLt]

theorem scan_spec (hx : 0 ≤ x) (h : Admits A r x b univ) {k : ℕ} (hk : k ≤ m) :
    Admits A r x b (scan A r x b k) ∧
      ∀ j ∈ scan A r x b k, j.val < k → ¬ Admits A r x b ((scan A r x b k).erase j) := by
  induction k with
  | zero => exact ⟨h,fun j _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨he,hm⟩ := ih (by omega)
    rw [scan_step (⟨k,hk⟩ : Fin m),trim]
    split
    · rename_i yes
      refine ⟨(accepts_iff hx).mp yes,fun j hj hjk ha ↦ ?_⟩
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have hne' : j.val ≠ k := fun e ↦ hne (Fin.ext e)
      exact hm j hj' (by omega) (ha.mono (erase_subset_erase _ (erase_subset _ _)))
    rename_i no
    refine ⟨he,fun j hj hjk ha ↦ ?_⟩
    by_cases hj' : j.val = k
    · rw [show j = ⟨k,hk⟩ by exact Fin.ext hj'] at ha
      exact no ((accepts_iff hx).mpr ha)
    exact hm j hj (by omega) ha

def chosen (A : Mat ℤ m n) (r : Vec ℤ m) (x : Vec ℚ m) :=
  scan A r x (optimum A r x) m

theorem minimal (hx : 0 ≤ x) (A : Mat ℤ m n) (r : Vec ℤ m) :
    Admits A r x (optimum A r x) (chosen A r x) ∧
      ∀ S ⊆ chosen A r x, Admits A r x (optimum A r x) S → S = chosen A r x := by
  obtain ⟨he,hm⟩ := scan_spec hx (initial hx A r).1 (le_refl m)
  refine ⟨he,fun S hs ha ↦ Subset.antisymm hs fun i hi ↦ ?_⟩
  by_contra hn
  refine hm i hi i.isLt (ha.mono ?_)
  exact fun j hj ↦ mem_erase.mpr ⟨fun e ↦ hn (e ▸ hj),hs hj⟩

end GroupOptimization.TrimodularIP.UnitBox.SupportCode
