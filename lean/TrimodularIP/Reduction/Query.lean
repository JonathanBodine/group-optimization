import TrimodularIP.Reduction.Lift

/-!
# The short unit-box query and dimension bounds of Proposition 2.3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

/-- Explicit dimension and entry bounds for the call made in Proposition
2.3. The new instance has m+r rows and n+r variables. -/
structure SmallCall (m n r : ℕ) (X : UnitBox (Fin m ⊕ Fin r) (n+r)) (u : Vec ℤ (n+r)) :
    Prop where
  valid : X.Admissible
  size : r ≤ m * (6*n)
  matrix : ∀ i j, |X.Q i j| ≤ 3
  offset : ∀ i, |X.a i| ≤ 6*(n:ℤ)
  cost : ∀ j, (u j).natAbs ≤ 2 ^ (n + n*n + (12*n^2 + 1)*n)

theorem entries (M : Mat ℤ m n) (hm : ∀ i j, |M i j| ≤ 3) {r : ℕ} (p : Fin r → Fin m)
    (i : Fin m ⊕ Fin r) (j : Fin (n+r)) : |splitMatrix M p i j| ≤ 3 := by
  cases i with
  | inl i =>
    induction j using Fin.addCases with
    | left j => simpa [splitMatrix] using hm i j
    | right j =>
      simp only [splitMatrix,of_apply,Fin.append_right]
      split <;> norm_num
  | inr i =>
    induction j using Fin.addCases with
    | left j => simp [splitMatrix]
    | right j =>
      simp only [splitMatrix,of_apply,Fin.append_right]
      split <;> norm_num

variable {M : Mat ℤ m n} {b : Vec ℤ m} {w : Vec ℤ n} {v : Vec ℚ n}
theorem Proximity.call (h : Proximity M b w v) (hn : 1 ≤ n)
    (hf : Full M) (hd : ∀ f, |orderedDet M f| ≤ 3)
    (hm : ∀ i j, |M i j| ≤ 3) (hb : HasBlock M) {u : Fin n → ℤ}
    (hs : ∀ j, (u j).natAbs ≤ WeightCap n (cutoff n))
    (hu : Preserves w u (cutoff n)) :
    ∃ (r : ℕ) (p : Fin r → Fin m),
      SmallCall m n r ((window M b v).box p) (Strip.pad r u) ∧
      ∀ o, ((window M b v).box p).Optimum (Strip.pad r u) o →
        Best M b w (o.map fun z ↦ shift v + Strip.restrict z) := by
  obtain ⟨r,p,hr,hp⟩ := private_exists (window M b v).k
  have hw := window_bounds hn h.feasible hm
  refine ⟨r,p,⟨(window M b v).admissible p hf hd,?_,entries M hm p,?_,?_⟩,
    fun _ ho ↦ h.box_answer hn hm hb hp hu ho⟩
  · rw [hr]
    have hle (i) : (window M b v).k i - 1 ≤ 6*n := (Nat.sub_le _ _).trans (hw i).2
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hle i)
  · rintro (i|i)
    · change |-(window M b v).l i| ≤ _
      rw [abs_neg]
      exact (hw i).1
    change |(0:ℤ)| ≤ _
    simp
  · intro j
    induction j using Fin.addCases with
    | left j => simpa [Strip.pad] using (hs j).trans (cap_bits n)
    | right j => simp [Strip.pad]

end GroupOptimization.TrimodularIP.Short
