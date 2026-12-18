import GroupOptimization.LP.Price
import GroupOptimization.LP.Product

/-!
# Charging the secondary objective

The number of multiplications for each power is bounded by a dimension.
The base is a scalar register, never used to control a loop. All operations
on the integral data take place in the exact rational registers.
-/

namespace GroupOptimization.LP

open GroupSFM.Machine Polyhedra

def rational {m n : ℕ} (A : Mat ℤ m n) : Mat ℚ m n := A.map (Int.castRingHom ℚ)

theorem mass_cast {m n : ℕ} (A : Mat ℤ m n) (c : Vec ℤ n) :
    (mass A c : ℚ) = 1 + ∑ j, (|(c j : ℚ)| + ∑ i, |(A i j : ℚ)|) := by
  simp [mass]

theorem perturb_cast {m n : ℕ} (A : Mat ℤ m n) (c : Vec ℤ n) :
    intVec ℚ (perturb A c) = fun j ↦
      (radix A c : ℚ) ^ m * c j + ∑ i : Fin m, (radix A c : ℚ)^i.val * A i j := by
  ext j
  simp [intVec, perturb]

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
variable {A : ∀ u, Mat ℤ (m u) (n u)} {c : ∀ u, Vec ℤ (n u)}

theorem mass_program (ha : SP E (fun u ↦ .mat (rational (A u))))
    (hc : SP E (fun u ↦ .rats (intVec ℚ (c u)))) :
    SP E (fun u ↦ .rat (mass (A u) (c u))) := by
  have h : SP E (fun u ↦ .rat (∑ j : Fin (n u), (|(c u j : ℚ)| +
      ∑ i : Fin (m u), |(A u i j : ℚ)|))) := by
    refine hc.len.sumQ fun D l hj ↦ ?_
    have z : SP D (fun p ↦ .rat ((c p.1 p.2 : ℚ))) :=
      (hc.pull l).entry (j := fun p : Steps n ↦ p.2) hj
    refine z.absQ.addQ (s := fun p ↦ ∑ i : Fin (m p.1), |(A p.1 i p.2 : ℚ)|)
      (Q := fun _ _ ↦ True) ?_
    refine (ha.pull l).len.sumQ fun D' l' hi ↦ ?_
    have hr := ((ha.pull l).pull l').line (i := fun p : Steps (fun q : Steps n ↦ m q.1) ↦ p.2) hi
    exact (hr.entry (j := fun p : Steps (fun q : Steps n ↦ m q.1) ↦ p.1.2) (hj.pull l')).absQ
  exact ((Run.oneQ E).addQ h).congr fun u ↦ congrArg Value.rat (mass_cast _ _).symm

theorem radix_program (ha : SP E (fun u ↦ .mat (rational (A u))))
    (hc : SP E (fun u ↦ .rats (intVec ℚ (c u)))) :
    SP E (fun u ↦ .rat (radix (A u) (c u))) := by
  have h := ((hc.len.castQ.addQ (Run.oneQ E)).mulQ (mass_program ha hc)).powQ hc.len
  exact ((ha.len.castQ.mulQ h).addQ (Run.oneQ E)).congr fun _ ↦ by simp [radix, cap]

theorem perturb_program (ha : SP E (fun u ↦ .mat (rational (A u))))
    (hc : SP E (fun u ↦ .rats (intVec ℚ (c u)))) :
    SP E (fun u ↦ .rats (intVec ℚ (perturb (A u) (c u)))) := by
  refine (radix_program ha hc).share fun D l hB _ ↦ ?_
  have hx : SP D (fun u ↦ .mat (rational (A u))) := ha.pull l
  have hy : SP D (fun u ↦ .rats (intVec ℚ (c u))) := hc.pull l
  have h : SP D (fun u ↦ .rats (fun j : Fin (n u) ↦
      (radix (A u) (c u) : ℚ) ^ m u * c u j +
        ∑ i : Fin (m u), (radix (A u) (c u) : ℚ) ^ i.val * A u i j)) := by
    refine hy.len.vector fun D' l' hj ↦ ?_
    refine (((hB.powQ hx.len).pull l').mulQ ((hy.pull l').entry (j := fun p ↦ p.2) hj)).addQ (Q := fun _ _ ↦ True) ?_
    refine (hx.pull l').len.sumQ fun D'' l'' hi ↦ ?_
    have hr := ((hx.pull l').pull l'').line (i := fun p : Steps (fun q : Steps n ↦ m q.1) ↦ p.2) hi
    have hz : SP D'' (fun p ↦ .rat (A p.1.1 p.2 p.1.2 : ℚ)) :=
      hr.entry (j := fun p : Steps (fun q : Steps n ↦ m q.1) ↦ p.1.2) (hj.pull l'')
    exact (((hB.pull l').pull l'').powQ hi).mulQ hz
  exact h.congr fun _ ↦ congrArg Value.rats (perturb_cast _ _).symm

end GroupOptimization.LP
