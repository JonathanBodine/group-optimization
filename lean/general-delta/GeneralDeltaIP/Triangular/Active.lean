import GeneralDeltaIP.Triangular.Minor
import GeneralDeltaIP.Triangular.Regularity

/-!
# Strict descent across an active gap

The fixed cycle determines a test on parameters. On the middle interval,
subtract its paired parameter from the lifted rows where needed. On the
suffix, the test already vanishes. In either case prepend the active pair
to obtain a strictly longer list on the original lift.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}
  {x : ι → ZMod 2} {t : Fin r → ZMod 2} {C D : Set ι} {f : κ → ι}

/-- An active pair for a fixed lift. -/
structure Active (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) (t : Fin r → ZMod 2) : Prop where
  cycle : x ∈ dual (Binary.rowSpace A)
  apart : Apart x (cocycle A t)
  nonzero : pairing A x t ≠ 0

/-- Nonregularity detected on a projection yields a cycle supported there. -/
theorem exists_active_of_nonregular_project (hl : Lifts A U)
    (S : Set ι) (hn : ¬ Regular (project U S)) :
    ∃ x t, Active A x t ∧ support x ⊆ S := by
  classical
  have h : Restriction A ∅ (Subtype.val : S → ι) (project U S) :=
    hl.restriction_copies _
  obtain ⟨m, X, T, hm, hL, hs, _⟩ := h.lift_list h.vanishing_zero
  have hm0 : 0 < m := lt_of_lt_of_le
    (Nat.pos_of_ne_zero (fun he => hn (tau_eq_zero_iff.mp he))) hm
  let i : Fin m := ⟨0, hm0⟩
  refine ⟨X i, T i, ⟨hL.cycle i, hL.apart i i le_rfl, hL.diagonal i⟩, ?_⟩
  intro e he
  by_contra hne
  apply he (hs i e (by simp) ?_)
  rintro ⟨j, rfl⟩
  exact hne j.property

theorem Active.prepend (ha : Active A x t) {X : Fin k → ι → ZMod 2}
    {T : Fin k → Fin r → ZMod 2} (hl : IsList A X T)
    (hd : ∀ j, Apart x (cocycle A (T j))) (hz : ∀ j, pairing A x (T j) = 0) :
    IsList A (Fin.cons x X) (Fin.cons t T) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ha.cycle
    | succ i => exact hl.cycle i
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ha.apart
      | succ j => exact hd j
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j => exact hl.apart i j (Fin.succ_le_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => exact ha.nonzero
    | succ i => exact hl.diagonal i
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact hz j
      | succ i => exact hl.upper i j (Fin.succ_lt_succ_iff.mp hij)

theorem Active.strict_of_vanishing (ha : Active A x t) (hs : support x ⊆ C)
    (h : Restriction A C f V)
    (hv : Vanishing A C f V (fun i => (halfCycle A x i : ZMod 2))) :
    tau V < maxLength A := by
  obtain ⟨_, X, T, hk, hL, _, ht⟩ := h.lift_list hv
  have hl := ha.prepend hL (fun j e he => (ht j).1 e (hs he)) (fun j => (ht j).2)
  exact lt_of_le_of_lt hk hl.le_maxLength

/-- Contract a superset of the cycle support and delete a superset of the
cocycle support. The resulting grade has strictly smaller length. -/
theorem Active.strict_grade (ha : Active A x t) (hl : Lifts A U)
    (hs : support x ⊆ C) (hCD : C ⊆ D) (hy : Pinned A D t) [Fintype ↥(D \ C)] :
    tau (Flag.grade U C D) < maxLength A := by
  have h := hl.restriction_grade C D
  exact ha.strict_of_vanishing hs h
    (h.vanishing_of_active (fun e he => hy e (hCD he)) (funext fun i => hy _ i.property.1)
      ha.nonzero)

/-- The active gap of 2adcffdd0703a29d(1), with the bound measured on the
given lift. The grade pins the cycle support and omits the cocycle support. -/
theorem Active.gap (ha : Active A x t) (hl : Lifts A U)
    [Fintype ↥((support (cocycle A t))ᶜ \ support x)] :
    tau (Flag.grade U (support x) (support (cocycle A t))ᶜ) < maxLength A :=
  ha.strict_grade hl (Set.Subset.refl _) (fun e he => not_not.mpr (ha.apart e he))
    (fun _ he => not_ne_iff.mp he)

/-- A suffix also costs a position when the test vanishes on every
parameter pinned at the beginning of that suffix. -/
theorem Active.strict_suffix (ha : Active A x t) (hl : Lifts A U)
    (hs : support x ⊆ C) (hz : ∀ u, Pinned A C u → pairing A x u = 0)
    [Fintype ↥((Set.univ : Set ι) \ C)] :
    tau (Flag.grade U C Set.univ) < maxLength A := by
  have h := hl.restriction_grade C Set.univ
  apply ha.strict_of_vanishing hs h
  intro y hy
  obtain ⟨u, hp, he⟩ := (h y).mp hy
  exact ⟨u, hp, he, hz u hp⟩

end GroupOptimization.GeneralDeltaIP.Triangular
