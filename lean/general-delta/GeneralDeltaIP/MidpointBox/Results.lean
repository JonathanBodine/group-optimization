import GeneralDeltaIP.MidpointBox.Combine

/-! # Local improvement at the boundary of a temporary box -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset

variable {V : Type} {D : (V → ℤ) → Prop} {F : (V → ℤ) → ℤ} {x z u : V → ℤ}

/-- If the current radius exceeds one, both rounded midpoints decrease it. -/
theorem mid_reduces {a b : ℤ} {n : ℕ} (pos : 0 < n) (h : |b-a| ≤ (n:ℤ)+1) :
    |evenHalf (a+b)-a| ≤ n ∧ |oddHalf (a+b)-a| ≤ n := by
  simp only [abs_le,evenHalf,oddHalf] at h ⊢
  omega

theorem Midpoint.improve [Fintype V] (md : Midpoint D F) (dz : D z)
    (du : D u) (better : F z < F u) :
    ∃ y, D y ∧ F z < F y ∧ ∀ i, |y i - z i| ≤ 1 := by
  suffices aux : ∀ n : ℕ, ∀ v, D v → F z < F v → (∀ i, |v i - z i| ≤ n) →
      ∃ y, D y ∧ F z < F y ∧ ∀ i, |y i - z i| ≤ 1 by
    let dist := fun i ↦ (u i - z i).natAbs
    apply aux (univ.sup dist) u du better
    intro i
    have h : dist i ≤ univ.sup dist := le_sup (f := dist) (mem_univ _)
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr h
  intro n
  induction n with
  | zero =>
    intro v dv bv close
    exact ⟨v,dv,bv,fun i ↦ (close i).trans (by simp)⟩
  | succ n ih =>
    intro v dv bv close
    by_cases e : n = 0
    · exact ⟨v,dv,bv,fun i ↦ by simpa [e] using close i⟩
    obtain ⟨de,do',profit⟩ := md dz dv
    have shrink (i) := mid_reduces (a := z i) (b := v i) (Nat.pos_of_ne_zero e)
      (by simpa using close i)
    by_cases step : F z < F (evenMid z v)
    · exact ih _ de step (fun i ↦ (shrink i).1)
    exact ih _ do' (by omega) (fun i ↦ (shrink i).2)

/-- In a unit move the parity of the starting coordinate decides which
midpoint keeps it fixed. The other midpoint takes the new coordinate. -/
theorem mid_unit {a b : ℤ} (near : |b-a| ≤ 1) :
    (a % 2 = 0 → evenHalf (a+b) = a ∧ oddHalf (a+b) = b) ∧
    (a % 2 = 1 → evenHalf (a+b) = b ∧ oddHalf (a+b) = a) := by
  simp only [abs_le,evenHalf,oddHalf] at near ⊢
  omega

theorem Midpoint.boundary (md : Midpoint D F) (even : ∀ i, x i % 2 = 0)
    (dz : D z) (near : ∀ i, |z i - x i| ≤ 1)
    (best : ∀ v, D v → (∀ i, |v i - x i| ≤ 1) → F v ≤ F z)
    (du : D u) (better : F z < F u) (step : ∀ i, |u i - z i| ≤ 1) :
    D (evenMid z u) ∧ F z < F (evenMid z u) ∧
      (∀ i, |evenMid z u i - z i| ≤ 1) ∧ ∀ i, z i = x i → evenMid z u i = z i := by
  obtain ⟨de,do',profit⟩ := md dz du
  have control : F (oddMid z u) ≤ F z := by
    apply best _ do'
    intro i
    have e := even i
    have bound := near i
    have move := step i
    have rule := mid_unit move
    simp only [oddMid,abs_le] at bound move ⊢
    omega
  refine ⟨de,by omega,?_,?_⟩
  · intro i
    exact (mid_reduces (n := 1) (a := z i) (b := u i) (by decide)
      ((step i).trans (by decide))).1
  intro i eq
  exact ((mid_unit (step i)).1 (by rw [eq,even])).1

theorem midpointBox : MidpointBox := by
  rintro V _ D F x z md even dz near best ⟨u,du,better⟩
  obtain ⟨v,dv,bv,step⟩ := md.improve dz du better
  exact ⟨_,md.boundary even dz near best dv bv step⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
