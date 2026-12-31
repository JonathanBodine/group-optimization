import GeneralDeltaChallenges.PortWings

/-! # Numbering the rows and labels of a private system -/

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Finset Matrix Function Circuits GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {R L : Type} [Fintype L] {h n : ℕ}

private theorem kernel (M : Matrix R L ℤ) (e : Fin h ≃ R) (d : Fin n ≃ L) (x : Fin n → ℤ) :
    M.submatrix e d *ᵥ x = 0 ↔ M *ᵥ (x ∘ d.symm) = 0 := by
  rw [submatrix_mulVec_equiv]
  constructor
  · intro hz
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun hz k
  intro hz
  rw [hz]
  rfl

/-- A competing real kernel vector can be pulled back to the numbered
labels. The gcd on the original labels divides every numbered entry. -/
private theorem unnumber {M : Matrix R L ℤ} {e : Fin h ≃ R} {d : Fin n ≃ L}
    {z : Fin n → ℤ} (c : Circuit (null (M.submatrix e d)) z) :
    Circuit (null M) (z ∘ d.symm) := by
  refine ⟨⟨?_,mem_null.mpr ((kernel M e d z).mp (mem_null.mp c.elementary.mem)),?_⟩,?_⟩
  · intro zero
    apply c.elementary.ne
    apply realVec_eq_zero.mpr
    funext i
    simpa using congrFun (realVec_eq_zero.mp zero) (d i)
  · intro y hy ne sub
    rw [support_realVec] at sub ⊢
    have mem : y ∘ d ∈ null (M.submatrix e d) := by
      change (realMat M).submatrix e d *ᵥ (y ∘ d) = 0
      change realMat M *ᵥ y = 0 at hy
      rw [submatrix_mulVec_equiv,comp_assoc,Equiv.self_comp_symm,comp_id,hy]
      rfl
    have nz : y ∘ d ≠ 0 := by
      intro zero
      apply ne
      funext j
      obtain ⟨i,rfl⟩ := d.surjective j
      exact congrFun zero i
    have incl : support (y ∘ d) ⊆ support (realVec z) := by
      rw [support_realVec]
      intro i hi
      simpa [mem_support] using sub (show d i ∈ support y from hi)
    have same := c.elementary.minimal _ mem nz incl
    rw [support_realVec] at same
    refine Set.Subset.antisymm sub fun j hj ↦ ?_
    obtain ⟨i,rfl⟩ := d.surjective j
    exact same.symm.subset (show i ∈ support z by simpa [mem_support] using hj)
  apply Nat.eq_one_of_dvd_one
  rw [← c.primitive]
  apply Finset.dvd_gcd
  intro i _
  simpa using gcd_dvd (s := univ) (f := fun j ↦ ((z ∘ d.symm) j).natAbs) (mem_univ (d i))

theorem number : Number := by
  intro J R L _ t h n π M P links data e d
  refine ⟨⟨π ∘ d,data.sites,data.polarity,links,data.tu.submatrix e d,
    ?_,data.arity,data.signs,?_⟩,rfl⟩
  · intro x hx b
    apply (kernel M e d _).mpr
    have split := data.split _ ((kernel M e d x).mp hx) b
    simpa [portion,comp_def] using split
  intro b z circ part
  have owned : ∀ j, (z ∘ d.symm) j ≠ 0 → π j = b := by
    intro j hj
    by_contra miss
    exact hj (part (d.symm j) (by simpa using miss))
  obtain ⟨⟨sites,balance⟩,allowed⟩ := data.exports _ (unnumber circ) b owned
  rw [submatrix_mulVec_equiv,comp_id]
  exact ⟨sites,allowed,balance⟩

end GroupOptimization.GeneralDeltaIP.PortLinks
