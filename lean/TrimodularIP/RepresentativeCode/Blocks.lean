import TrimodularIP.RepresentativeCode.BatchCode

/-! # Flattening an exterior block and its signed-copy block -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Sites Function

variable {k : ℕ} {U : Submodule ℝ (Fin (n+k) → ℝ)}
    {V : Submodule ℝ (Fin n ⊕ Fin k → ℝ)}

def blocks {α : Type} (x : Fin (n+k) → α) : Fin n ⊕ Fin k → α := x ∘ finSumFinEquiv

@[simp] theorem blocks_left {α : Type} (x : Fin (n+k) → α) (i : Fin n) :
    blocks x (.inl i : Fin n ⊕ Fin k) = x (i.castAdd k) := rfl

@[simp] theorem blocks_right {α : Type} (x : Fin (n+k) → α) (j : Fin k) :
    blocks x (.inr j : Fin n ⊕ Fin k) = x (j.natAdd n) := rfl

theorem blocks_inj (n k : ℕ) {α : Type} : Injective (@blocks n k α) :=
  fun _ _ h ↦ funext fun i ↦ by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
    exact congrFun h j

theorem blocks_dot {α : Type} [CommRing α] (x y : Fin (n+k) → α) :
    blocks x ⬝ᵥ blocks y = x ⬝ᵥ y :=
  Equiv.sum_comp finSumFinEquiv fun i ↦ x i * y i

def Matches (U : Submodule ℝ (Fin (n+k) → ℝ)) (V : Submodule ℝ (Fin n ⊕ Fin k → ℝ)) :=
  ∀ x, x ∈ U ↔ blocks x ∈ V

namespace Matches
variable (h : Matches U V)
include h

theorem circuit {q} (hq : Circuits.Circuit U q) : Circuits.Circuit V (blocks q) := by
  refine ⟨⟨fun he ↦ hq.elementary.ne (blocks_inj n k (show blocks (realVec q) = blocks 0 from he)),
    (h _).mp hq.elementary.mem,?_⟩,?_⟩
  · intro y hy hn hs
    let z := y ∘ finSumFinEquiv.symm
    have he : blocks (n := n) (k := k) z = y := by ext; simp [blocks,z]
    have hm : z ∈ U := (h _).mpr (he.symm ▸ hy)
    have hz : z ≠ 0 := by intro e;rw [e] at he;exact hn he.symm
    have hsub : support z ⊆ support (realVec q) := by
      intro i hi
      obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
      exact hs (show j ∈ support y by rw [← he]; exact hi)
    have e := hq.elementary.minimal z hm hz hsub
    exact Set.Subset.antisymm hs (fun j hj ↦ by
      rw [← he]; exact (show support (realVec q) ⊆ support z by rw [e]) (a := finSumFinEquiv j) hj)
  · apply Nat.eq_one_of_dvd_one
    rw [← hq.primitive]
    apply Finset.dvd_gcd
    intro i _
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
    exact gcd_dvd (f := fun a ↦ (blocks q a).natAbs) (mem_univ j)

theorem unit (hv : UnitSpace V) : UnitSpace U := by
  refine ⟨fun x hx f ↦ (h _).mpr (hv.stable _ ((h _).mp hx) f),fun q hq i ↦ ?_⟩
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
  exact hv.unit _ (h.circuit hq) j

end Matches

def extendZeros {α : Type} [Zero α] (k : ℕ) (x : Fin n → α) : Fin (n+k) → α :=
  Fin.append x 0

@[simp] theorem blocks_zeros {α : Type} [Zero α] (k : ℕ) (x : Fin n → α) :
    blocks (extendZeros k x) = pad (Fin k) x := by
  ext i
  cases i <;> simp [extendZeros,pad]

@[simp] theorem extend_real (k : ℕ) (x : Fin n → ℤ) :
    realVec (extendZeros k x) = extendZeros k (realVec x) := by
  apply blocks_inj n k
  change realVec (blocks (extendZeros k x)) = _
  rw [blocks_zeros,blocks_zeros,cast_pad]

theorem extend_mono {α : Type} [Zero α] [Preorder α] (k : ℕ) {x y : Fin n → α} (h : x ≤ y) :
    extendZeros k x ≤ extendZeros k y := by
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
  change blocks (extendZeros k x) j ≤ blocks (extendZeros k y) j
  rw [blocks_zeros,blocks_zeros]
  exact pad_mono _ h j

theorem extend_nn {α : Type} [Zero α] [Preorder α] (k : ℕ) {x : Fin n → α} (h : 0 ≤ x) :
    0 ≤ extendZeros k x := by
  simpa [show extendZeros k (0 : Fin n → α) = 0 by
    apply blocks_inj n k; rw [blocks_zeros]; ext j; cases j <;> rfl] using extend_mono k h

end GroupOptimization.TrimodularIP.RepresentativeCode
