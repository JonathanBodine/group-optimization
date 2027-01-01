import GeneralDeltaChallenges.AstraDiskClusters

/-! # A monotone unit-step map with prescribed values on each coordinate group -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Grid
open scoped Classical

namespace Clusters

variable {n m c v e k : ℕ} {X Y : Set (Vertex n)} {A B : Set (Vertex m)}
    {f : ℕ → ℕ} {g : Vertex n → GroupPair c} {p q : Vertex n}
    {i j : Vertex m} {a b : Fin e → Fin v}
    {M : Marking c v e} {d : Directions e} {cut : Fin e → ℕ}

structure AxisMap (n m : ℕ) (f : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  last : f n = m
  mono : Monotone f
  step : ∀ x, f (x+1) ≤ f x + 1

namespace AxisMap
variable (h : AxisMap n m f)
include h

lemma bound {x} (hx : x ≤ n) : f x ≤ m := (h.mono hx).trans h.last.le

lemma across {x} (hx : x < m) : ∃ y < n, f y = x ∧ f (y+1) = x+1 := by
  have ex : ∃ y, x < f y := ⟨n,by rw [h.last]; exact hx⟩
  let z := Nat.find ex
  have big : x < f z := Nat.find_spec ex
  have up : z ≤ n := Nat.find_min' ex (by rw [h.last]; exact hx)
  have pos : 0 < z := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,h.zero] at big
    omega
  have low : ¬ x < f (z-1) := Nat.find_min ex (show z-1 < z from by omega)
  have l := h.step (z-1)
  rw [Nat.sub_add_cancel pos] at l
  exact ⟨z-1,by omega,by omega,by rw [Nat.sub_add_cancel pos]; omega⟩

lemma full {x} (hx : x ≤ m) : ∃ y ≤ n, f y = x := by
  rcases hx.eq_or_lt with rfl|lt
  · exact ⟨n,le_rfl,h.last⟩
  obtain ⟨y,l,z,_⟩ := h.across lt
  exact ⟨y,l.le,z⟩

end AxisMap

lemma align (size : m ≤ n) (X : Set (Vertex n)) (axis : Bool) (u : Vertex n → ℕ)
    (bounds : ∀ p ∈ X, u p ≤ m ∧ m ≤ coord axis p ∧ coord axis p + m ≤ n)
    (gaps : ∀ p ∈ X, ∀ q ∈ X, u p < u q → coord axis p + m ≤ coord axis q) :
    ∃ f, AxisMap n m f ∧ ∀ p ∈ X, f (coord axis p) = u p := by
  let F (x : ℕ) := max (m - (n - x)) (X.toFinset.sup fun p ↦ u p - (coord axis p - x))
  have low (x) (p) (hp : p ∈ X) : u p - (coord axis p - x) ≤ F x :=
    (Finset.le_sup (f := fun p ↦ u p - (coord axis p - x))
      (Set.mem_toFinset.mpr hp)).trans (le_max_right ..)
  have high (x z) (l : m - (n-x) ≤ z)
      (s : ∀ p ∈ X, u p - (coord axis p-x) ≤ z) : F x ≤ z :=
    max_le l (Finset.sup_le fun p h ↦ s p (Set.mem_toFinset.mp h))
  have endpt (x) : m - (n-x) ≤ F x := le_max_left ..
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_⟩
  · apply Nat.eq_zero_of_le_zero
    apply high _ _ (by omega)
    intro p hp
    have := bounds p hp
    omega
  · apply le_antisymm _ (by have := endpt n; omega)
    apply high _ _ (by omega)
    intro p hp
    have := bounds p hp
    omega
  · intro x y le
    apply high _ _ (by have := endpt y; omega)
    intro p hp
    have := low y p hp
    omega
  · intro x
    apply high _ _ (by have := endpt x; omega)
    intro p hp
    have := low x p hp
    omega
  intro p hp
  have b := bounds p hp
  apply le_antisymm _ (by have := low (coord axis p) p hp; omega)
  apply high _ _ (by omega)
  intro q hq
  have w := bounds q hq
  by_cases t : u p < u q
  · have := gaps p hp q hq t
    omega
  omega

lemma Grouped.axisMap (h : Grouped k X g) (depth : ∀ p ∈ X, Paper.S3.Sparse.deep k p)
    (le : m ≤ k) (size : k ≤ n) (axis : Bool) (s : Fin c → Fin (m+1)) (mono : Monotone s) :
    ∃ f, AxisMap n m f ∧ ∀ p ∈ X,
      f (coord axis p) = (s (if axis then (g p).2 else (g p).1)).val := by
  apply align (le.trans size)
  · intro p hp
    have := depth p hp
    unfold Paper.S3.Sparse.deep at this
    cases axis <;> simp only [coord,Bool.false_eq_true,↓reduceIte] <;> omega
  intro p hp q hq w
  have u : group axis (g p) < group axis (g q) := by
    have lt : (if axis then (g p).2 else (g p).1) <
        (if axis then (g q).2 else (g q).1) :=
      lt_of_not_ge (fun t ↦ (not_le_of_gt w) (mono t))
    cases axis <;> exact lt
  exact le_trans (Nat.add_le_add_left le _) (h p hp q hq axis u).le

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
