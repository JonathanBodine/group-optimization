import GroupOptimization.TU.Basic

/-!
# Ghouila-Houri in parity form

One can sign an arbitrary mod-two vector so that both the signing and
its image under a TU matrix are ternary. This specializes to a lifting
principle for every binary kernel vector. The converse for arbitrary
vectors will allow us to certify total unimodularity of a projected
kernel without checking the full matroid decomposition promises.
-/

namespace GroupOptimization.Verifier

open Polyhedra Matrix

variable {m n : ℕ} {A : Mat ℤ m n}

def Matches (u x : ℤ) : Prop := Ternary u ∧ u % 2 = x % 2

def signing (s p : Finset (Fin n)) (j : Fin n) : ℤ :=
  (if j ∈ p then 1 else 0) - (if j ∈ s \ p then 1 else 0)

theorem action (A : Mat ℤ m n) (s p : Finset (Fin n)) (i : Fin m) :
    (A *ᵥ signing s p) i = (∑ j ∈ p, A i j) - ∑ j ∈ s \ p, A i j := by
  simp [mulVec, dotProduct, signing, mul_sub, mul_ite, Finset.sum_sub_distrib,
    ← Finset.sum_filter]
  congr 1
  ext j
  simp

theorem tu_iff_signing : TotallyUnimodular A ↔ ∀ x : Vec ℤ n,
    ∃ u : Vec ℤ n, (∀ j, Matches (u j) (x j)) ∧ ∀ i, Ternary ((A *ᵥ u) i) := by
  rw [(ghouilaHouri _ _ _).1]
  constructor
  · intro ht x
    let s := Finset.univ.filter fun j ↦ x j % 2 = 1
    obtain ⟨p, hp, h⟩ := ht s
    refine ⟨signing s p, fun j ↦ ?_, fun i ↦ by rw [action]; exact h i⟩
    have hs : j ∈ s ↔ x j % 2 = 1 := by simp [s]
    by_cases hj : j ∈ p
    · simp [Matches, Ternary, signing, hj, hs.mp (hp hj)]
    · by_cases hi : j ∈ s
      · simp [Matches, Ternary, signing, hj, hi, hs.mp hi]
      · simp [Matches, Ternary, signing, hj, hi]
        have hn : x j % 2 ≠ 1 := mt hs.mpr hi
        have h₁ := Int.emod_nonneg (x j) (by decide : (2 : ℤ) ≠ 0)
        have h₂ := Int.emod_lt_of_pos (x j) (by decide : (0 : ℤ) < 2)
        omega
  · intro ht s
    obtain ⟨u, hu, hv⟩ := ht (fun j ↦ if j ∈ s then 1 else 0)
    let p := s.filter fun j ↦ u j = 1
    have h : signing s p = u := by
      funext j
      have hj := hu j
      obtain ⟨h | h | h, ht⟩ := hj <;> by_cases hj : j ∈ s <;>
        simp [signing, p, h, hj] at ht ⊢
    refine ⟨p, Finset.filter_subset .., fun i ↦ ?_⟩
    rw [← action, h]
    exact hv i

theorem binary_signing (h : TotallyUnimodular A) (x : Vec ℤ n)
    (hx : A.map (Int.castRingHom (ZMod 2)) *ᵥ (fun j ↦ (x j : ZMod 2)) = 0) :
    ∃ u : Vec ℤ n, (∀ j, Matches (u j) (x j)) ∧ A *ᵥ u = 0 := by
  obtain ⟨u, hu, hv⟩ := tu_iff_signing.mp h x
  refine ⟨u, hu, ?_⟩
  have he : (Int.castRingHom (ZMod 2)) ∘ u = (fun j ↦ (x j : ZMod 2)) := by
    funext j
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (hu j).2
  ext i
  have hi : ((A *ᵥ u) i : ZMod 2) = 0 := by
    rw [← he] at hx
    have hq := congrFun hx i
    rw [← RingHom.map_mulVec] at hq
    exact hq
  have ht := hv i
  rcases ht with ht | ht | ht
  · exact ht
  · simp [ht] at hi
  · simp [ht] at hi

theorem kernel_signing (h : TotallyUnimodular A) {x : Vec ℤ n}
    (hx : A *ᵥ x = 0) :
    ∃ u : Vec ℤ n, (∀ j, Matches (u j) (x j)) ∧ A *ᵥ u = 0 := by
  apply binary_signing h x
  change A.map (Int.castRingHom (ZMod 2)) *ᵥ (Int.castRingHom (ZMod 2) ∘ x) = 0
  ext
  rw [← RingHom.map_mulVec, hx]
  simp

end GroupOptimization.Verifier
