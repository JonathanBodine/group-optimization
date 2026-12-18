import GroupOptimization.GroupConstrainedIP.Lemmas.Restore.Extension

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Restore

open Polyhedra Matrix StarRefinement Assembly Signed Finset
open scoped Classical

variable {v e r : ℕ}

private abbrev PathVertex (v : ℕ) {e : ℕ} (extra : Fin e → ℕ) :=
  Fin v ⊕ (Σ j, Fin (extra j))

private abbrev PathSlot {e : ℕ} (extra : Fin e → ℕ) := Σ j, Fin (extra j + 1)

private def pathNode (G : Graph v e) (extra : Fin e → ℕ) (j : Fin e)
    (k : Fin (extra j + 2)) : PathVertex v extra :=
  if h : k.val = 0 then .inl (G.tail j)
  else if h' : k.val = extra j + 1 then .inl (G.head j)
  else .inr ⟨j, ⟨k.val - 1, by have := k.isLt; omega⟩⟩

private def pathPrefix {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) (k : ℕ) : R :=
  ∑ i : Fin q, if i.val < k then y i else 0

private theorem pathPrefix_zero {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) :
    pathPrefix y 0 = 0 := by simp [pathPrefix]

private theorem pathPrefix_end {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) :
    pathPrefix y q = ∑ i, y i := by simp [pathPrefix]

private theorem pathPrefix_succ {q : ℕ} {R : Type} [CommRing R] (y : Fin q → R) (k : Fin q) :
    pathPrefix y (k.val+1) = pathPrefix y k.val + y k := by
  have he (i : Fin q) : (if i.val < k.val + 1 then y i else 0) =
      (if i.val < k.val then y i else 0) + (if i = k then y i else 0) := by
    by_cases h : i = k
    · simp [h]
    · have hn : i.val ≠ k.val := fun he ↦ h (Fin.ext he)
      have hlt : i.val < k.val + 1 ↔ i.val < k.val := by omega
      simp [hlt, h]
  simp only [pathPrefix, he, Finset.sum_add_distrib]
  simp

private theorem path_telescope {q : ℕ} {R : Type} [CommRing R] (p : Fin (q+1) → R)
    (y : Fin q → R) (h : ∀ i, y i = p i.succ - p i.castSucc) :
    ∑ i, y i = p (Fin.last q) - p 0 := by
  have hh (k : Fin (q+1)) : pathPrefix y k.val = p k - p 0 := by
    induction k using Fin.induction with
    | zero => simp [pathPrefix_zero]
    | succ k ih =>
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ, pathPrefix_succ, ih, h]
      abel
  simpa only [Fin.val_last, pathPrefix_end] using hh (Fin.last q)

private def pathPot {R : Type} [CommRing R] (G : Graph v e) (extra : Fin e → ℕ)
    (g : Fin v → R) (y : PathSlot extra → R) : PathVertex v extra → R
  | .inl u => g u
  | .inr ⟨j,k⟩ => g (G.tail j) + pathPrefix (fun i ↦ y ⟨j,i⟩) (k.val+1)

private theorem pathPot_node {R : Type} [CommRing R] (G : Graph v e) (extra : Fin e → ℕ)
    (g : Fin v → R) (y : PathSlot extra → R)
    (hg : ∀ j, ∑ i, y ⟨j,i⟩ = g (G.head j) - g (G.tail j))
    (j) (k : Fin (extra j+2)) :
    pathPot G extra g y (pathNode G extra j k) =
      g (G.tail j) + pathPrefix (fun i ↦ y ⟨j,i⟩) k.val := by
  by_cases h : k.val = 0
  · simp [pathNode, h, pathPot, pathPrefix_zero]
  by_cases h' : k.val = extra j + 1
  · simp [pathNode, h', pathPot, pathPrefix_end, hg]
  simp only [pathNode, dite_eq_right h, dite_eq_right h', pathPot]
  congr 2
  omega

private theorem pathNode_adjacent {G : Graph v e} (hl : G.Loopless) (extra : Fin e → ℕ)
    (j) (k : Fin (extra j+1)) : pathNode G extra j k.castSucc ≠ pathNode G extra j k.succ := by
  have hk := k.isLt
  have hlt : k.val ≠ extra j+1 := by omega
  simp only [pathNode, Fin.val_castSucc, Fin.val_succ, dite_eq_right hlt, Nat.add_one_ne_zero,
    dite_false]
  split <;> split <;> simp_all [hl j]
  omega

def total {n m : ℕ} (c : Fin m → Fin n) (y : Fin m → Binary) (j : Fin n) :=
  ∑ a : {i // c i = j}, y a

/-- One segment for each prescribed end. The last condition expresses that a
marked vertex has a prescribed segment on each of its incident edges. -/
structure Pins (K : Graph v e) (c : Fin r → Fin e) (P : Fin r → Fin v → Prop) : Prop where
  onto : Function.Surjective c
  meets : ∀ i z, P i z → K.tail (c i) = z ∨ K.head (c i) = z
  only : ∀ i z w, P i z → P i w → z = w
  apart : ∀ i j z, P i z → P j z → c i = c j → i = j
  covers : ∀ z, (∃ i, P i z) → ∀ j, (K.tail j = z ∨ K.head j = z) → ∃ i, P i z ∧ c i = j

variable {K : Graph v e} {c : Fin r → Fin e} {P : Fin r → Fin v → Prop}

private theorem oriented {w : ℕ} {D F : Graph w r} (he : ∀ i,
    (D.tail i = F.tail i ∧ D.head i = F.head i) ∨
    (D.tail i = F.head i ∧ D.head i = F.tail i)) (x : Vec Binary r) :
    Kernel (.cographic _ D) x ↔ Kernel (.cographic _ F) x := by
  have eq (φ : Fin w → Binary) (i) :
      φ (D.head i) - φ (D.tail i) = φ (F.head i) - φ (F.tail i) := by
    rcases he i with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
    rw [a,b,← neg_sub (φ (F.head i)), ZMod.neg_eq_self_mod_two]
  simp only [Kernel,eq]

end GroupOptimization.GroupConstrainedIP.Restore
