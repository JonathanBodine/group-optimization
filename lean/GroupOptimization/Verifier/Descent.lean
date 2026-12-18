import GroupOptimization.Verifier.Gluing

/-!
# From a rational projection to total unimodularity

A certificate check by linear algebra only guarantees a lift of a
positive multiple of a requested vector. If the multiple is even,
normalize the virtual keys and subtract a ternary lift of the resulting
parities. This makes every coordinate divisible by two and does not
change the projected free vector. Dividing through reduces the
multiple. An odd multiple gives the required sign pattern immediately.
-/

namespace GroupOptimization.Verifier

open Polyhedra StarRefinement Matrix

variable {p n : ℕ} {A : Mat ℤ p n} {T : SumTree} {v w : Vec ℤ n} {q r : ℕ}

theorem Lifts.add (hv : Lifts T p v q) (hw : Lifts T p w r) :
    Lifts T p (v+w) (q*r) := by
  obtain ⟨hq,x,hx,he⟩ := hv
  obtain ⟨hr,y,hy,hf⟩ := hw
  refine ⟨Nat.mul_pos hq hr, _, (hx.scale r).add (hy.scale q), fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, hf, Nat.cast_mul]
  ring

theorem Lifts.scale (hv : Lifts T p v q) (s : ℤ) : Lifts T p (s • v) q := by
  obtain ⟨hq,x,hx,he⟩ := hv
  refine ⟨hq, _, hx.scale s, fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, he]
  ring

theorem Projection.lifts (h : Projection T A) (v : Vec ℤ n) : ∃ q, Lifts T p v q := by
  have ht (s : Finset (Fin n)) : ∃ q, Lifts T p (fun i ↦ if i ∈ s then v i else 0) q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by decide, 0, ker_zero T, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨r,hr⟩ := h.spans j
      have he : (fun i ↦ if i ∈ insert j s then v i else 0) =
          (fun i ↦ if i ∈ s then v i else 0) +
            (v j) • (fun i ↦ if i = j then (1 : ℤ) else 0) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [hj]
        simp [hi]
      rw [he]
      exact ⟨_, hq.add (hr.scale _)⟩
  simpa using ht Finset.univ

private theorem half {x y : Vector} (hx : Ker T x) (hy : Ker T y)
    (h : ∀ a, Matches (y a) (x a)) :
    Ker T (fun a ↦ (x a - y a) / 2) := by
  have he : (2 : ℤ) • (fun a ↦ (x a - y a) / 2) = x-y := by
    funext a
    change 2 * ((x a - y a) / 2) = x a - y a
    have := (h a).2
    omega
  exact Ker.divide (by decide : (2 : ℤ) ≠ 0) (he.symm ▸ hx.sub hy)

theorem Shape.descend (h : Shape T (p+n)) (hv : Lifts T p v q) :
    ∃ y, Ker T y ∧ (∀ i, Ternary (y i)) ∧ ∀ j, y (p+j.val) % 2 = v j % 2 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    obtain ⟨hq,x,hx,he⟩ := hv
    obtain ⟨z,hz,ha,hs⟩ := h.normalize hx
    obtain ⟨y,hy,hm⟩ := h.ternary hz hs
    have hf (j : Fin n) : z (p+j.val) = (q : ℤ) * v j := by
      rw [ha _ (by omega), he]
    have hb (j : Fin n) : y (p+j.val) % 2 = (q : ℤ) % 2 * (v j % 2) % 2 := by
      rw [(hm _).2, hf, ← Int.mul_emod]
    by_cases ho : (q : ℤ) % 2 = 1
    · exact ⟨y, hy, fun _ ↦ (hm _).1, fun j ↦ by simp [hb, ho]⟩
    have hr : (q : ℤ) % 2 = 0 := by omega
    refine ih (q / 2) (by omega) ⟨by omega, _, half hz hy hm, fun j ↦ ?_⟩
    have he : y (p+j.val) = 0 := (hm _).zero (by rw [hf, Int.mul_emod, hr]; simp)
    have hq' : (q : ℤ) = ((q/2 : ℕ) : ℤ) * 2 := by omega
    change (z (p+j.val) - y (p+j.val)) / 2 = _
    rw [he, sub_zero, hf, hq', mul_right_comm, Int.mul_ediv_cancel _ (by decide)]

theorem certified (h : Shape T (p+n)) (ha : Projection T A) : TotallyUnimodular A := by
  apply tu_iff_signing.mpr
  intro v
  obtain ⟨q,hq⟩ := ha.lifts v
  obtain ⟨x,hx,hu,hv⟩ := h.descend hq
  refine ⟨fun j ↦ x (p+j.val), fun j ↦ ⟨hu _, hv j⟩, fun i ↦ ?_⟩
  have he := ha.equations x hx i
  have ht := hu i.val
  unfold Ternary at *
  omega

end GroupOptimization.Verifier
