import GeneralDeltaIP.DeviceLoads.Branch

/-!
# A uniform bound for a low transfer at any device

A nonzero reading of an original port spends its full binary coordinate.
At a branch the opposite supply estimate controls the mass separately
for each nonzero trace that is not high.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l) {d C k s m : ℕ} {B : Finset (Fin n)}

private theorem original_load (a : Fin N) {t : Transfer} (root : Root t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (atom : ∀ h, Atom D.E (f h))
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, if P.signal (.inl a) (f h) = t then w h else 0) ≤ 1 := by
  refine (sum_le_sum ?_).trans (load a)
  intro h _
  split
  · rename_i trace
    have nz : f h (D.π a) ≠ 0 := by
      intro zero
      apply root.2.2
      rw [← trace]
      funext i
      fin_cases i <;> simp [signal, clip, zero]
    have lo := (work h).pos a
    have hi := (abs_le.mp ((atom h).unit (D.π a))).2
    have one : f h (D.π a) = 1 := by omega
    simp [one]
  · exact mul_nonneg (nn h) (by exact_mod_cast (work h).pos a)

theorem low_load (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (bound : B.card ≤ s) (cap : D.Cap P.R k) (r : Fin N ⊕ Fin l) (A : Arm G)
    (spec : ∀ t a v, A.Attains t a v ↔ P.realize r t a v)
    (t : Transfer) (root : Root t) (low : ¬ A.High m t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (atom : ∀ h, Atom D.E (f h))
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, if P.signal r (f h) = t then w h else 0) ≤
      ((d * ((s + 2) * (C + 1) + k + m) + 1 : ℕ) : ℝ) := by
  rcases r with a | j
  · refine (P.original_load a root f w work atom nn load).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (by positivity)
  · refine (P.branch_load hd center sealed bound cap j A spec t root low f w work nn load).trans ?_
    exact Nat.cast_le.mpr (Nat.le_succ _)

end GroupOptimization.GeneralDeltaIP.Packing.Node
