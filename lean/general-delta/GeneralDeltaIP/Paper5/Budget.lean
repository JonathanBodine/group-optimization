import GeneralDeltaIP.Paper5.Cube
import Mathlib.GroupTheory.OrderOfElement

/-! # A primary group test with polynomial value indicators

Apply Paper I's augmentation filtration to the image of the group
under multiplication by the part of its order coprime to p. Switching
between basis elements uses the given indicators directly.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open GroupOptimization.Positive.Local GroupOptimization.Positive.Local.Prime

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    {p N : ℕ} [Fact p.Prime] {F : Filtration p H N}

theorem budgetStep {b : Finset V → H} (hb : Budget F univ d b) (a : Finset V → G)
    (φ : G →+ H) (deg : ∀ g, Degree d (fun X ↦ if a X = g then (1 : ZMod p) else 0)) :
    Budget F univ d (fun X ↦ b X + φ (a X)) := by
  intro k Q hq
  let q (z : G) := Q * (basis p (φ z) - 1)
  have pos (z : G) : q z ∈ F.I^(k+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hq (F.diff _)
  let r (z : G) (X : Finset V) := atZero (q z * basis p (b X))
  have low : Low univ (d * (N-k)) (fun X ↦ r (a X) X) := by
    by_cases hk : N ≤ k
    · refine (Low.const 0).congr fun X _ ↦ ?_
      simp [r,F.vanish (show N < k+1 by omega) (pos (a X))]
    have eq : d * (N-k) = d + d * (N-(k+1)) := by
      rw [show N-k = 1 + (N-(k+1)) by omega,mul_add,mul_one]
    rw [eq]
    let f (z : G) (X : Finset V) := (if a X = z then (1 : ZMod p) else 0) * r z X
    refine (Low.sum (s := univ) (a := f) (fun z _ ↦
      (cubeLow (deg z)).mul (hb (pos z)))).congr ?_
    intro X _
    simp [f,ite_mul]
  refine ((hb hq).add low).congr ?_
  intro X _
  unfold r q
  rw [← map_add,basis_add]
  congr 1
  ring

theorem groupTest {J : Type} [Fintype J] (a : J → Finset V → G) (ρ : G)
    (φ : G →+ H) (F : Filtration p H N)
    (deg : ∀ j g, Degree d (fun X ↦ if a j X = g then (1 : ZMod p) else 0)) :
    Degree (d*N) (fun X ↦ if φ (∑ j, a j X) = φ ρ then (1 : ZMod p) else 0) := by
  have aux (S : Finset J) : Budget F univ d (fun X ↦ -φ ρ + ∑ j ∈ S, φ (a j X)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [sum_empty,add_zero] using
        (Budget.const (V := V) (D := univ) (d := d) (H := F) (-φ ρ))
    | @insert i S hi ih =>
      refine (budgetStep ih (a i) φ (deg i)).congr ?_
      intro X _
      rw [sum_insert hi,add_assoc,add_comm _ (φ (a i X))]
  have h := aux univ (k := 0) (Q := 1) (by simp)
  rw [Nat.sub_zero] at h
  refine (degree_of_low h).congr ?_
  intro X
  simp only [one_mul,atZero_basis,neg_add_eq_zero,map_sum]
  split_ifs <;> first | rfl | (exfalso; solve_by_elim [Eq.symm])

end GroupOptimization.GeneralDeltaIP.Paper.S5
