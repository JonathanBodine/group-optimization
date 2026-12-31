import GeneralDeltaChallenges.CubicBonus

/-! # An eleven-term representation of a supermodular three-bit table -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic

open Finset
open scoped Classical

private theorem bits_eta (t : Bits) : t = ![t 0, t 1, t 2] := by
  funext i
  fin_cases i <;> rfl

private theorem pos_part (a : ℤ) : max a 0 = a + max (-a) 0 := by omega

private theorem single (i : Fin 3) :
    (fun k ↦ decide (k = i)) = ![decide (0 = i), decide (1 = i), decide (2 = i)] :=
  bits_eta _

private theorem double (i j : Fin 3) :
    (fun k ↦ decide (k = i) || decide (k = j)) =
      ![decide (0 = i) || decide (0 = j), decide (1 = i) || decide (1 = j),
        decide (2 = i) || decide (2 = j)] :=
  bits_eta _

theorem nonneg (q : Bits → ℤ)
    (sm : ∀ a b, q a + q b ≤ q (a ⊓ b) + q (a ⊔ b)) : ∀ j, 0 ≤ weights q j := by
  have test (a b : Bits) :
      q a + q b ≤ q ![(a 0 ⊓ b 0), (a 1 ⊓ b 1), (a 2 ⊓ b 2)] +
        q ![(a 0 ⊔ b 0), (a 1 ⊔ b 1), (a 2 ⊔ b 2)] := by
    have hs := sm a b
    rw [bits_eta (a ⊓ b), bits_eta (a ⊔ b)] at hs
    exact hs
  have parity (a b c d e f : Bool) := test ![a,b,c] ![d,e,f]
  have p01 := parity true false false false true false
  have p02 := parity true false false false false true
  have p12 := parity false true false false false true
  have r01 := parity true false true false true true
  have r02 := parity true true false false true true
  have r12 := parity true true false true false true
  simp at p01 p02 p12 r01 r02 r12
  intro j
  fin_cases j <;> simp [weights, pair, down, triple, single, double] <;> omega

theorem formula (q : Bits → ℤ) (t : Bits) :
    q t = table (offset q) (weights q) t := by
  rw [bits_eta t]
  cases t 0 <;> cases t 1 <;> cases t 2 <;>
    simp [table, h, Fin.sum_univ_succ, earns, incl, goal, Fin.forall_fin_succ, weights]
  all_goals
    simp [offset, pos_part (linear q 0), pos_part (linear q 1), pos_part (linear q 2),
      pos_part (triple q)]
    simp [linear, pair, single, double, down, triple]
    ring

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic
