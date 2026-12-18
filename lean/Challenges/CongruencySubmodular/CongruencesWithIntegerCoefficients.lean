module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Corollary 5.1. Several congruences with integer coefficients
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

namespace Congruences

/-- Corollary 5.1. The fixed list of k positive moduli, allowing modulus one. -/
structure Moduli (k : ℕ) where
  q : Fin k → ℕ
  pos : ∀ i, 0 < q i

variable {k n : ℕ} (M : Moduli k)

/-- Positivity in Corollary 5.1 supplies finite cyclic groups, including the trivial group. -/
instance nonzero (i : Fin k) : NeZero (M.q i) := ⟨(M.pos i).ne'⟩

/-- Corollary 5.1. The direct sum of the k cyclic groups is their finite product. -/
abbrev Residue := ∀ i, ZMod (M.q i)

/-- Corollary 5.1. Coordinate i is the integer sum reduced modulo qᵢ. -/
def residues (ξ : Fin k → Fin n → ℤ) (X : Finset (Fin n)) : Residue M :=
  fun i ↦ ((∑ v ∈ X, ξ i v : ℤ) : ZMod (M.q i))

/-- Corollary 5.1. The feasible sets are precisely the members with residue tuple in Ω. -/
def allowed (D : Description n) (ξ : Fin k → Fin n → ℤ) (Ω : Finset (Residue M)) :=
  D.family.filter fun X ↦ residues M ξ X ∈ Ω

/-- Appendix D. The fixed list contains each tuple once in group order. Input column v
pairs each coefficient with its fixed positive divisor. The last component holds the
description, fixed addition table and the incidence vector of Ω in the same order. -/
def input (e : Fin (Fintype.card (Residue M)) ≃ Residue M) (D : Description n)
    (ξ : Fin k → Fin n → ℤ) (Ω : Finset (Residue M)) : Value :=
  let tuples := Value.vec (Fintype.card (Residue M)) fun j ↦
    .vec k fun i ↦ .rat (e j i).val
  let columns := Value.vec n fun v ↦ .vec k fun i ↦ .integerPair (ξ i v) (M.q i)
  let targets := Value.vec (Fintype.card (Residue M)) fun j ↦ .bit (decide (e j ∈ Ω))
  .pair tuples (.pair columns (.pair D.input (.pair (.fixedTable e) targets)))

/-- Appendix D. Tabulate one group index per vertex. For each coefficient the inner
tabulation executes divide exactly once and takes the second register. Ordinary
comparisons with the fixed list of tuples then give the label index. -/
def reduce : ICode :=
  let fst := ICode.rational (.prim .fst)
  let snd := ICode.rational (.prim .snd)
  let len := ICode.rational (.prim .len)
  let get := ICode.rational (.prim .get)
  let columns := snd.comp fst
  -- The inner body receives (column, i). Each column entry is already a pair (ξᵢᵥ, qᵢ).
  let remainder := (get.comp .divide).comp snd
  let tuple := ICode.tab len remainder
  -- The outer body receives (input, v). Look up the column before reducing its entries.
  let column := ((fst.comp columns).pair snd).comp get
  let index := ((fst.comp fst).pair (column.comp tuple)).comp (.rational .residueIndex)
  .pair (.tab (columns.comp len) index) (snd.comp snd)

end Congruences

open Congruences

/-- Corollary 5.1 (Several congruences with integer coefficients). For fixed positive
moduli, minimize f on the members whose tuple of sums belongs to Ω, or report
infeasibility. The deterministic strongly polynomial algorithm uses one Euclidean
division per integer coefficient and a value oracle as in Theorem 1.1. -/
theorem congruencesWithIntegerCoefficients {k : ℕ} (M : Moduli k)
    (e : Fin (Fintype.card (Residue M)) ≃ Residue M) :
    ∃ (p : Code) (c b : ℕ), ∀ (n : ℕ) (D : Description n) (f : Finset (Fin n) → ℚ),
      SubmodularOn D.family f → ∀ (ξ : Fin k → Fin n → ℤ) (Ω : Finset (Residue M)),
      let x := input M e D ξ Ω
      ∃ (u v : Cost) (z : Value) (X : Option (Finset (Fin n))),
        IExec reduce x u z ∧ Exec (D.oracle f) p z v (.selection X) ∧
        Selection (allowed M D ξ Ω) f X ∧
        -- Count the entire reduction, including the discarded quotient registers.
        let t := u.join v
        let s := 2 + n + D.arcs.length
        t.time ≤ s ^ c ∧ t.bits ≤ (s + max x.width t.seen) ^ b := by
  sorry

end GroupOptimization.CongruencySubmodular
