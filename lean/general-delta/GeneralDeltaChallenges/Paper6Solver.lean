import GeneralDeltaChallenges.FlowTables

/-! # Theorem 6.9, strong signed-balance exchange-table optimization

The input contains the group addition table and target, signed
placements, the priced and labelled menu entries, and the demand vector.
The local packing promise requires a closed set through every site in
which at most p disjoint unbalanced subsets can occur. Taking the set
to be the site component gives the componentwise condition. Neither a
partition nor exchanges are supplied to the algorithm. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open scoped Classical

structure Task where
  n : ℕ
  s : ℕ
  L : Labelling.{0} 0
  A : Fin s → Path n
  T : Fin s → Menu L.G
  d : Fin n → ℤ
  live : ∀ i, 0 < (T i).size

namespace Task

variable (J : Task)

def size := J.n + J.s + J.L.m + ∑ i, (J.T i).size

def input : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair J.L.input (.pair (paths J.A) (.pair (menus J.T J.L.e) (.integerVector J.d))))

def reply (v : Value) := ∃ (yes : Prop) (x : Pick J.T),
  v = output J.T yes x ∧ answer J.A J.T J.d J.L.r yes x

def touch (j : Fin J.s) (v : Fin J.n) := ∃ k b, J.A j k = some (v,b)

def closed (U : Finset (Fin J.n)) : Prop :=
  ∀ i a b, J.touch i a → J.touch i b → (a ∈ U ↔ b ∈ U)

def localPack (p : ℕ) : Prop :=
  ∀ a, ∃ U, a ∈ U ∧ J.closed U ∧
    ∀ {r : ℕ} (B : Fin r → Finset (Fin J.n)),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      (∀ i, B i ⊆ U ∧ ¬ balance J.A (B i)) → r ≤ p

structure Suitable (p g : ℕ) : Prop where
  order : J.L.m ≤ g
  exchange : ∀ i, (J.T i).Exchange
  separate : ∀ j k l v a b, J.A j k = some (v,a) → J.A j l = some (v,b) → k = l
  missing : ∀ j k, J.A j k = none → ∀ i, (J.T j).q i k = 0
  packing : J.localPack p

end Task

def GlobalSolver : Prop :=
  ∀ p g : ℕ, ∃ (q : ICode) (u e : ℕ), ∀ J : Task, J.L.m ≤ g →
    Valid J.A J.T p → Runs q u e J.size J.input J.reply

def StrongSolver : Prop :=
  ∀ p g : ℕ, ∃ (q : ICode) (u e : ℕ), ∀ J : Task, J.Suitable p g →
    Runs q u e J.size J.input J.reply

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
