import GeneralDeltaChallenges.ForestForm

/-! # Computing terminal vertices without enumerating column patterns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {V I : Type} {T : ForestLift.Tree V}
    {r : View → V → ℚ} {b c : View → ℚ} {R : View → Prop}
    {u v : V} {S : Set V} {K : Finset V}

def limits (T : ForestLift.Tree V) (S : Set V) (t : V) :=
  (t ∈ S ∧ ∀ i ∈ S, T.ht i ≤ T.ht t) ∨
    ∃ v ∈ S, T.up v = t ∧ ∀ i ∈ S, T.ht v ≤ T.ht i

def slice (T : ForestLift.Tree V) (r : View → V → ℚ) (R : View → Prop)
    (u v : V) (b c : View → ℚ) (t : V) :=
  if ForestLift.opposite R b c then
    limits T (T.arm u v ∩ disagree r b R) t ∨ limits T (T.arm v u ∩ disagree r b R) t
  else
    limits T (T.P u ∩ disagree r b R) t ∨ limits T (T.P v ∩ disagree r c R) t

def Limits : Prop :=
  ∀ {V : Type} [Fintype V] (T : ForestLift.Tree V) (u : V)
    (S : Set V), S ⊆ T.P u → ∀ K, T.blocks K S ↔ ∀ t, limits T S t → t ∈ K

def Slice : Prop :=
  ∀ {V : Type} [Fintype V] (T : ForestLift.Tree V) (K : Finset V)
    (r : View → V → ℚ) (R : View → Prop) (u v : V) (b c : View → ℚ),
    cleanColumn T K r R u v b c ↔ ∀ t, slice T r R u v b c t → t ∈ K

def marks [Fintype V] (T : ForestLift.Tree V) (C : ForestLift.Charts T I) : Finset V :=
  {t | ∃ e, slice T C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) t}

def Canonical : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] {d : ℕ} (T : ForestLift.Tree V)
    (C : ForestLift.Charts T I), C.Close d →
    (marks T C).card ≤ 4 * codeCount d ∧
    ∀ e, cleanColumn T (marks T C) C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e)

end GroupOptimization.GeneralDeltaIP.ForestCode
