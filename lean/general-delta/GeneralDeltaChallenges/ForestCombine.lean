import GeneralDeltaChallenges.ForestRepair

/-! # Merging the three normalized charts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def Table.merge (D : Table N m) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  let K := D.terminals T P
  repair D T K (representative T K)

def Form.matrix (Q : Form N m) (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m) :=
  incidence T a z Q.x Q.y

def Merge : Prop :=
  ∀ {N m d : ℕ} {D : Table N m} {P : Set (Fin N)} (T : ForestLift.Tree (Fin m))
    (w : FitsTable D P), Valid T → (∃ o, T.P o = ∅) → (∀ e ∈ P, D.u e ≠ D.v e) →
    ∀ (L : Submodule ℚ (P → ℚ)) (F : Set P), Common (w.chart T) L F d →
    let M := (D.merge T P).matrix T D.u D.v
    Fixed T (D.u ∘ (Subtype.val : P → Fin N)) (D.v ∘ Subtype.val) (M ∘ Subtype.val) ∧
    distance L (rows (M ∘ (Subtype.val : P → Fin N))) ≤ d + joinBound d

def MergeCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {P : ∀ i, Set (Fin (N i))}, Known E T → Given E D →
    SP E (fun i ↦ .mask (P i).toFinset) →
    SP E (fun i ↦ makeChart (fun v e ↦
      ((D i).merge (T i) (P i)).matrix (T i) (D i).u (D i).v e v))

end GroupOptimization.GeneralDeltaIP.ForestCode
