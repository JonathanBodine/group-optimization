import GeneralDeltaChallenges.ForestRepresentative

/-! # Chart restrictions as a typed interface on the retained labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

structure FitsTable (D : Table N m) (P : Set (Fin N)) : Prop where
  signed : ∀ i v, polarity (D.r i v)
  left : ∀ e i, polarity (D.x e i)
  right : ∀ e i, polarity (D.y e i)
  seen : ∀ e ∈ P, many (D.R e)
  missing : ∀ e ∈ P, (∀ i, D.R e i) ∨ D.x e = D.y e

def FitsTable.chart (w : FitsTable D P) (T : ForestLift.Tree (Fin m)) :
    ForestLift.Charts T P where
  A := D.r
  R := D.R ∘ Subtype.val
  u := D.u ∘ Subtype.val
  v := D.v ∘ Subtype.val
  a := D.x ∘ Subtype.val
  b := D.y ∘ Subtype.val
  signed := w.signed
  left e := w.left e.val
  right e := w.right e.val
  seen e := w.seen _ e.property
  missing e := w.missing _ e.property

def Terminals : Prop :=
  ∀ {N m d : ℕ} {D : Table N m} {P : Set (Fin N)} (T : ForestLift.Tree (Fin m))
    (w : FitsTable D P), Valid T → (∃ o, T.P o = ∅) → (w.chart T).Close d →
    let K := D.terminals T P
    K.card ≤ 4 * codeCount d + 1 ∧ (∃ o ∈ K, T.P o = ∅) ∧
    ∀ e ∈ P, cleanColumn T K D.r (D.R e) (D.u e) (D.v e) (D.x e) (D.y e)

end GroupOptimization.GeneralDeltaIP.ForestCode
