import GeneralDeltaChallenges.ForestCorrection

/-! # Testing the four possible pairs of endpoint signs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def passes (D : Table N m) (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m))
    (s : Fin m → ℚ) (e : Fin N) (x y : ℚ) :=
  ∀ i, D.R e i →
    column T s (D.u e) (D.v e) x y -
      column T (D.r i) (D.u e) (D.v e) (D.x e i) (D.y e i) ∈
        correction T K s ⊔ correction T K (D.r i)

def trySigns (p : ℚ → ℚ → Prop) : ℚ × ℚ :=
  if p 1 1 then (1,1) else if p 1 (-1) then (1,-1)
  else if p (-1) 1 then (-1,1) else (-1,-1)

def repair (D : Table N m) (T : ForestLift.Tree (Fin m))
    (K : Finset (Fin m)) (f : Fin m → Fin m) : Form N m :=
  let s := chooseRow D.r f
  let pair := fun e ↦ trySigns (passes D T K s e)
  ⟨s,fun e ↦ (pair e).1,fun e ↦ (pair e).2⟩

def Repaired : Prop :=
  ∀ {N m : ℕ} {D : Table N m} {P : Set (Fin N)} (T : ForestLift.Tree (Fin m))
    (_w : FitsTable D P) (K : Finset (Fin m)) (f : Fin m → Fin m),
    T.Regions K f →
    (∀ e ∈ P, cleanColumn T K D.r (D.R e) (D.u e) (D.v e) (D.x e) (D.y e)) →
    let Q := repair D T K f
    Q.Signed ∧ ∀ e ∈ P, passes D T K Q.r e (Q.x e) (Q.y e)

def RepairCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {K : ∀ i, Finset (Fin (m i))} {f : ∀ i, Fin (m i) → Fin (m i)}, Known E T → Given E D →
    SP E (fun i ↦ .mask (K i)) → SP E (fun i ↦ Path.labels (f i)) →
    SP E (fun i ↦ (repair (D i) (T i) (K i) (f i)).output)

end GroupOptimization.GeneralDeltaIP.ForestCode
