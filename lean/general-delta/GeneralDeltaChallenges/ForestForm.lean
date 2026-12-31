import GeneralDeltaChallenges.ForestPolarity

/-! # Normalizing a supplied local chart on the chosen edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)}

structure Form (N m : ℕ) where
  r : Fin m → ℚ
  x : Fin N → ℚ
  y : Fin N → ℚ

def Form.output (K : Form N m) :=
  Value.pair (.rats K.r) (.pair (.rats K.x) (.rats K.y))

def Form.Signed (K : Form N m) :=
  (∀ v, polarity (K.r v)) ∧ (∀ e, polarity (K.x e)) ∧ (∀ e, polarity (K.y e))

def normalizeAt (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ) : Form N m :=
  let w := turn T (jump a z J M)
  ⟨scale J M w,tip T a z M w,tip T z a M w⟩

def Form.Good (K : Form N m) (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (P : Set (Fin N)) (B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val))
    (M : Fin m → Fin N → ℚ) :=
  let l := a ∘ (Subtype.val : P → Fin N)
  let u := z ∘ (Subtype.val : P → Fin N)
  let x := K.x ∘ (Subtype.val : P → Fin N)
  let y := K.y ∘ (Subtype.val : P → Fin N)
  K.Signed ∧ (∀ e : P, (l e ∈ live T ∧ u e ∈ live T) ∨ x e = y e) ∧
    Identity T l u B K.r x y ∧
    rows (chart T l u K.r x y) = rows (fun (e : P) t ↦ M t e.val)

def MakeForm : Prop :=
  ∀ {N m : ℕ} (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)), Sector a z A T P →
    ∀ B, Selects a z A T P B → ∀ M, Marked a z (removed A) M →
    (normalizeAt T a z (pivots a z A T P) M).Good T a z P B M

def FormCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {J : ∀ i, Fin (m i) → Finset (Fin (N i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
    {M : ∀ i, Fin (m i) → Fin (N i) → ℚ},
    SP E (fun i ↦ pack (H i) (a i) (z i)) → Known E T →
    SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (J i v)) →
    SP E (fun i ↦ makeChart (M i)) →
    SP E (fun i ↦ (normalizeAt (T i) (a i) (z i) (J i) (M i)).output)

end GroupOptimization.GeneralDeltaIP.ForestCode
