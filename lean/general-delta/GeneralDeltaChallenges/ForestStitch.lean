import GeneralDeltaChallenges.ForestCombine
import GeneralDeltaChallenges.ForestComplete

/-! # Computing one comparison on every label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading Subdivision

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}
variable {X : Fin 4 → Fin m → Fin N → ℚ} {L : Submodule ℚ (Fin N → ℚ)}
    {d k b : ℕ}

def views (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (X : Fin 4 → Fin m → Fin N → ℚ) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :
    Table N m :=
  let J := pivots a z A T P
  let W := fun i : View ↦ normalizeAt T a z J (X i.castSucc)
  ⟨a,z,onDomain a z A,fun i ↦ (W i).r,fun e i ↦ (W i).x e,fun e i ↦ (W i).y e⟩

def stitch (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (X : Fin 4 → Fin m → Fin N → ℚ) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  let D := views a z A X T P
  let M := (D.merge T P).matrix T D.u D.v
  fun v e ↦ if e ∈ P then M e v else X 3 v e

def Views : Prop :=
  ∀ {N m d k b : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
    rho L ≤ d → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∀ {A X}, Atlas L a z A X b → ∀ {T P}, Sector a z A T P →
    ∃ (w : FitsTable (views a z A X T P) P) (F : Set P),
      Common (w.chart T) (project L P) F (k + Nat.log 2 d + 4*b)

def Stitch : Prop :=
  ∀ {N m d k : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
    rho L ≤ d → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∀ {A X}, Atlas L a z A X (d * budget d k) → ∀ {T P}, Sector a z A T P →
      Marked a z (removed A) (stitch a z A X T P) ∧
      distance L (generated (stitch a z A X T P)) ≤ editBound d k

def ViewsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))} {X : ∀ i, Fin 4 → Fin (m i) → Fin (N i) → ℚ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {P : ∀ i, Set (Fin (N i))},
    SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
    (∀ j, SP E (fun i ↦ makeChart (X i j))) → Known E T → SP E (fun i ↦ .mask (P i).toFinset) →
    Given E (fun i ↦ views (a i) (z i) (A i) (X i) (T i) (P i))

def StitchCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))} {X : ∀ i, Fin 4 → Fin (m i) → Fin (N i) → ℚ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {P : ∀ i, Set (Fin (N i))},
    SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
    (∀ j, SP E (fun i ↦ makeChart (X i j))) → Known E T → SP E (fun i ↦ .mask (P i).toFinset) →
    SP E (fun i ↦ makeChart (stitch (a i) (z i) (A i) (X i) (T i) (P i)))

end GroupOptimization.GeneralDeltaIP.ForestCode
