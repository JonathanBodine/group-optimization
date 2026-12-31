import GeneralDeltaChallenges.SignalGuard

/-! # Endpoint values for incidence paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

abbrev Road (n : ℕ) (S T : Type) := Data (Fin (n+1)) (Fin n) S T

abbrev Label (n : ℕ) := Fin (n+1) × Bool

def integrate (v : Bits (Fin n)) : Bits (Fin (n+1)) :=
  fun i ↦ ∑ j : Fin n, if j.val < i.val then v j else 0

def offset [Fintype T] (P : Road n S T) : Offset (Fin (n+1)) T :=
  fun x z ↦ integrate (fun j ↦ evaluate P.base x j + (z ⬝ᵥ P.feed j))

def ends [Fintype T] (P : Road n S T) (x : Bits (Fin (n+1))) (z : Bits T) : Bits (Label n) :=
  fun i ↦ offset P x z i.1 + if i.2 then x i.1 else 0

def Integrate : Prop :=
  ∀ {n : ℕ} (v : Bits (Fin n)), integrate v 0 = 0 ∧
    ∀ i : Fin n, integrate v i.castSucc + integrate v i.succ = v i

def Incidence : Prop :=
  ∀ {n : ℕ} {S T : Type} (P : Road n S T), path P → ∀ a i,
    evaluate P.jump a i = a i.castSucc + a i.succ

def Values : Prop :=
  ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T), path P →
    (∀ x z a i, value P (offset P) x z a i = a i.castSucc + a i.succ) ∧ along P (offset P)

def EndRules : Prop :=
  ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
    (∀ x y z u, ends P (x+y) (z+u) = ends P x z + ends P y u) ∧
    (∀ x z i, ends P x z (i,false) + ends P x z (i,true) = x i) ∧
    (∀ x z, ends P x z (0,false) = 0) ∧
    (∀ x z (i : Fin n) b, path P →
      ends P x z (i.castSucc,b) + ends P x z (i.succ,b) =
        evaluate (fun s j ↦ reading P s j b) x i + (z ⬝ᵥ P.feed i))

end GroupOptimization.GeneralDeltaIP.Signal
