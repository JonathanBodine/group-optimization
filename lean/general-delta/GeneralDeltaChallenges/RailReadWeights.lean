import GeneralDeltaChallenges.RailRead

/-! # Summing a centered table over the groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def Crop : Prop :=
  ∀ {J K : Type} [Fintype J] [Fintype K] {n k : ℕ} (P : J → Bits (Rim n)) (r : K → J),
    Injective r → limited (attached P) k → limited (attached (P ∘ r)) k

abbrev Bundle (p : ℕ) (M : Type) := Fin p × Spot M

def weight [Fintype M] (D L : M → Bits R) (x : Bits (Bundle p M))
    (j : Fin p) (a : Spot R) :=
  ∑ i : Fin p, ∑ b : Spot M, x (i,b) *
    (if i < j then 0 else if i = j then entry D L b a else L b.2 a.2)

def groupFit [Fintype M] (D L : M → Bits R) (u : Plan R M W k)
    (x : Bits (Bundle p M)) :=
  (∀ i : Bundle p M, i.2 ∉ u.support → x i = 0) ∧ ∀ i : Laces p k,
    weight D L x i.1 (u.start i.2) = weight D L x i.1 (u.stop i.2)

def encode (u : Plan R M W k) (z : Fin p → Bits W) : Bits (Bundle p M) :=
  fun i ↦ u.encode (z i.1) i.2

def GroupFit : Prop :=
  ∀ {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R} {u : Plan R M W k}
    {out : Bits W → Bits (Fin 3)}, Solves D L u out →
    ∀ x : Bits (Bundle p M), groupFit D L u x ↔ ∃ z, encode u z = x

def GroupRead : Prop :=
  ∀ {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R} {u : Plan R M W k}
    {out : Bits W → Bits (Fin 3)}, Solves D L u out →
    ∀ (z : Fin p → Bits W) (i : Fin p), (∀ j, i < j → z j = 0) →
    ∀ a, weight D L (encode u z) i (u.target a) = out (z i) a

def grouped (r : Fin (p*4) → M → J) (x : Bundle p M) := r (item x.1 x.2.1) x.2.2

def Fold : Prop :=
  ∀ {J R M : Type} [Fintype M] {n p : ℕ} {P : J → Bits (Rim n)}
    {r : Fin (p*4) → M → J} {v : Fin (p*4) → R → Rim n} {D L : M → Bits R},
    board P r v 0 D L → ∀ (x : Bits (Bundle p M)) i a,
    SquareTest.transpose (P ∘ grouped r) x (group v i a) = weight D L x i a

end GroupOptimization.GeneralDeltaIP.RailRead
