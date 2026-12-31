import GeneralDeltaChallenges.TransportPairs

/-! # Boundary differences and the two cap equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

def both (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N) :
    Bits (M ⊕ N) →ₗ[ZMod 2] Bits (M ⊕ N) :=
  LinearMap.pi (Sum.elim (fun i ↦ (LinearMap.proj i).comp (d.comp (phys M N)))
    (fun j ↦ (LinearMap.proj j).comp (e.comp (marks M N))))

def cap (F M N : Type) (a b : ZMod 2) : Bits (F ⊕ (M ⊕ N)) :=
  Sum.elim 0 (Sum.elim (fun _ ↦ a) (fun _ ↦ b))

def capped (Q : Relations.Rel F (M ⊕ N)) :=
  Q ⊔ Submodule.span (ZMod 2) {cap F M N 1 0, cap F M N 0 1}

def CapLaws : Prop :=
  ∀ {F M N : Type} [Fintype F] [Fintype M] [Fintype N]
    (Q : Relations.Rel F (M ⊕ N)) (b : Bits F) (y : Bits M) (z : Bits N),
    Sum.elim b (Sum.elim y z) ∈ dual (capped Q) ↔
      Sum.elim b (Sum.elim y z) ∈ dual Q ∧ (∑ i, y i) = 0 ∧ (∑ j, z j) = 0

def DropCaps : Prop :=
  ∀ {E F M N : Type} [Fintype F] [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)), EvenMarks T → EvenMarks (dual Q) →
    series T (dual (capped Q)) = series T (dual Q)

def GapSeries : Prop :=
  ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
    (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N),
    translation T → constantsOnly d →
    gaps (series T Q) e = series (gaps T d) (gaps Q (both d e))

def GapTransfer : Prop :=
  ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (Q R : Relations.Rel F (M ⊕ N))
    (d : Bits M →ₗ[ZMod 2] Bits M) (e : Bits N →ₗ[ZMod 2] Bits N) (k : ℕ),
    translation T → constantsOnly d → EvenMarks (gaps T d) →
    gaps Q (both d e) = dual (capped R) → EvenMarks (dual R) → PairGen (dual R) →
    repair (gaps T d) k → repair (gaps (series T Q) e) k

end GroupOptimization.GeneralDeltaIP.Transport
