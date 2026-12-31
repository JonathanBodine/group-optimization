import GeneralDeltaChallenges.TransportGap
import GeneralDeltaChallenges.RepairDisk
import GeneralDeltaChallenges.WallGraphLink

/-! # Dual incidence data for a finite spherical graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

open Clique WallGraph

/-- The zero gradients have one free bit per connected component,
including isolated vertices. -/
def componentCount (a b : E → I) := finrank (ZMod 2) (LinearMap.ker (cuts a b))

def star (a b : E → I) (i : I) := cuts a b (Pi.single i 1)

structure Sphere [Fintype E] [Fintype I] [Fintype J] (a b : E → I) (c d : E → J) : Prop where
  parity : ∀ i j, star a b i ⬝ᵥ star c d j = 0
  count : Fintype.card E + componentCount a b + componentCount c d ≤
    Fintype.card I + Fintype.card J

def SphereDual : Prop :=
  ∀ {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
    (a b : E → I) (c d : E → J), Sphere a b c d ↔ graph a b = dual (graph c d)

def starts (a : F → I) (p : M ⊕ N → I) := Sum.elim a p

def ends (b : F → I) (p : M ⊕ N → I) (s : M → M) (t : N → N) :=
  Sum.elim b (p ∘ Sum.map s t)

def faces (c : F → J) (q : M ⊕ N → J) : F ⊕ (M ⊕ N) → J ⊕ Bool :=
  Sum.inl ∘ Sum.elim c q

def caps (M N : Type) (d : F → J) : F ⊕ (M ⊕ N) → J ⊕ Bool :=
  Sum.elim (Sum.inl ∘ d) (Sum.elim (fun _ ↦ Sum.inr false) (fun _ ↦ Sum.inr true))

def FaceGraph : Prop :=
  ∀ {F M N J : Type} (c d : F → J) (q : M ⊕ N → J),
    graph (faces c q) (caps M N d) = capped (edgeSide c d q Set.univ)

def RimGraph : Prop :=
  ∀ {F M N I : Type} (a b : F → I) (p : M ⊕ N → I) (s : M → M) (t : N → N),
    graph (starts a p) (ends b p s t) =
      gaps (edgeSide a b p Set.univ) (both (cuts id s) (cuts id t))

def Annulus [Fintype F] [Fintype I] {m n : ℕ} (a b : F → I)
    (p : Fin (m+1) ⊕ Fin (n+1) → I) :=
  ∃ (J : Type) (_ : Fintype J) (c d : F → J) (q : Fin (m+1) ⊕ Fin (n+1) → J),
    Sphere (starts a p) (ends b p (after m) (after n)) (faces c q) (caps _ _ d)

def AnnularTransfer : Prop :=
  ∀ {E F I : Type} [Fintype E] [Fintype F] [Fintype I] {m n : ℕ}
    (T : Relations.Rel E (Fin (m+1))) (a b : F → I) (p : Fin (m+1) ⊕ Fin (n+1) → I)
    (k : ℕ), translation T → Annulus a b p →
    let Q := series T (edgeSide a b p Set.univ)
    (repair (dual T) k → repair (dual Q) k) ∧
    (repair (gaps T (cyclic m)) k → repair (gaps Q (cyclic n)) k)

end GroupOptimization.GeneralDeltaIP.Transport
