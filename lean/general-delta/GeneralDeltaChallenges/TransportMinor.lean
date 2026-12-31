import GeneralDeltaChallenges.TransportSeries

/-! # Physical deletions and contractions preserve both repair bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

def retain (p : F → E) (T : Relations.Rel E M) :=
  T.map (Replication.read (ZMod 2) (Sum.map p (id : M → M)))

def contract (p : F → E) (T : Relations.Rel E M) :=
  retain p (center T (Sum.inl '' (Set.range p)ᶜ))

def MinorDual : Prop :=
  ∀ {E F M : Type} [Fintype E] [Fintype F] [Fintype M] (p : F → E) (T : Relations.Rel E M),
    Injective p → dual (retain p T) = contract p (dual T) ∧
      dual (contract p T) = retain p (dual T)

def MinorGap : Prop :=
  ∀ {E F M N : Type} (p : F → E) (T : Relations.Rel E M)
    (d : Bits M →ₗ[ZMod 2] Bits N), gaps (retain p T) d = retain p (gaps T d) ∧
      gaps (contract p T) d = contract p (gaps T d)

def MinorRepair : Prop :=
  ∀ {E F M : Type} [Fintype E] [Fintype F] [Fintype M]
    (p : F → E) (T : Relations.Rel E M) (k : ℕ),
    repair T k → repair (retain p T) k ∧ repair (contract p T) k

def MinorBounds : Prop :=
  ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
    (p : F → E) (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits N) (k : ℕ),
    Injective p →
    (repair (dual T) k → repair (dual (retain p T)) k ∧ repair (dual (contract p T)) k) ∧
    (repair (gaps T d) k → repair (gaps (retain p T) d) k ∧ repair (gaps (contract p T) d) k)

end GroupOptimization.GeneralDeltaIP.Transport
