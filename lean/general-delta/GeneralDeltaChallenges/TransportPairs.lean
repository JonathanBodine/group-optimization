import GeneralDeltaChallenges.TransportSeries

/-! # Transporting an even pair repair at unchanged cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

def PlugPairs : Prop :=
  ∀ {M N : Type} [Fintype M] [Fintype N] (U : Space M) (V : Space (M ⊕ N)),
    Generated U → Generated V → Generated (plug U V)

def SeriesPins : Prop :=
  ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) (D : Set (E ⊕ F)),
    attainable (series T Q) D =
      plug (attainable T (Sum.inl ⁻¹' D)) (attainable Q (Sum.inr ⁻¹' D))

def SeriesPairs : Prop :=
  ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)),
    PairGen T → PairGen Q → PairGen (series T Q)

def SeriesEven : Prop :=
  ∀ {E F M N : Type} [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)),
    EvenMarks T → EvenMarks Q → EvenMarks (series T Q)

def SeriesRepair : Prop :=
  ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) (k r : ℕ),
    repair T k → repair Q r → repair (series T Q) (k+r)

def VertexTransfer : Prop :=
  ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) (k : ℕ),
    repair (dual T) k → EvenMarks (dual Q) → PairGen (dual Q) →
    repair (dual (series T Q)) k

def EdgeTransfer : Prop :=
  ∀ {E F M N I : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N] [Fintype I]
    (T : Relations.Rel E M) (a b : F → I) (p : M ⊕ N → I) (k : ℕ),
    repair (dual T) k →
    repair (dual (series T (edgeSide a b p Set.univ))) k

end GroupOptimization.GeneralDeltaIP.Transport
