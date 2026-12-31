import GeneralDeltaChallenges.RepairInterface

/-! # Composing linear systems along a shared boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

abbrev Inputs (E F M N : Type) := Bits (E ⊕ M) × Bits (F ⊕ (M ⊕ N))

def glue (E F M N : Type) : Inputs E F M N →ₗ[ZMod 2] Bits M :=
  (marks E M).comp (LinearMap.fst ..) -
    ((phys M N).comp (marks F (M ⊕ N))).comp (LinearMap.snd ..)

def readOut (E F M N : Type) : Inputs E F M N →ₗ[ZMod 2] Bits ((E ⊕ F) ⊕ N) :=
  LinearMap.pi (Sum.elim
    (Sum.elim (fun e ↦ (LinearMap.proj (.inl e)).comp (LinearMap.fst ..))
      (fun f ↦ (LinearMap.proj (.inl f)).comp (LinearMap.snd ..)))
    (fun n ↦ (LinearMap.proj (.inr (.inr n))).comp (LinearMap.snd ..)))

def series (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)) :=
  (T.prod Q ⊓ LinearMap.ker (glue E F M N)).map (readOut E F M N)

def plug (U : Space M) (V : Space (M ⊕ N)) :=
  (V ⊓ U.comap (phys M N)).map (marks M N)

def SeriesSpec : Prop :=
  ∀ {E F M N : Type} (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N))
    (a : Bits E) (b : Bits F) (z : Bits N),
    Sum.elim (Sum.elim a b) z ∈ series T Q ↔
      ∃ y, Sum.elim a y ∈ T ∧ Sum.elim b (Sum.elim y z) ∈ Q

def PlugSpec : Prop :=
  ∀ {M N : Type} (U : Space M) (V : Space (M ⊕ N)) (z : Bits N),
    z ∈ plug U V ↔ ∃ y ∈ U, Sum.elim y z ∈ V

def DescendDot : Prop :=
  ∀ {V M : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype M]
    (U : Submodule (ZMod 2) V) (d : V →ₗ[ZMod 2] Bits M) (f : V →ₗ[ZMod 2] ZMod 2),
    (∀ x ∈ U, d x = 0 → f x = 0) → ∃ y, ∀ x ∈ U, f x = d x ⬝ᵥ y

def DualSeries : Prop :=
  ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
    (T : Relations.Rel E M) (Q : Relations.Rel F (M ⊕ N)),
    dual (series T Q) = series (dual T) (dual Q)

def DualPlug : Prop :=
  ∀ {M N : Type} [Fintype M] [Fintype N] (U : Space M) (V : Space (M ⊕ N)),
    dual (plug U V) = plug (dual U) (dual V)

def SeriesDistance : Prop :=
  ∀ {E F M N : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N]
    (T T' : Relations.Rel E M) (Q Q' : Relations.Rel F (M ⊕ N)),
    distance (series T Q) (series T' Q') ≤ distance T T' + distance Q Q'

end GroupOptimization.GeneralDeltaIP.Transport
