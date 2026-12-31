import GeneralDeltaChallenges.StripUnique

/-! # A binary chart with two labelled borders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

structure Chart (R C S T : Type) where
  entry : R → Bits C
  out : R → Bits S
  feed : C → Bits T

def evaluate [Fintype R] (f : R → Bits C) (x : Bits R) : Bits C :=
  fun j ↦ ∑ i, x i * f i j

def detects [Fintype R] (f : R → Bits C) :=
  ∀ x, evaluate f x = 0 → x = 0

def silent [Fintype R] (A : Chart R C S T) :=
  ∀ t, ∃ x, evaluate A.entry x = (fun j ↦ A.feed j t) ∧ evaluate A.out x = 0

def obstruction [Fintype R] [Fintype C] (A : Chart R C S T) :=
  Nonempty R ∧ Fintype.card R = Fintype.card C ∧ detects A.entry ∧ silent A

def pick (A : Chart R C S T) (p : I → R) (q : J → C) : Chart I J S T :=
  ⟨fun i j ↦ A.entry (p i) (q j), A.out ∘ p, A.feed ∘ q⟩

def valid (A : Chart R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C),
    Injective p → Injective q → ¬obstruction (pick A p q)

def normalized [Fintype R] (A : Chart R C S T) :=
  display (⊤ : Space R) (Exterior.rowMap A.entry)

def PickValid : Prop :=
  ∀ {R C S T I J : Type} (A : Chart R C S T) (p : I → R) (q : J → C),
    valid A → Injective p → Injective q → valid (pick A p q)

def transposeChart (A : Chart R C S T) : Chart C R T S :=
  ⟨fun j i ↦ A.entry i j,A.feed,A.out⟩

def TransposeObstruction : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] (A : Chart R C S T),
    obstruction A → obstruction (transposeChart A)

def TransposeValid : Prop :=
  ∀ {R C S T : Type} (A : Chart R C S T), valid A → valid (transposeChart A)

def Bounded : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ w : ℕ, ∀ {R C S T : Type}
    [Fintype R] [Fintype C] [Fintype S] [Fintype T] (A : Chart R C S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → valid A → linearWidth (normalized A) ≤ w

end GroupOptimization.GeneralDeltaIP.Border
