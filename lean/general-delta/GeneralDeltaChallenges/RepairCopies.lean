import GeneralDeltaChallenges.RepairRows

/-! # Doubled marked coordinates and sparse physical readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def parityCut (f : I → Bits I) (S : Set I) (p : I) := center (rows f S) {p}

structure Doubled (f : I → Bits I) (O D S : Set I) (p : I) (g : I → I) : Prop where
  sub : S ⊆ D
  marked : D ⊆ O
  common : p ∈ O
  one : ∀ i ∈ S, f i p = 1
  other : ∀ i ∈ S, g i ∈ O \ D
  inj : Set.InjOn g S
  copy : ∀ x ∈ parityCut f S p, ∀ i ∈ S, x (g i) = x i
  rest : ∀ x ∈ parityCut f S p, zeroOn (O \ (S ∪ g '' S)) x

def ParityRead : Prop :=
  ∀ {I : Type} [Fintype I] (f : I → Bits I) (S : Set I) (p : I),
    (∀ i ∈ S, f i p = 1) →
    ∀ e a, ∀ c : ZMod 2, (∀ i ∈ S, f i e = f i a + c) →
    ∀ x ∈ parityCut f S p, x e = x a

def MarkCopies : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O D : Set I) (f : I → Bits I) (n b : ℕ),
    IdentityRows U D f → D ⊆ O → Limit U O n → Large U O 3 → 1 ≤ b →
    n + 2^(2*n+1)*b < D.ncard →
    ∃ S p g, Doubled f O D S p g ∧ b < S.ncard

def BoundPhysTwin : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O D S : Set I) (f : I → Bits I)
    (p : I) (g : I → I) (n : ℕ),
    IdentityRows U D f → Limit U O n → Doubled f O D S p g →
    ∀ R A B, Twin (col f) Oᶜ S R A B → R.ncard ≤ n+1

def sparse (f : I → Bits I) (O T : Set I) :=
  ∀ e ∈ Oᶜ, ∃ c : ZMod 2, {i ∈ T | f i e ≠ c}.ncard ≤ 1

def PhysicalClass : Prop :=
  ∀ {I : Type} [Fintype I] (O S : Set I) (f : I → Bits I) (n b : ℕ),
    (∀ R A B, Twin (col f) Oᶜ S R A B → R.ncard ≤ n+1) →
    2*(n+1) + 2^(n+1)*b < S.ncard →
    ∃ T ⊆ S, b < T.ncard ∧ sparse f O T

def IdentifyBlocks : Prop :=
  ∀ {I : Type} [Fintype I] (U V : Space I) (O D S T : Set I) (f : I → Bits I)
    (p : I) (g : I → I), Section U V → IdentityRows V D f → Doubled f O D S p g →
    T ⊆ S → 3 ≤ T.ncard → sparse f O T → Large V O 3 →
    ∃ P : T → Set I, Blocks U O P

def cleanBound (n : ℕ) :=
  n + 2^(2*n+1) * (2*(n+1) + 2^(n+1)*blockNeed n)

def FindBlocks : Prop :=
  ∀ {I : Type} [Fintype I] (U V : Space I) (O : Set I) (n : ℕ),
    Limit U O n → Section U V → Large V O 3 → cleanBound n < finrank (ZMod 2) V →
    ∃ (J : Type) (_ : Fintype J) (P : J → Set I), Blocks U O P ∧ blockNeed n ≤ Fintype.card J

end GroupOptimization.GeneralDeltaIP.PairRepair
