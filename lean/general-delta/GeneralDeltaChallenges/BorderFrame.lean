import GeneralDeltaChallenges.BorderChart

/-! # The canonical chart of a uniquely specified terminal minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

/-- Contract the rows in D and use B as a basis on the terminals A. -/
structure Frame (U : Space I) (A D B : Set I) (v : I → Bits I) : Prop where
  away : Disjoint D A
  terminals : B ⊆ A
  basis : IdentityRows U (D ∪ B) v

def present (A D B : Set I) (v : I → Bits I) : Chart D ↥((D ∪ A)ᶜ : Set I) A B :=
  ⟨fun i j ↦ v i.val j.val,fun i j ↦ v i.val j.val,fun j t ↦ v t.val j.val⟩

def FreeRows : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A D : Set I),
    uniqueOn U A Aᶜ D → onto U D

def SeesTerminals : Prop :=
  ∀ {I : Type} (U : Space I) (A D : Set I),
    uniqueOn U A Aᶜ D → sees U (D ∪ A)

def FindFrame : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A D : Set I),
    uniqueOn U A Aᶜ D → ∃ B v, Frame U A D B v

end GroupOptimization.GeneralDeltaIP.Border
