import GeneralDeltaChallenges.ExteriorVertex

/-! # Identifying unused inputs with the apex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def merge (a : M) (C : Set M) (i : M) : ↥(insert a C) :=
  if h : i ∈ C then ⟨i,Set.mem_insert_of_mem a h⟩ else ⟨a,Set.mem_insert _ _⟩

def KeepColumn : Prop :=
  ∀ {M : Type} [Fintype M] (a : M) (C : Set M) (x : Bits M) (i : ↥(insert a C)),
    i.val ≠ a → push (merge a C) x i = x i.val

def RestoreApex : Prop :=
  ∀ {M J : Type} [Fintype M] [Fintype J] (a : M) (C : Set M) (f : J → Bits M) (k : ℕ),
    editRows (push (merge a C) ∘ f) Set.univ k → cost f Set.univ C (k+1)

def LevelSample : Prop :=
  ∀ {M J : Type} [Fintype M] [Fintype J] (a : M) (f : J → Bits M) (D : Set J) (k : ℕ),
    ¬editRows f D (k+1) →
    ∃ R ⊆ D, R.ncard ≤ rowBound (k+1) ∧
      ∃ C, C.ncard ≤ columnBound (rowBound (k+1)) ∧
        ¬editRows (fun i : R ↦ push (merge a C) (f i.val)) Set.univ k

end GroupOptimization.GeneralDeltaIP.Exterior
