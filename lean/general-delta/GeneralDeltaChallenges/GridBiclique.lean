import GeneralDeltaChallenges.GridBipartite

/-! # Complete bipartite families of circuits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def ProperPart (S C : Set E) := S ⊂ C ∧ S.Nonempty

structure Bipartite [Fintype E] (U : Space E) (A B : Set (Set E)) : Prop where
  sep : Disjoint A B
  direct : Direct U (A ∪ B)
  pairs : ∀ C ∈ A, ∀ D ∈ B, ∃ e ∉ ⋃₀ (A ∪ B), ∃ S T : Set E,
    ProperPart S C ∧ ProperPart T D ∧ Dep U (insert e (S ∪ T))

def SliceCircuits : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P Q : Set (Set E)) (W : Set E → Set E),
    Direct U P → Q ⊆ P → (∀ C ∈ Q, W C ⊆ C ∧ (W C).Nonempty) →
    let K := ⋃₀ (W '' Q)
    Set.InjOn W Q ∧ K ⊆ ⋃₀ P ∧ (∀ C ∈ Q, C ∩ K = W C) ∧
      Direct (center U ((⋃₀ P) \ K)) (W '' Q)

def RemoveWhole : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)) (S C D : Set E) (e : E),
    Direct U P → S ⊆ ⋃₀ P → e ∉ ⋃₀ P → C ∈ P → D ∈ P → Dep U (insert e S) →
    (∀ H ∈ P, H ≠ C → H ≠ D → S ∩ H = ∅ ∨ H ⊆ S) →
    Dep U (insert e (S ∩ (C ∪ D)))

def CellMinor : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P Q A B : Set (Set E)) (M : E → Set E)
    (I : Set E) (W : Set E → Set E),
    Direct U P → Q ⊆ P → Describes U (⋃₀ P) I M → CellChoice M I Q A B W →
    ∃ J, Bipartite (center U J) (W '' A) (W '' B) ∧
      (W '' A).ncard = A.ncard ∧ (W '' B).ncard = B.ncard

def ForceBipartite : Prop :=
  ∀ n l r : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ r → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h →
      ∃ (V : Space E) (A B : Set (Set E)), OmitBoth n V ∧ Bipartite V A B ∧
        A.ncard = l ∧ B.ncard = r

end GroupOptimization.GeneralDeltaIP.Grid
