import GeneralDeltaChallenges.PathCubeFaces

/-! # Combining local positions of marked endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathMarks

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube
open scoped Classical

variable {ι M α : Type} [Fintype M] {J : Finset ι} {x : ι → M → α} {o : M}
    {r : ℕ} {B : ι → Finset (Fin r)} {X : ι → Finset (Bits r)}

def covers (p q : M → α) := ∃ a b, ∀ m, p m = a ∨ q m = b

def compatible (J : Finset ι) (x : ι → M → α) :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → covers (x i) (x j)

def off (o : M) (f : M → α) : Finset M := {m | f m ≠ f o}

def leaf (J : Finset ι) (x : ι → M → α) (o : M) (i : ι) :=
  ∀ j ∈ J, j ≠ i → ∀ u ∈ off o (x i), ∀ v ∈ off o (x i), x j u = x j v

def Leaf : Prop :=
  ∀ {ι M α : Type} [Fintype M] (J : Finset ι) (x : ι → M → α), J.Nonempty →
    compatible J x → ∀ o : M, ∃ i ∈ J, leaf J x o i

def Join : Prop :=
  ∀ {ι M : Type} [Fintype M] {r : ℕ} (J : Finset ι) (B : ι → Finset (Fin r))
    (X : ι → Finset (Bits r)) (x : ι → M → Bits r) (o : M),
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) →
    (∀ i ∈ J, Shape (B i) (X i)) → (∀ i ∈ J, ∀ m, x i m ∈ X i) →
    (∀ i ∈ J, x i o = 0) → compatible J x →
    ∃ Z, Shape (J.biUnion B) Z ∧ (∀ i ∈ J, ∀ v, link (X i) v → link Z v) ∧
      ∀ m, (∑ i ∈ J, x i m) ∈ Z

end GroupOptimization.GeneralDeltaIP.PathMarks
