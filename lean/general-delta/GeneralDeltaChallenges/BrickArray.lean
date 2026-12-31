import GeneralDeltaChallenges.Block
import GeneralDeltaChallenges.Relations

/-! # The majority colour in an array of overlapping brick boundaries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

def mixed (b : J → Set E) (S : Set E) :=
  {j | ¬ b j ⊆ S ∧ ¬ b j ⊆ Sᶜ}

structure ArrayOn (b : Fin m × Fin n → Set E) : Prop where
  live : ∀ i, (b i).Nonempty
  across : ∀ (i : Fin m) (j l : Fin n), j.val + 1 = l.val → (b (i,j) ∩ b (i,l)).Nonempty
  down : ∀ (i k : Fin m) (j : Fin n), i.val + 1 = k.val → (b (i,j) ∩ b (k,j)).Nonempty

def Sparse (b : Fin m × Fin n → Set E) (S : Set E) (k : ℕ) :=
  ∃ A : Set (Fin m), ∃ B : Set (Fin n), A.ncard ≤ k ∧ B.ncard ≤ k ∧
    ∀ i j, ¬ b (i,j) ⊆ Sᶜ → i ∈ A ∧ j ∈ B

def Majority : Prop :=
  ∀ {E : Type} (m n : ℕ) (b : Fin m × Fin n → Set E), ArrayOn b →
    ∀ (S : Set E) (k : ℕ), (mixed b S).ncard ≤ k → k < m → k < n →
    Sparse b S k ∨ Sparse b Sᶜ k

def hit (p : I → Set E) (S : Set E) := {i | (p i ∩ S).Nonempty}

structure Paths (p : I → Set E) (b : J → Set E) (d : ℕ) : Prop where
  live : ∀ i, (p i).Nonempty
  separate : Pairwise (fun i j ↦ Disjoint (p i) (p j))
  cover : ∀ i, ∃ j, p i ⊆ b j
  length : ∀ j, (hit p (b j)).ncard ≤ d

def FewHits : Prop :=
  ∀ {E I : Type} [Fintype I] (m n d : ℕ) (p : I → Set E)
    (b : Fin m × Fin n → Set E), Paths p b d → ∀ (S : Set E) (k : ℕ),
    Sparse b S k → (hit p S).ncard ≤ k*k*d

def Small (p : I → Set E) (L : ℕ) (S : Set E) := (hit p S).ncard ≤ L

def Tangle : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (w L : ℕ) (p : I → Set E),
    (∀ i, (p i).Nonempty) → Pairwise (fun i j ↦ Disjoint (p i) (p j)) → 1 ≤ L →
    3*L < Nat.card I → (∀ S, cutOrder U S ≤ w → Small p L S ∨ Small p L Sᶜ) →
    Flag.Tangle U w (Small p L)

end GroupOptimization.GeneralDeltaIP.Brick
