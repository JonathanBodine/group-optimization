import GeneralDeltaChallenges.SegmentsLayout

/-! # A table with early and late copies of all links -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def rounds (P : Road n S T) (r : ℕ) :
    Chart (Fin (n+1) × Fin r) (Fin n × Fin (r+1)) S T :=
  table P Prod.fst Prod.fst (fun i ↦ 2*(i.2.val : ℤ)+1) (fun j ↦ 2*(j.2.val : ℤ))

def side (u v : Fin r) (i : Label n) := (i.1,if i.2 then v else u)

def Common : Prop :=
  ∀ {K : Type} [Fintype K] {n k : ℕ}, Fintype.card K ≤ k →
    ∀ f : Fin (n+1) × Fin (k^(n+1)+1) → K, ∃ u v, u < v ∧
      ∀ i, f (i,u) = f (i,v)

def EarlyLate : Prop :=
  ∀ {n r : ℕ} {S T : Type} (P : Road n S T) (u v : Fin r), u < v →
    (∀ i j, (rounds P r).entry (side u v i) (j,v.castSucc) = row P i j) ∧
    (∀ i j, (rounds P r).entry i (j,0) = P.base i.1 j + P.jump i.1 j) ∧
    (∀ i j, (rounds P r).entry i (j,Fin.last r) = P.base i.1 j)

def UniqueLink : Prop :=
  ∀ {n : ℕ} {S T : Type} (P : Road n S T), path P → ∀ i j : Fin (n+1),
    i ≠ j → i.val % 2 = j.val % 2 → ∃ e, P.jump i e = 1 ∧ P.jump j e = 0

def Between : Prop :=
  ∀ {R C S T K : Type} {A : Chart R C S T} {d : ℕ}
    (L : Plan A K d) (a b c : R) (j : C), L.place a = L.place b → L.place a = L.place c →
    L.pos a ≤ L.pos b → L.pos b ≤ L.pos c →
    A.entry a j = A.entry c j → A.entry a j = A.entry b j

end GroupOptimization.GeneralDeltaIP.Segments
