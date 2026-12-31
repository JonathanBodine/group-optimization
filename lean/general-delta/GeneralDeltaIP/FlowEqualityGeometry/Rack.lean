import GeneralDeltaIP.FlowEqualityGeometry.Exterior

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- A site on a zero-gain trip from the upper to the lower buffer. -/
def Access (f : I → Dart V) (γ : I → G) (A : Set V) (pole : Bool → State V)
    (x : State V) (a : G) : Prop :=
  Trip f γ A Set.univ (mate (pole false)) x a ∧ Trip f γ A Set.univ x (pole true) (-a)

/-- Common geometry of a rectangular fence and the sector of a cylinder.
The roots are significantly more numerous than the allowed deletions.
On each side a tip is farther out than the corresponding pole. -/
structure Rack (f : I → Dart V) (γ : I → G) (R : Finset V) (h l t : ℕ) where
  n : ℕ
  many : 400*l < n
  w : ℕ
  port : Fin t → Terminals V w
  bulk : Fin t → Set V
  pole : Fin n → Bool → State V
  tip : Fin n → Bool → State V
  mid : Fin n → State V
  dirty : Finset V → Finset (Fin t)
  hit : ∀ X, (dirty X).card ≤ X.card
  miss : Finset V → Finset (Fin n)
  loss : ∀ X, X.card ≤ l → (miss X).card ≤ 100*X.card
  mono : ∀ ⦃X Y : Finset V⦄, X ⊆ Y → miss X ⊆ miss Y
  hub : ∀ X, X.card ≤ l → ∀ T, Hub f (R \ X) T → ∀ j, j ∉ miss X →
    mid j ∈ T ∧ ∀ d, pole j d ∈ T ∧ tip j d ∈ T
  apart : Pairwise (fun i j ↦ Disjoint (bulk i) (bulk j))
  link : ∀ i, Protected f γ R (bulk i) (port i) h
  center : ∀ i X, X.card ≤ l → ∀ j, j ∉ miss X → ∀ k, k ∉ miss X →
    Access f γ (outside R (bulk i) X) (pole k) (mid j) 0
  outer : ∀ i X, X.card ≤ l → ∀ j, j ∉ miss X → ∀ k, k ∉ miss X → ∀ d,
    Connect f (outside R (bulk i) X) (pole j d) (tip k d) ∧
    Connect f (outside R (bulk i) X) (mate (tip k (!d))) (pole j d)
  exit : ∀ i X, X.card ≤ l → ∀ k, k ∉ miss X → ∀ d, ∃ z,
    Trip f γ (outside R (bulk i) X) Set.univ (port i (d,z)) (pole k d) 0
  contact : ∀ i, ∀ v ∈ bulk i, ∃ (x : State V) (a : G), x.1 = v ∧
    ∀ j, j ≠ i → ∀ X, X.card ≤ l → i ∉ dirty X → ∀ k, k ∉ miss X →
      Access f γ (outside R (bulk j) X) (pole k) x a

namespace Rack

variable (M : Rack f γ R h l t)

def around (i : Fin t) (X : Finset V) := outside R (M.bulk i) X

def Wrap : Prop := ∀ i X, X.card ≤ l → ∀ k, k ∉ M.miss X → ∀ d,
  Connect f (M.around i X) (M.pole k d) (mate (M.pole k (!d)))

def Turns (i : Fin t) (X : Finset V) (d : Bool) : Prop :=
  ∃ j, j ∉ M.miss X ∧ ∃ k, k ∉ M.miss X ∧
    Connect f (M.around i X) (M.pole j d) (mate (M.pole k d))

theorem clean (X : Finset V) (sz : X.card ≤ l) : ∃ k, k ∉ M.miss X := by
  by_contra! fail
  have big := card_le_card (s := univ) (t := M.miss X) (fun i _ ↦ fail i)
  rw [card_univ,Fintype.card_fin] at big
  have h := M.loss X sz
  have hn := M.many
  omega

variable {M} {i : Fin t} {d : Bool}

theorem turn_trip (sz : X.card ≤ l) (turn : M.Turns i X d) :
    ∃ a, Out f γ R (M.bulk i) (M.port i) X d d a := by
  obtain ⟨j,hj,k,hk,path⟩ := turn
  obtain ⟨g,u⟩ := Trip.exists_gain γ path
  obtain ⟨s,hs⟩ := M.exit i X sz j hj d
  obtain ⟨t,ht⟩ := M.exit i X sz k hk d
  exact ⟨_,s,t,(hs.trans u).trans ht.flip⟩

end Rack

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
