import GeneralDeltaChallenges.AstraWalksPorts
import GeneralDeltaChallenges.AstraWalksPairings
import GeneralDeltaChallenges.FlowEqualityVariation

/-! # Appendix I. Link variables, matching weights and complementary leaf minors -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}

abbrev Transition (f : I → Dart V) (p : P → State V) :=
  {a : Node I P × Node I P // a.1.1 ≠ a.2.1 ∧
    ∃ v, spot f p a.1 = some (v,true) ∧ spot f p a.2 = some (v,false)}

abbrev Link (f : I → Dart V) (p : P → State V) := Transition f p ⊕ (I ⊕ P)
abbrev FieldOf (f : I → Dart V) (p : P → State V) := Fn (I ⊕ P) (Transition f p)

def dirs (f : I → Dart V) (p : P → State V) (e : Transition f p) : Dart (I ⊕ P) :=
  ⟨e.val.1,mate e.val.2,e.property.1⟩

def toll (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (e : Transition f p) :=
  γ e.val.1 + γ e.val.2

def label (γ : Node I P → G) (u : I ⊕ P) := γ (u,true) + γ (u,false)

def full (L : List (Node I P)) := L.Nodup ∧ ∀ x, x ∈ L

def signed (K : Type) [Field K] (a : K) := a = 1 ∨ a = -1

def hasPair (f : I → Dart V) (p : P → State V) (L : List (Node I P)) (S : Finset (Link f p)) :=
  Perfect (leftEnd (dirs f p)) (rightEnd (dirs f p)) L.toFinset S

def mono (f : I → Dart V) (p : P → State V) (S : Finset (Link f p)) : FieldOf f p :=
  ∏ e ∈ S, variableAt e

variable [Fintype I] [Fintype P]

def endsAt (f : I → Dart V) (p : P → State V) (A : Finset (I ⊕ P)) (s : State V) :=
  univ.filter fun x ↦ x.1 ∈ A ∧ spot f p x = some s

def binary (f : I → Dart V) (p : P → State V) (A : Finset (I ⊕ P)) :=
  ∀ v, (endsAt f p A (v,true)).card = (endsAt f p A (v,false)).card

def opened (A : Finset (I ⊕ P)) := univ.filter fun i ↦ Sum.inr i ∈ A

def select (f : I → Dart V) (p : P → State V) (S : Finset (Link f p)) :=
  univ.filter fun u ↦ Sum.inr u ∉ S

def links (f : I → Dart V) (p : P → State V) (F : Finset P) :=
  matchings (leftEnd (dirs f p)) (rightEnd (dirs f p)) (univ \ F.image leaf)

def T (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ) :=
  generic (dirs f p) (twist (toll f p γ) χ)

def responseAt (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ) :=
  (T f p γ χ)⁻¹.submatrix leaf leaf

def ordered (F : Finset P) (L : List (Node I P)) := L.Nodup ∧ L.toFinset = univ \ F.image leaf

def PairLaw : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G), (∀ i, γ (leaf i) = 0) →
    ∀ F : Finset P,
    ((links f p F).image (select f p) = univ.filter (fun A ↦ binary f p A ∧ opened A = F)) ∧
    (∀ S ∈ links f p F, ∑ e ∈ S, charge (toll f p γ) e = ∑ u ∈ select f p S, label γ u) ∧
    ∀ i j, i ≠ j → F = {i,j} → (links f p F).Nonempty → ∃ L, portWalk f p i j L

def PfSum : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G),
    (∀ F L, ordered F L → ∃ σ : Finset (Link f p) → FieldOf f p,
      (∀ S ∈ links f p F, signed _ (σ S)) ∧
      ∀ χ : AddChar G ℂ, pf (fun x y ↦ T f p γ χ x y) L =
        ∑ S ∈ links f p F, σ S * char _ _ χ (∑ e ∈ S, charge (toll f p γ) e) * mono f p S) ∧
    ∀ L, full L → ∀ χ, pf (fun x y ↦ T f p γ χ x y) L ≠ 0 ∧ IsUnit (T f p γ χ).det

def Complementary : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (L : List (Node I P)) (U : List P) (R : List (Node I P)),
    full L → U.Nodup → Even U.length → ordered U.toFinset R →
    ∃ s : FieldOf f p, signed _ s ∧ ∀ χ : AddChar G ℂ,
      pf (fun x y ↦ T f p γ χ x y) L * pf (fun i j ↦ responseAt f p γ χ i j) U =
        s * pf (fun x y ↦ T f p γ χ x y) R

def Matchings : Prop := PairLaw ∧ PfSum ∧ Complementary

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
