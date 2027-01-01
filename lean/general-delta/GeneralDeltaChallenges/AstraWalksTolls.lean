import GeneralDeltaChallenges.AstraWalksCheap
import GeneralDeltaChallenges.Paper6Tolls

/-! # Lemma M.5 and Theorem 13.9. Bounded-load lists with repetitions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GainGraphs GroupSFM GroupSFM.Machine GroupConstrainedIP IP Paper.S6.Tolls
open scoped Classical

variable {n e t : ℕ} {G : Type} [AddCommGroup G] {D : GainMultidigraph (Fin n) (Fin e) G}

def uses (C : Fin t → SimpleCycle D) (v : Fin n) :=
  (univ.filter (fun i ↦ v ∈ (C i).verts)).card

def Thin (d : Fin e → ℚ) (a : ℚ) (C : Fin t → SimpleCycle D) :=
  (∀ i, (C i).gain ≠ 0 ∧ ((C i).arcs.map d).sum < a) ∧
  ∀ v, uses C v < 3*n

namespace MW

variable {V E F : Type}

def frontier (D : GainMultidigraph V E F) (S : Finset V) (j : E) :=
  D.tail j ∈ S ∧ D.head j ∉ S

/-- Dijkstra in settled-set form. At a tie any minimizing tentative walk is allowed. -/
inductive Dijkstra (D : GainMultidigraph V E F) (d : E → ℚ) (x : V) :
    Finset V → (V → List E) → Prop
  | start : Dijkstra D d x {x} (fun _ ↦ [])
  | settle {S p} (old : Dijkstra D d x S p) (i : E) (cross : frontier D S i)
      (least : ∀ j, frontier D S j →
        ((p (D.tail i)).map d).sum + d i ≤ ((p (D.tail j)).map d).sum + d j) :
      Dijkstra D d x (insert (D.head i) S)
        (Function.update p (D.head i) (p (D.tail i) ++ [i]))

def Complete (D : GainMultidigraph V E F) (d : E → ℚ) (x : V) (S : Finset V)
    (p : V → List E) :=
  Dijkstra D d x S p ∧ ∀ i, D.tail i ∈ S → D.head i ∈ S

def cover (D : GainMultidigraph (Fin n) (Fin e) G) :
    GainMultidigraph (Fin n × G) (Fin e × G) Unit where
  tail j := (D.tail j.1,j.2)
  head j := (D.head j.1,j.2 + D.gain j.1)
  gain _ := ()

def lengths (B : ℕ) (u : Fin n → ℚ) (v : Fin n) := B * u v / ∑ x, u x

def doubleOn (u : Fin n → ℚ) (S : Finset (Fin n)) (v : Fin n) :=
  if v ∈ S then u v + u v else u v

/-- Exactly one shortest-path run per root. A failed round returns a nonzero
simple cycle contained in a short projected walk. -/
def Test (D : GainMultidigraph (Fin n) (Fin e) G) (d : Fin e → ℚ) (C : Option (SimpleCycle D)) :=
  let w := fun i : Fin e × G ↦ d i.1
  ∃ (S : Fin n → Finset (Fin n × G)) (p : Fin n → Fin n × G → List (Fin e × G)),
    (∀ r, Complete (cover D) w (r,0) (S r) (p r)) ∧
    match C with
    | none => ∀ r g, g ≠ 0 → (r,g) ∈ S r → 1 ≤ ((p r (r,g)).map w).sum
    | some Q => ∃ r g, g ≠ 0 ∧ (r,g) ∈ S r ∧ ((p r (r,g)).map w).sum < 1 ∧
        Q.gain ≠ 0 ∧ Q.arcs.Sublist ((p r (r,g)).map Prod.fst)

def Multiplicative : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] {n e : ℕ}
    (D : GainMultidigraph (Fin n) (Fin e) G) (d : Fin e → ℚ) (a : ℚ) (P : ℕ),
    0 ≤ d → 0 < a → 1 ≤ P →
    let B := 4*P
    ∃ t ≤ B*n, ∃ (C : Fin t → SimpleCycle D) (u : ℕ → Fin n → ℚ), u 0 = 1 ∧
      (∀ i : Fin t, Test D (Toll.arcLength D d a (lengths B (u i))) (some (C i)) ∧
        u (i.val+1) = doubleOn (u i) (C i).verts) ∧
      ((Toll.ChargesWalks D d a B ⊥ (lengths B (u t)) ∧
        (n = 0 ∨ (t < B*n ∧ Test D (Toll.arcLength D d a (lengths B (u t))) none))) ∨
        (t = B*n ∧ Thin d a C))

end MW

def cycleCode (C : Fin t → SimpleCycle D) :=
  Value.vec t fun i ↦ Value.ofList (fun j ↦ .idx j.val) (C i).arcs

def tollReply {g : ℕ} (i : Job g) (c : ℕ) (out : Value) : Prop :=
  (∃ y : Fractions i.n, out = .pair (.bit true) (.fractions y) ∧
    Charges i.D (i.a.val 0) ⊥ (cycleBudget g c) y.val) ∨
  ∃ C : Fin (cycleBudget g c * i.n) → SimpleCycle i.D.D,
    out = .pair (.bit false) (cycleCode C) ∧ Thin i.D.price.val (i.a.val 0) C ∧
      i.Robust (weightBudget g c) c

def TollLists : Prop :=
  ∀ g c : ℕ, 2 ≤ g → 1 ≤ c → ∃ (q : ICode) (a b : ℕ),
    ∀ i : Job g, Runs q a b i.size i.src (tollReply i c)

end GroupOptimization.GeneralDeltaIP.AstraWalks
