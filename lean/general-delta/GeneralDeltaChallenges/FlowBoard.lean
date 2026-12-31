import GeneralDeltaChallenges.FlowPiece
import GeneralDeltaChallenges.FlowSparse

/-! # Frontiers and bids for a single order step -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

abbrev Level (J : Instance G) := Finset (State (Fin J.n))

def pending {n : ℕ} (X : Finset (State (Fin n))) (v : Fin n) := ∀ a, (v,a) ∈ X

def past {n : ℕ} (X : Finset (State (Fin n))) := univ.filter fun v ↦ ¬ pending X v

def paid (J : Instance G) (X : J.Level) (i : Fin J.s) :=
  2 ≤ (univ.filter fun k ↦ ∃ v ∈ past X, pin (J.A i k) v ≠ 0).card

def straddles (J : Instance G) (X : J.Level) (i : Fin J.s) (j : Fin (J.T i).size) :=
  (∃ v ∈ past X, J.contrib i j v ≠ 0) ∧ (∃ v ∉ past X, J.contrib i j v ≠ 0)

def front (J : Instance G) (X : J.Level) (y : J.Word) : J.Word :=
  fun i ↦ if J.straddles X i (y i) then y i else J.x i

def overlay (J : Instance G) (p z : J.Word) : J.Word :=
  fun i ↦ if p i = J.x i then z i else p i

def separate (J : Instance G) (p z : J.Word) := ∀ i, p i ≠ J.x i → z i = J.x i

def newAt (X Y : J.Level) (v : Fin J.n) := pending X v ∧ ¬ pending Y v

def payNow (J : Instance G) (X Y : J.Level) (i : Fin J.s) :=
  ¬ J.paid X i ∧ J.paid Y i

def token (J : Instance G) (X Y : J.Level) (p : J.Word) : J.Word :=
  fun i ↦ if J.payNow X Y i then p i else J.x i

structure Trial (J : Instance G) where
  X : J.Level
  Y : J.Level
  a : G
  b : G
  p : J.Word

abbrev Node (J : Instance G) := J.Level × J.Word × G

def nodeData (J : Instance G) (e : Fin g ≃ G) (t : J.Node) : Value :=
  .pair ((Atlas.number J.n).bits t.1) (.pair (J.keys t.2.1) (.groupIndex e t.2.2))

def startNode (J : Instance G) : J.Node := (univ,J.x,0)

def stopNode (J : Instance G) (d : J.Word) : J.Node :=
  (∅,J.x,J.a - mark J.T J.x - ∑ i, J.shift i (d i))

namespace Trial

variable (t : J.Trial)

def src : J.Node := (t.X,J.front t.X t.p,t.a)

def dst : J.Node := (t.Y,J.front t.Y t.p,t.b)

def live (d : J.Word) (H : AddSubgroup G) (τ : ℚ) :=
  univ.filter fun i ↦ i ∉ J.rare H τ ∧ d i = J.x i ∧
    t.p i = J.x i ∧ J.payNow t.X t.Y i

def demand (d : J.Word) (v : Fin J.n) : ℤ :=
  if newAt (J := J) t.X t.Y v then
    -((∑ i, J.contrib i (d i)) v + (∑ i, J.contrib i (t.p i)) v)
  else 0

def target := t.b - t.a - ∑ i, J.shift i (J.token t.X t.Y t.p i)

def label (z : J.Word) := J.overlay (J.token t.X t.Y t.p) z

def Fits (d : J.Word) (z : J.Word) :=
  (∑ i, J.contrib i (z i)) = t.demand d ∧ (∑ i, J.shift i (z i)) = t.target

end Trial

structure Offer (J : Instance G) where
  yes : Prop
  test : J.Trial
  child : J.Word

namespace Offer

variable (o : J.Offer)

def fee := cost J.T (o.test.label o.child) - cost J.T J.x

def data (e : Fin g ≃ G) : Value :=
  .pair (.bit (decide o.yes)) (.pair (J.nodeData e o.test.src)
    (.pair (J.nodeData e o.test.dst) (.pair (.rat o.fee) (J.keys (o.test.label o.child)))))

end Offer

structure Complete {m : ℕ} (w : Fin m → J.Offer) (d : J.Word) (R : J.Roots E)
    (A : Atlas J.n G) (H : AddSubgroup G) (τ b : ℚ) (D N B : ℕ) : Prop where
  valid : ∀ j, (w j).yes →
    let t := (w j).test
    A.Edge t.X t.Y ∧ J.separate d t.p ∧ t.Fits d (w j).child ∧
    ∀ i, (w j).child i ≠ J.x i → i ∈ t.live d H τ
  covers : ∀ t : J.Trial, A.Edge t.X t.Y → J.separate d t.p →
    (univ.filter fun i ↦ t.p i ≠ J.x i).card ≤ 2 * B →
    ∃ j, (w j).test = t ∧ ∃ π σ U, A.PieceData R H b t.X t.Y π σ U ∧
      ∀ z, t.Fits d z → J.allowed (t.live d H τ) U z →
        J.inexpensive D N (b/32) z →
        (w j).yes ∧ cost J.T (w j).child ≤ cost J.T z

def BoardPrice : Prop :=
  Piece → Sparse → RestrictPrice →
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) (D : ℕ),
    ∃ N : ℕ, 0 < N ∧ ∀ (H : AddSubgroup G), H ≠ ⊤ →
    (∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
    ∀ (P M B : ℕ)
      {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {E : Ω → Type}
      {R : ∀ i, (J i).Roots (E i)} {A : ∀ i, Atlas (J i).n G} {τ b : Ω → ℚ}
      {d : ∀ i, (J i).Word},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ (A i).input e) →
    BitData src (fun i ↦ .rat (τ i)) → BitData src (fun i ↦ .rat (b i)) →
    BitData src (fun i ↦ (J i).keys (d i)) →
    (∀ i, (J i).Ready r) → (∀ i, (R i).Full) →
    (∀ i, 0 < b i) → (∀ i, b i ≤ τ i) → (∀ i, (A i).Good (R i) H (b i) P M B) →
    ∃ (m : Ω → ℕ) (w : ∀ i, Fin (m i) → (J i).Offer),
      BitData src (fun i ↦ (J i).nodeData e (J i).startNode) ∧
      BitData src (fun i ↦ (J i).nodeData e ((J i).stopNode (d i))) ∧
      BitData src (fun i ↦ .vec (m i) fun j ↦ (w i j).data e) ∧
      ∀ i, Complete (w i) (d i) (R i) (A i) H (τ i) (b i) D N B

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
