import GeneralDeltaChallenges.FlowBoard
import GeneralDeltaChallenges.FlowChain

/-! # Using the list of bids and recovering the original table choices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {m : ℕ}

def board (w : Fin m → J.Offer) (d : J.Word) : Chain m J.Node where
  first := J.startNode
  last := J.stopNode d
  ok j := (w j).yes
  src j := (w j).test.src
  dst j := (w j).test.dst
  price j := (w j).fee

def retrieve (w : Fin m → J.Offer) : List (Fin m) → J.Word
  | [] => J.x
  | j :: l => J.overlay ((w j).test.label (w j).child) (retrieve w l)

def BoardSearch : Prop :=
  ChainPrice →
  ∀ {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {m : Ω → ℕ}
    {w : ∀ i, Fin (m i) → (J i).Offer} {d : ∀ i, (J i).Word},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ (J i).keys (d i)) →
    BitData src (fun i ↦ (J i).nodeData e (J i).startNode) →
    BitData src (fun i ↦ (J i).nodeData e ((J i).stopNode (d i))) →
    BitData src (fun i ↦ .vec (m i) fun j ↦ (w i j).data e) →
    (∀ i, (board (w i) (d i)).Ranked) →
    ∃ (yes : Ω → Prop) (L : ∀ i, List (Fin (m i))),
      BitData src (fun i ↦ output (J i).T (yes i) ((J i).overlay (d i) (retrieve (w i) (L i)))) ∧
      ∀ i, let Q := board (w i) (d i)
        (yes i → Q.Path Q.first (L i) Q.last) ∧
          ∀ W, Q.Path Q.first W Q.last →
            yes i ∧ ((L i).map Q.price).sum ≤ (W.map Q.price).sum

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
