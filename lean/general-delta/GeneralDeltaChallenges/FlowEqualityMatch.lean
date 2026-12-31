import GeneralDeltaChallenges.FlowEqualityPorts
import GeneralDeltaChallenges.FlowEqualityPairing

/-! # The signed matching model on individual states -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Wick Finset
open scoped Classical

variable {K V I G : Type} [AddCommGroup G] {w : ℕ}

abbrev Port (w : ℕ) := Bool × Fin w
abbrev Probe (w : ℕ) (K : Type) := Bool × (Fin w → K)
abbrev Label (w : ℕ) (K V : Type) := Probe w K ⊕ State V

/-- A matching edge at a site, a physical edge, or a connection from
a test vector to a hole. The weight of a test vector may be arbitrary. -/
inductive Bond (f : I → Dart V) (γ : I → G) (τ : Terminals V w) :
    Label w K V → Label w K V → G → Prop
  | stay (x) : Bond f γ τ (.inr x) (.inr (mate x)) 0
  | step (i) : Bond f γ τ (.inr (f i).tail) (.inr (mate (f i).head)) (γ i)
  | hole (d v i) : Bond f γ τ (.inl (d,v)) (.inr (mate (τ (d,i)))) 0
  | flip {x y g} : Bond f γ τ x y g → Bond f γ τ y x g

def states (L : List V) : List (State V) := L.flatMap fun v ↦ [(v,true),(v,false)]

def MatchPort : Prop :=
  ∀ {K V I G : Type} [AddCommGroup G] {w h : ℕ} (f : I → Dart V) (γ : I → G)
    (τ : Terminals V w) (L : List V) (M : List (Probe w K)) (g : G),
    L.Nodup → Test Prod.fst M → M.length ≤ 4*h →
    Paired (Bond f γ τ) (M.map Sum.inl ++ (states L).map Sum.inr) g → OpenWord f γ τ h g

end GroupOptimization.GeneralDeltaIP.Flow.Equality
