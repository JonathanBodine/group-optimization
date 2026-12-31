import GeneralDeltaChallenges.BitPrograms

/-! # Minimum-price paths in a ranked list of transitions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

structure Chain (m : ℕ) (V : Type) where
  first : V
  last : V
  ok : Fin m → Prop
  src : Fin m → V
  dst : Fin m → V
  price : Fin m → ℤ

namespace Chain

variable {m : ℕ} {V : Type} (D : Chain m V)

def Path : V → List (Fin m) → V → Prop
  | a, [], b => a = b
  | a, i :: L, b => D.ok i ∧ D.src i = a ∧ Path (D.dst i) L b

def Ranked := ∃ ρ : V → ℕ, ∀ i, D.ok i → ρ (D.src i) < ρ (D.dst i)

def input : Value :=
  .pair (.mask (univ.filter D.ok)) (.pair (.integerVector D.price)
    (.pair (.bit (decide (D.first = D.last)))
      (.pair (.mask (univ.filter fun i ↦ D.src i = D.first))
        (.pair (.mask (univ.filter fun i ↦ D.dst i = D.last))
          (.vec m fun i ↦ .mask (univ.filter fun j ↦ D.dst i = D.src j))))))

def output (yes : Prop) (L : List (Fin m)) : Value :=
  .pair (.bit (decide yes)) (.vec L.length fun j ↦ .idx (L.get j).val)

end Chain

def ChainPrice : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {m : Ω → ℕ} {V : Ω → Type}
    {D : ∀ i, Chain (m i) (V i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (D i).input) → (∀ i, (D i).Ranked) →
    ∃ (yes : Ω → Prop) (L : ∀ i, List (Fin (m i))),
      BitData src (fun i ↦ Chain.output (yes i) (L i)) ∧
      ∀ i, (yes i → (D i).Path (D i).first (L i) (D i).last) ∧
        ∀ W, (D i).Path (D i).first W (D i).last →
          yes i ∧ ((L i).map (D i).price).sum ≤ (W.map (D i).price).sum

end GroupOptimization.GeneralDeltaIP.Flow.Tables
