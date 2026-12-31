import GeneralDeltaChallenges.FarmExceptions
import GeneralDeltaChallenges.LayerBonus
import GeneralDeltaChallenges.FarmTrials

/-! # Optimizing a single rounding cube at three-terminal sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset
open scoped Classical

open Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} (F : Farm n s) (select : Site.Selector)
  (y : Fin n → ℤ) {H : Type} [AddCommGroup H] (γ : ∀ i, Fin (F.N i) → H)

namespace Farm

structure Bid {n s : ℕ} (D : Farm n s) where
  yes : Prop
  word : D.Word

def Bid.input {n s : ℕ} {D : Farm n s} (r : D.Bid) :=
  Value.pair (.bit (decide r.yes)) (D.encode r.word)

def ValidBid (a : H) (r : F.Bid) :=
  r.yes → (∃ h, F.accepts h r.word) ∧ F.gain γ r.word = a

def beats (r : F.Bid) (x : F.Word) := r.yes ∧ F.price x ≤ F.price r.word

def Starts (a : H) (h : Fin n → ℤ) :=
  let x := F.baseline select h
  F.accepts h x ∧ F.gain γ x = a

def RoundAnswer (a : H) (r : F.Bid) : Prop :=
  F.ValidBid γ a r ∧ (F.Legal y → ∀ b, F.Starts select γ a (roundAt y b) →
    F.beats r (F.baseline select (roundAt y b)))

def Quality (a : H) (r : F.Bid) :=
  F.ValidBid γ a r ∧ ∀ h x, F.accepts h x → F.gain γ x = a → F.beats r x

end Farm

def FarmRound : Prop :=
  ∃ select : Site.Selector, SelGood select ∧
  ∀ {Ω : Type} {src : Ω → Value} {q g : ℕ} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G} {y : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Packed q) → (∀ i, (L i).m ≤ g) →
    BitData src (fun i ↦ .integerVector (y i)) →
    ∃ r : ∀ i, (F i).Bid, BitData src (fun i ↦ (r i).input) ∧
      ∀ i, (F i).RoundAnswer select (y i) (γ i) (L i).r (r i)

def FarmPricing : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {q g : ℕ} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G} {B : Ω → ℕ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Packed q) → (∀ i, (L i).m ≤ g) →
    BitData src (fun i ↦ .idx (B i)) → (∀ i, (F i).Limits (B i)) →
    ∃ r : ∀ i, (F i).Bid, BitData src (fun i ↦ (r i).input) ∧
      ∀ i, (F i).Quality (γ i) (L i).r (r i)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
