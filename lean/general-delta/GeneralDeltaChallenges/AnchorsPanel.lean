import GeneralDeltaChallenges.AnchorsChecks

/-! # Endpoint equations with one large equality class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

structure Panel (n : ℕ) where
  bulk : Set (Label n)
  pins : Set (Label n)
  tie : Label n → Label n → Prop
  uses : ∀ i j, tie i j → i ∈ pins ∧ j ∈ pins

def agrees (D : Panel n) (v : Bits (Label n)) :=
  (∀ i ∈ D.bulk, ∀ j ∈ D.bulk, v i = v j) ∧ ∀ i j, D.tie i j → v i = v j

def solves [Fintype T] (P : Road n S T) (D : Panel n) :=
  (∀ z, ∃ x, agrees D (ends P x z) ∧ evaluate P.out x = 0) ∧
    ∀ x, agrees D (ends P x 0) → x = 0

def tally (S C : Type) [Fintype S] [Fintype C] :=
  cap S C + 2*Fintype.card (Bits C)

abbrev budget (S T : Type) [Fintype S] [Fintype T] :=
  tally S (Colors T)

def EndTests : Prop :=
  ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : Road n S T), ∃ D : Panel n,
    D.pins.ncard ≤ budget S T ∧ solves P D

def testPanel (r : Fin (n+1) → Label n) (c : Fin (n+1) → C)
    (p : Bits C → Fin (n+1)) (D : Set (Fin (n+1))) : Panel n where
  bulk := insert (0,false) (r '' Dᶜ)
  pins := r '' D ∪ Set.range (fun u : Bits C × Bool ↦ (p u.1,u.2))
  tie i j :=
    (∃ a ∈ D, ∃ b ∈ D, c a = c b ∧ i = r a ∧ j = r b) ∨
    ∃ u, i = (p u,false) ∧ j = (p u,true)
  uses := by
    rintro i j (⟨a,ha,b,hb,_,rfl,rfl⟩|⟨u,rfl,rfl⟩)
    · exact ⟨Or.inl ⟨_,ha,rfl⟩,Or.inl ⟨_,hb,rfl⟩⟩
    exact ⟨Or.inr ⟨(u,false),rfl⟩,Or.inr ⟨(u,true),rfl⟩⟩

def PanelSize : Prop :=
  ∀ {n : ℕ} {C : Type} [Fintype C] (r : Fin (n+1) → Label n) (c : Fin (n+1) → C)
    (p : Bits C → Fin (n+1)) (D : Set (Fin (n+1))),
    (testPanel r c p D).pins.ncard ≤ D.ncard + 2*Fintype.card (Bits C)

def PanelEquations : Prop :=
  ∀ {n : ℕ} {S T C : Type} [Fintype T] (P : Road n S T)
    (r : Fin (n+1) → Label n) (c : Fin (n+1) → C)
    (p : Bits C → Fin (n+1)) (D : Set (Fin (n+1))) x z,
    agrees (testPanel r c p D) (ends P x z) ↔
      (∀ u, x (p u) = 0) ∧ ∃ v : Bits C, ends P x z ∘ r = masked D (v ∘ c)

end GroupOptimization.GeneralDeltaIP.Anchors
