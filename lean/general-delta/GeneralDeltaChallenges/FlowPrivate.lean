import GeneralDeltaChallenges.PortEncode
import GeneralDeltaChallenges.BasePricing
import Challenges.GroupConstrainedIP.Tables

/-! # Priced traces at one three-terminal private block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


variable {n r p m : ℕ} {G : Type} [AddCommGroup G]

/-- The three signed terminal contributions of a physical word. -/
def trace (D : Board (Fin n) r) (x : Fin n → ℤ) : Triple :=
  ![D.a ⬝ᵥ x, D.b ⬝ᵥ x - D.a ⬝ᵥ x, -(D.b ⬝ᵥ x)]

structure Menu (G : Type) where
  size : ℕ
  q : Fin size → Triple
  h : Fin size → G
  c : Fin size → ℤ
  valid : ∀ j, q j ∈ W
  distinct : Function.Injective fun j ↦ (q j, h j)

namespace Menu

variable (T : Menu G)

def entry (i : Fin T.size) : Ports.Entry G := ⟨T.q i,T.h i,T.c i⟩

def table (pos : 0 < T.size) : Ports.Table G :=
  ⟨T.size,T.entry,pos,T.valid,T.distinct⟩

def offers (q : Triple) (h : G) (c : ℤ) :=
  ∃ i, T.q i = q ∧ T.h i = h ∧ T.c i = c

def input (e : Fin m ≃ G) : Value :=
  .vec T.size fun j ↦ .pair (.integerVector (T.q j))
    (.pair (.groupIndex e (T.h j)) (.rat (T.c j)))

def output (e : Fin m ≃ G) (x : Fin T.size → Fin n → ℤ) : Value :=
  .pair (T.input e) (.vec T.size fun j ↦ .integerVector (x j))

/-- For any subcollection of a single conformal step list, the actual minimum
is no more than the initial cost plus the corresponding step costs. -/
def Exchange : Prop :=
  ∀ i j : Fin T.size, ∃ (d : ℕ) (v : Fin d → Triple) (a : Fin d → G) (w : Fin d → ℤ),
    (∑ l, v l) = T.q j - T.q i ∧ (∑ l, a l) = T.h j - T.h i ∧
    (∑ l, w l) = T.c j - T.c i ∧
    (∀ l, v l ∈ UnitTransferOrZero ∧ Polyhedra.ConformalTo (v l) (T.q j - T.q i)) ∧
    ∀ S : Finset (Fin d), ∃ z, T.offers (T.q i + ∑ l ∈ S, v l)
      (T.h i + ∑ l ∈ S, a l) z ∧ z ≤ T.c i + ∑ l ∈ S, w l

end Menu

structure Correct (D : Board (Fin n) r) (b : Fin r → ℤ) (I : Gain.Box n)
    (γ : Fin n → G) (c : Fin n → ℤ) (T : Menu G) (x : Fin T.size → Fin n → ℤ) : Prop where
  row : ∀ j, I.Contains (x j) ∧ D.T *ᵥ x j = b ∧
    trace D (x j) = T.q j ∧ Gain.label γ (x j) = T.h j ∧ c ⬝ᵥ x j = T.c j
  best : ∀ y, I.Contains y → D.T *ᵥ y = b →
    ∃ j, T.q j = trace D y ∧ T.h j = Gain.label γ y ∧ T.c j ≤ c ⬝ᵥ y
  bounded : ∀ j i, |T.q j i| ≤ (2:ℤ) * n

def StepExchange : Prop :=
  ∀ {n r : ℕ} {G : Type} [AddCommGroup G] {D : Board (Fin n) r}
    {b : Fin r → ℤ} {I : Gain.Box n} {γ : Fin n → G} {c : Fin n → ℤ}
    {T : Menu G} {x : Fin T.size → Fin n → ℤ},
    D.Valid → Correct D b I γ c T x → T.Exchange

def PrivateTables : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {g : ℕ} {n r p : Ω → ℕ}
    {D : ∀ i, Board (Fin (n i)) (r i)} {b : ∀ i, Fin (r i) → ℤ}
    {I : ∀ i, Gain.Box (n i)} {c : ∀ i, Fin (n i) → ℤ}
    {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i, Fin (n i) → (L i).G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ PortChart.boardData (D i)) →
    BitData src (fun i ↦ .integerVector (b i)) → BitData src (fun i ↦ (I i).input) →
    BitData src (fun i ↦ .integerVector (c i)) → BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .labels (L i).e (γ i)) →
    (∀ i, (D i).Valid) → (∀ i, (L i).m ≤ g) →
    ∃ (T : ∀ i, Menu (L i).G) (x : ∀ i, Fin (T i).size → Fin (n i) → ℤ),
      BitData src (fun i ↦ (T i).output (L i).e (x i)) ∧
      ∀ i, Correct (D i) (b i) (I i) (γ i) (c i) (T i) (x i)

end GroupOptimization.GeneralDeltaIP.FlowPrivate
