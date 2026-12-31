import GeneralDeltaChallenges.PanelChart
import GeneralDeltaChallenges.Farm

/-! # Physical coordinates and local sites of a supplied panel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

def panelFarm (S : Shore.Family n) (D : Boards (Shore.Domain S) p)
    (P : Fin n → Placement t) (z : Fin n → ℤ) (I : Gain.Box n) (c : Fin n → ℤ) :
    Farm t n where
  N i := (S i).card
  K := p
  site i := ⟨(D i).T, (D i).a, (D i).b, z ∘ Shore.label S i,
    ⟨I.lower ∘ Shore.label S i, I.upper ∘ Shore.label S i, fun _ ↦ I.bounds _⟩,
    (-c) ∘ Shore.label S i⟩
  path := P

def panelBound (n : ℕ) := n * heightLimit n

def Farm.indices (U : Farm t n) (π : ∀ i, Fin (U.N i) → Fin n) : Value :=
  .vec n fun i ↦ .vec (U.N i) fun j ↦ .idx (π i j).val

def Farm.parts (U : Farm t n) (π : ∀ i, Fin (U.N i) → Fin n)
    {G : Type} (x : Fin n → G) : ∀ i, Fin (U.N i) → G := fun i ↦ x ∘ π i

structure Assigned (q : ℕ) (J : Base) (I : Gain.Box J.n) (c : Fin J.n → ℤ)
    (U : Farm t J.n) (π : ∀ i, Fin (U.N i) → Fin J.n) : Prop where
  bijective : Function.Bijective (fun j : Σ i, Fin (U.N i) ↦ π j.1 j.2)
  valid : U.Valid
  packed : U.Packed q
  limits : U.Limits (panelBound J.n)
  forward : ∀ x, I.Contains x → J.T *ᵥ x = J.f → ∃ h, U.accepts h (U.parts π x)
  reverse : (∃ x, J.T *ᵥ x = J.f) → ∀ h x, U.accepts h (U.parts π x) →
    I.Contains x ∧ J.T *ᵥ x = J.f
  price : ∀ x, U.price (U.parts π x) = -(c ⬝ᵥ x)
  gain : ∀ {G : Type} [AddCommGroup G] (γ : Fin J.n → G) x,
    U.gain (U.parts π γ) (U.parts π x) = Gain.label γ x

def PrepareSites : Prop :=
  ∀ {Ω : Type} {src y : Ω → Value} {q : ℕ} {J : Ω → Base}
    {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ},
    BitData src (fun i ↦ (J i).input (I i) (c i)) → BitData src y →
    (∀ i, LinearIndependent ℚ (overQ (J i).T).row) →
    (∀ i, Shore.supplied q (J i).n (Binary.dual (Cap.rowSpace (J i).T)) (y i)) →
    ∃ (t : Ω → ℕ) (U : ∀ i, Farm (t i) (J i).n)
      (π : ∀ i j, Fin ((U i).N j) → Fin (J i).n),
      BitData src (fun i ↦ (U i).input) ∧ BitData src (fun i ↦ (U i).indices (π i)) ∧
      BitData src (fun i ↦ .vec (J i).n fun j ↦ .labels (J i).L.e ((U i).parts (π i) (J i).L.γ j)) ∧
      ∀ i, Assigned q (J i) (I i) (c i) (U i) (π i)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
