import GeneralDeltaChallenges.FlowMoves

/-! # Signed prices and a polynomial list of separating shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine

variable {V I : Type}

def balanced [Fintype V] (f : I → Dart V) (S : Finset V) :=
  ∃ η : V → ℤ, Signs η ∧ ∀ i, inside S (f i) → η ⬝ᵥ Values f i = 0

structure Report (V I : Type) where
  scale : ℤ
  price : V → ℤ
  loss : I → ℤ
  active : I → V → Prop
  shore : I → V → Finset V

structure Report.Valid [DecidableEq V] [Fintype V] [Fintype I] (f : I → Dart V) (c : I → ℤ)
    (t : Report V I) : Prop where
  pos : 0 < t.scale
  nonneg : ∀ i, 0 ≤ t.loss i
  bound : ∀ i, t.price ⬝ᵥ Values f i ≤ t.scale * c i + t.loss i
  hard : ∀ i v, t.active i v →
    ¬balanced f (t.shore i v) ∧ ¬balanced f (t.shore i v)ᶜ
  cover : ∀ z, bits z → flux f z = 0 →
    2 * ∑ i, t.loss i ≤ t.scale * (c ⬝ᵥ z) ∨
      ∃ i v, t.active i v ∧ load f z (t.shore i v) ≤ 2

def Report.encode {n m : ℕ} (t : Report (Fin n) (Fin m)) : Value :=
  .pair (.pair (.rat t.scale) (.integerVector t.price)) (.pair (.integerVector t.loss)
    (.vec m fun i ↦ .vec n fun v ↦ .pair (.bit (decide (t.active i v))) (.mask (t.shore i v))))

def Certificates : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ graphCode (f i)) → BitData src (fun i ↦ .integerVector (c i)) →
    (∀ i z, bits z → flux (f i) z = 0 → 0 ≤ c i ⬝ᵥ z) →
    ∃ t : ∀ i, Report (Fin (n i)) (Fin (m i)),
      BitData src (fun i ↦ (t i).encode) ∧ ∀ i, (t i).Valid (f i) (c i)

end GroupOptimization.GeneralDeltaIP.Flow.Cone
