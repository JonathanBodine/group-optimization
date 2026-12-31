import GeneralDeltaChallenges.FlowEqualityVariation

/-! # Variations supported on an incident star -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K U J : Type} [Field K] [Algebra ℂ K]

def Pivot (d : Derivation ℂ K K) (P : Matrix U J K) (A : Matrix J J K) (x : J)
    (v : U → K) :=
  ∀ i, ∃ a : K, (P.map d).col i = a • P.col x - (A i x) • v

structure Swing (d : Derivation ℂ K K) (P Q : Matrix U J K) (A B : Matrix J J K)
    (Z : Matrix U U K) (s : K) (x : J) (v u : U → K) : Prop where
  left : Pivot d P A x v
  right : Pivot d Q B x u
  turn : Z.map d = s • wedge (P.col x) v - wedge (Q.col x) u

def EdgeSwing : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w : ℕ}
    (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
    (s : Fn V I) (δ : I ⊕ V → Var V I), Basis δ → (∀ e, δ e s = 0) →
    ∀ e, let P := plain f τ
         let Q := colored f γ τ j s
         Swing (δ e) P Q (inv f (fun _ ↦ 1)) (inv f (twist γ j)) (defect f γ τ j s) s
           (leftEnd f e) (P.col (rightEnd f e)) (char V I j (charge γ e) • Q.col (rightEnd f e)) ∧
         Swing (-(δ e)) P Q (inv f (fun _ ↦ 1)) (inv f (twist γ j)) (defect f γ τ j s) s
           (rightEnd f e) (P.col (leftEnd f e)) (char V I j (charge γ e) • Q.col (leftEnd f e))

end GroupOptimization.GeneralDeltaIP.Flow.Equality
