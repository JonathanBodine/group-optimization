import GeneralDeltaChallenges.FlowRoots

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n : ℕ}

def correction (π : Fin n → G) (σ : G) (x : Fin n → ℤ) : G :=
  -(∑ v, x v • π v) + ((∑ v, x v) / 2 : ℤ) • σ

namespace Instance
variable (J : Instance G) (F : Finset (Fin J.s)) (U : Fin J.s → Finset (Fin 3))

def allowed (y : J.Word) :=
  ∀ i, y i ≠ J.x i → i ∈ F ∧ ∀ k ∉ U i, J.move i (y i) k = 0

def inexpensive (D N : ℕ) (T : ℚ) (y : J.Word) :=
  ∀ i, y i ≠ J.x i → (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
    (J.weight i (y i) : ℚ) ≤ T / N ∧ (J.weight i (J.x i) : ℚ) ≤ T / N

def corrected (π : Fin J.n → G) (σ : G) (T : ℚ) (H : AddSubgroup G) :=
  ∀ i ∈ F, ∀ j, (∀ k ∉ U i, J.move i j k = 0) → (J.weight i j : ℚ) ≤ T →
    J.move i j ∈ UnitTransferOrZero → J.shift i j - correction π σ (J.contrib i j) ∈ H

end Instance

def RestrictPrice : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) (D : ℕ),
    ∃ N : ℕ, 0 < N ∧ ∀ (H : AddSubgroup G), H ≠ ⊤ →
    (∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G}
      {F : ∀ i, Finset (Fin (J i).s)} {U : ∀ i, Fin (J i).s → Finset (Fin 3)}
      {π : ∀ i, Fin (J i).n → G} {σ : Ω → G} {T : Ω → ℚ}
      {d : ∀ i, Fin (J i).n → ℤ} {a : Ω → G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ (J i).input e) →
    BitData src (fun i ↦ .mask (F i)) →
    BitData src (fun i ↦ .vec (J i).s fun j ↦ .mask (U i j)) →
    BitData src (fun i ↦ .labels e (π i)) → BitData src (fun i ↦ .groupIndex e (σ i)) →
    BitData src (fun i ↦ .rat (T i)) → BitData src (fun i ↦ .integerVector (d i)) →
    BitData src (fun i ↦ .groupIndex e (a i)) →
    (∀ i, (J i).Ready r) → (∀ i, 0 < T i) → (∀ i, (J i).corrected (F i) (U i) (π i) (σ i) (T i) H) →
    ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
      BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
      ∀ i, (yes i → (∑ j, (J i).contrib j (y i j)) = d i ∧
          (∑ j, (J i).shift j (y i j)) = a i ∧ (J i).allowed (F i) (U i) (y i)) ∧
        ∀ z : (J i).Word, (∑ j, (J i).contrib j (z j)) = d i →
          (∑ j, (J i).shift j (z j)) = a i → (J i).allowed (F i) (U i) z →
          (J i).inexpensive D N (T i) z → yes i ∧ cost (J i).T (y i) ≤ cost (J i).T z

end GroupOptimization.GeneralDeltaIP.Flow.Tables
