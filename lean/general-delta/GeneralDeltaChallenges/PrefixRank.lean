import GeneralDeltaChallenges.PrefixRepeated

/-! # Bounded rank corrections with all prefix rows present -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J K X Y E M F : Type} {d k m n p r s t l b : ℕ}

def corrections (f : J → Bits I) (k : ℕ) (A : Set (Bits I)) :=
  ∃ V : Space I, finrank (ZMod 2) V ≤ k ∧ ∀ j, ∃ v ∈ V, f j - v ∈ A

def containsAll (f : J → Bits (Fin (n+1))) :=
  ∀ c : Fin (n+2), ∃ j, f j = initial n c.val

def Restrict : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : J → Bits I) (p : K → I) (k : ℕ),
    laminarCost f Set.univ k → ∃ A : Set (Bits K), family A ∧ closed A ∧
      corrections (fun j ↦ f j ∘ p) k A

def Recover : Prop :=
  ∀ {J : Type} {n k : ℕ} (f : J → Bits (Fin (n+1))) (A : Set (Bits (Fin (n+1)))),
    containsAll f → corrections f k A → Prefixes A k

def adjacent (n : ℕ) : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Fin n) where
  toFun x i := x i.castSucc + x i.succ
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; ac_rfl
  map_smul' _ _ := by funext i; simp [mul_add]

def Joint : Prop :=
  ∀ {J : Type} [Fintype J] {n k : ℕ} (f : J → Bits (Fin (n+1))) (A : Set (Bits (Fin (n+1)))),
    containsAll f → family A → closed A → corrections f k A →
      ∃ B : Set (Fin n), B.ncard ≤ exceptions k ∧ cost (adjacent n ∘ f) Set.univ Bᶜ k

def Extra : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (B : Set I) (k : ℕ),
    cost f Set.univ Bᶜ k → editRows f Set.univ (k+B.ncard)

def WithPrefixes : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {n k : ℕ}
    (f : J → Bits I) (p : Fin (n+1) → I), containsAll (fun j ↦ f j ∘ p) →
    laminarCost f Set.univ k →
    editRows (fun j ↦ adjacent n (f j ∘ p)) Set.univ (k + exceptions k)

end GroupOptimization.GeneralDeltaIP.PrefixTest
