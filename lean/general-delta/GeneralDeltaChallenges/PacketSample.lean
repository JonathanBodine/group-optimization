import GeneralDeltaChallenges.TrackRamsey

/-! # Disjoint homogeneous row and column samples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def clean (q : I → J → C) :=
  (∀ i, Injective (q i)) ∧ (∀ j, Injective (fun i ↦ q i j))

def CleanUp : Prop :=
  ∀ {J C : Type} {t : ℕ} (q : Fin t → J → C), 3 ≤ t → clean q →
    (∀ i j u v, i < j → u < v → ∀ a b, (q i a = q j b ↔ q u a = q v b)) →
    Injective (uncurry q)

def Sample : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (h k t : ℕ), 3 ≤ t →
    ∃ n : ℕ, ∀ {R C S T L : Type} [Fintype S] [Fintype T] [Fintype L] {m : ℕ},
    Fintype.card S ≤ h → Fintype.card T ≤ h → Fintype.card L ≤ k → n ≤ m →
    ∀ (A : Chart R C S T) (p : Fin m → I → R) (q : Fin m → J → C) (col : Fin m → Fin m → L),
    valid A → clean p → clean q →
    ∃ (e : Fin t ↪o Fin m) (B : Band I J S T), recurring A B (p ∘ e) (q ∘ e) ∧
      valid (tile B t) ∧ Injective (uncurry (p ∘ e)) ∧ Injective (uncurry (q ∘ e)) ∧
      (∀ i j u v, i < j → u < v → col (e i) (e j) = col (e u) (e v))

end GroupOptimization.GeneralDeltaIP.Packet
