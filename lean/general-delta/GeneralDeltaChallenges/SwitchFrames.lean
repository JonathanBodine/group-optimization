import GeneralDeltaChallenges.SwitchLists

/-! # A bipartite array of independently switchable coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

abbrev Rect (p q : ℕ) := Fin p × Fin q
abbrev Axis (p q : ℕ) := Fin p ⊕ Fin q

def applyRows [Fintype V] (A : R → Bits V) : Bits V →ₗ[ZMod 2] Bits R :=
  LinearMap.pi fun r ↦ (dotProductBilin (ZMod 2) (ZMod 2)) (A r)

/-- The input variables remain as separate labels alongside the readings. -/
def frame [Fintype V] (A : R → Bits V) : Space (V ⊕ R) :=
  LinearMap.range ({
    toFun := fun x ↦ Sum.elim x (applyRows A x)
    map_add' := by intro x y; ext (i|i) <;> simp
    map_smul' := by intro c x; ext (i|i) <;> simp
  } : Bits V →ₗ[ZMod 2] Bits (V ⊕ R))

def toggle (A : Rect p q → Bits (Axis p q)) (b c : Bits (Rect p q))
    (e : Rect p q) : Bits (Axis p q) :=
  A e + Pi.single (.inl e.1) (b e) + Pi.single (.inr e.2) (c e)

def Freely (U : Space E) (p q : ℕ) :=
  ∃ A : Rect p q → Bits (Axis p q),
    ∀ b c, HasMinor U (frame (toggle A b c))

def Bipartite (n : ℕ) := Subdivision.tension (ZMod 2)
  (Sum.inl ∘ (Prod.fst : Rect n n → Fin n)) (Sum.inr ∘ Prod.snd)

def FrameMinor : Prop :=
  ∀ {V R W I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I] (A : R → Bits V)
    (a : I → R) (b : W → V), Injective a → Injective b →
      HasMinor (frame A) (frame fun i j ↦ A (a i) (b j))

def Match : Prop := ∀ n, HasMinor (Bipartite n) (Clique.gradient n)

def DiagonalBlock : Prop :=
  ∀ {m : ℕ} (X Y : Fin m → Bits (Fin m)),
    ∃ b c, HasMinor (frame (toggle (p := m) (q := m)
      (fun e ↦ Sum.elim (X e.1) (Y e.2)) b c)) (Bipartite m)

def ThinBlock : Prop :=
  ∀ m, ∃ p q, ∀ {E : Type} [Fintype E] (U : Space E), Freely U p q →
    ∃ X Y : Fin m → Bits (Fin m), ∀ b c, HasMinor U
      (frame (toggle (p := m) (q := m) (fun e ↦ Sum.elim (X e.1) (Y e.2)) b c))

def Force : Prop :=
  ∀ m, ∃ p q, ∀ {E : Type} [Fintype E] (U : Space E), Freely U p q → HasMinor U (Clique.gradient m)

end GroupOptimization.GeneralDeltaIP.Switch
