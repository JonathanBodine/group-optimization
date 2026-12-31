import GeneralDeltaChallenges.MarkSpine

/-! # Disjoint routes from all exits of the sample to the path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

def plenty (s : ℕ) := 8 * (2 * allowance s + 8 * s + 1)

def doors (G : Ends ι V) (Y D : Set ι) := border G D \ border G Y

def OuterTest : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (s d : ℕ) (Y : Set ι) (F T A : Finset C) (L : C → Set ι)
    (p : C → V) (m : ℕ) (l : Fin m → V), 3 ≤ s → plenty s ≤ Fintype.card C →
    Network G cog e a → Anchors G e p → Pool G e s d Y F L → Exits G s d Y T L →
    T ⊆ F → A ⊆ T → A.card = s → Spine G e p (sample Y L A) l →
    Escape G (sample Y L A)ᶜ (border G Y) (doors G Y (sample Y L A)) (Set.range l) ∅ (d * s)

structure Routes (G : Ends ι V) (Y D : Set ι) {m : ℕ} (l : Fin m → V)
    (f : ↥(doors G Y D) → Fin m) (J : ↥(doors G Y D) → Set V) : Prop where
  line : Line G Dᶜ l
  avoid : Disjoint (Set.range l) (touches G D)
  inj : Injective f
  each : ∀ i, Joined G Dᶜ (J i) ∧ i.val ∈ J i ∧ J i ∩ touches G D ⊆ {i.val} ∧
    Disjoint (J i) (Set.range l) ∧ ∃ v ∈ J i, Near G Dᶜ v (l (f i))
  apart : ∀ i j, i ≠ j → Disjoint (J i) (J j)

def OuterArms : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (s d : ℕ) (Y : Set ι) (F T A : Finset C) (L : C → Set ι),
    3 ≤ s → plenty s ≤ Fintype.card C → Network G cog e a →
    Pool G e s d Y F L → Exits G s d Y T L → T ⊆ F → A ⊆ T → A.card = s →
    ∃ (m : ℕ) (l : Fin m → V), ∃ f J, Routes G Y (sample Y L A) l f J

end GroupOptimization.GeneralDeltaIP.Mark
