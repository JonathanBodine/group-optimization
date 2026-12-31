import GeneralDeltaChallenges.DeviceExtract
import GeneralDeltaChallenges.CliqueRainbow

/-! # Tracing a minor through disjoint star replacements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

def Survivor (U : Space E) (q : I → E) (P : Set E) (R : Space I) :=
  Injective q ∧ Disjoint (Set.range q) P ∧ copies (center U P) q = R

def Thin (q : I → E) (e : Fin 3 → E) := (q ⁻¹' Set.range e).Subsingleton

def Active (R : Space I) := ∀ i, ∃ z ∈ R, z i ≠ 0

def Undo : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E)
    (q : I → E) (P : Set E) (R : Space I) (e : Fin 3 → E),
    Injective e → shift e ∈ U → Survivor (U.map (omitOne e)) q P R →
    Thin q e → Active R → ∃ q' P', Survivor U q' P' R ∧
      ∀ i, q' i = q i ∨ (q i ∈ Set.range e ∧ q' i ∈ Set.range e)

def Reverse : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E)
    (q : I → E) (P : Set E) (R : Space I) (r : C → Fin 3 → E) (J : Finset C),
    Apart r J → Free U r J → Survivor (U.map (turn r J)) q P R →
    (∀ j ∈ J, Thin q (r j)) → Active R → ∃ q' P', Survivor U q' P' R

def Choose : Prop :=
  ∀ s, ∃ n, ∀ {E C : Type} [Fintype E] (U : Space E)
    (r : C → Fin 3 → E) (J : Finset C),
    Apart r J → HasMinor U (gradient n) →
      ∃ (q : Edge s → E) (P : Set E), Specified U q P ∧ ∀ j ∈ J, Thin q (r j)

def Gradient : Prop :=
  ∀ s, 3 ≤ s → Active (gradient s) ∧ Active (dual (gradient s))

end GroupOptimization.GeneralDeltaIP.DeviceClique
