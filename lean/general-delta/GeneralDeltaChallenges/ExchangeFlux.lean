import GeneralDeltaChallenges.ExchangeTrial

/-! # Reading charges on the vertices from a word on step labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open PotentialTable TableCut Mark Switch

variable {T : Relations.Rel F V} {A B : Set V} {Y : Set W} {own : V → W}

variable {L : Submodule ℚ (F ⊕ E → ℚ)} {U : Relations.Rel F E} {H : Set F}

def off (F E : Type) (K : Type) [Field K] (Y : Submodule K (F ⊕ E → K)) (H : Set F) :=
  Y ⊓ LinearMap.ker (restrictCoords K ((Sum.inl : F → F ⊕ E) '' H))

def side (F V K : Type) [Field K] := read K (Sum.inl : F → F ⊕ V)

variable [Fintype E]

def flux (F K : Type) [Field K] (a z : E → V) : (F ⊕ E → K) →ₗ[K] (F ⊕ V → K) where
  toFun w := Sum.elim (fun i ↦ w (.inl i))
    (fun v ↦ ∑ e, w (.inr e) * ((if z e = v then 1 else 0) - (if a e = v then 1 else 0)))
  map_add' u v := by ext (i|i) <;> simp [add_mul,sum_add_distrib]
  map_smul' c u := by ext (i|i) <;> simp [mul_sum,mul_assoc]

def readings (a z : E → V) (L : Submodule K (F ⊕ E → K)) (H : Set F) :=
  (off F E K L H).map (flux F K a z)

def Transpose : Prop :=
  ∀ {E V F K : Type} [Field K] [Fintype E] [Fintype V] [Fintype F]
    (a z : E → V) (w : F ⊕ E → K) (q : F → K) (u : V → K),
    flux F K a z w ⬝ᵥ Sum.elim q u = w ⬝ᵥ Sum.elim q (diff K a z u)

def Graph : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
    (a z : E → V) (L : Submodule ℚ (F ⊕ E → ℚ)) (H : Set F),
    copies L Sum.inr = tension ℚ a z →
    Set.InjOn (side F V ℚ) ↑(readings a z (dual L) H)

def Canonical : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
    (a z : E → V) (T : Relations.Rel F V) (H : Set F), Balanced a z T →
      readings a z (dual (display a z T)) H = Block.center T (Sum.inl '' H)

def Parity : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F]
    (a z : E → V) (Y : Submodule ℚ (F ⊕ E → ℚ)),
    (modTwo Y).map (flux F (ZMod 2) a z) ≤ modTwo (Y.map (flux F ℚ a z))

end GroupOptimization.GeneralDeltaIP.PathExchange
