import GeneralDeltaChallenges.AngularTube
import GeneralDeltaChallenges.TerraceInduced

/-! # Annulus data with a specified set of physical labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

def word (a b : E → V) (H : Set E) :=
  (Device.keep H).comp (Clique.cuts a b)

def balanced [Fintype E] (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (y : Fin (n+1) → V) (z : Bits E) (s : Bits (Fin (m+1))) (t : Bits (Fin (n+1))) :=
  ∀ x : Bits V, word a b H x ⬝ᵥ z + (cyclic m (x ∘ p) ⬝ᵥ s + cyclic n (x ∘ y) ⬝ᵥ t) = 0

def reads (c d : E → F) (H : Set E) (q : I → F) (r : J → F)
    (z : Bits E) (s : Bits I) (t : Bits J) :=
  ∃ (f : Bits F) (u v : ZMod 2), (∀ e ∈ H, Clique.cuts c d f e = z e) ∧
    (∀ i, f (q i) + u = s i) ∧ ∀ j, f (r j) + v = t j

def star (a b : E → V) (H : Set E) (c d : E → F) (p : I → V) (q : I → F) :=
  ∀ (x : V) (f : Bits F), (∀ e ∈ H, incident a b x e → f (c e) = f (d e)) →
    ∃ z, (∀ e ∈ H, incident a b x e → f (c e) = z ∧ f (d e) = z) ∧
      ∀ i, p i = x → f (q i) = z

structure MapData [Fintype E] (a b : E → V) (H : Set E) (p : Fin (m+1) → V)
    (y : Fin (n+1) → V) (c d : E → F) (q : Fin (m+1) → F) (r : Fin (n+1) → F) : Prop where
  law : ∀ z s t, balanced a b H p y z s t ↔ reads c d H q r z s t
  localFaces : star a b H c d p q

def Seam (c d : E → F) (H : Set E) (q : I → F) (r : J → F) (S : Set E) :=
  ∃ f : Bits F, f ∘ q = 1 ∧ f ∘ r = 0 ∧ ∀ e ∈ H, e ∉ S → f (c e) = f (d e)

def AtlasTest : Prop :=
  ∀ {E V F : Type} [Fintype E] [Fintype V] [Fintype F] {m n : ℕ} (a b : E → V)
    (H : Set E) (p : Fin (m+1) → V) (y : Fin (n+1) → V) (c d : E → F)
    (q : Fin (m+1) → F) (r : Fin (n+1) → F),
    MapData a b H p y c d q r ↔
    Atlas (Terrace.sub a H) (Terrace.sub b H) p y (Terrace.sub c H) (Terrace.sub d H) q r

end GroupOptimization.GeneralDeltaIP.Surface
