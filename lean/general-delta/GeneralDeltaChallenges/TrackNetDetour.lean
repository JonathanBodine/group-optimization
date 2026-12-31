import GeneralDeltaChallenges.TrackNetPacking

/-! # Removing the end tracks from a path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def Truncate : Prop :=
  ∀ {V : Type} (G : V → V → Prop) (D X Y : Set V), Disjoint X Y → joins G D X Y →
    ∃ x ∈ X ∩ D, ∃ y ∈ Y ∩ D, G x y ∨
      ∃ u v, G x u ∧ G v y ∧ connects G (D \ (X ∪ Y)) u v

def cluster (G : V → V → Prop) (D : Set V) :=
  ∀ x ∈ D, ∀ y ∈ D, connects G D x y

def Isolate : Prop :=
  ∀ {V : Type} (G : V → V → Prop) (D : Set V) (x y : V),
    (∀ u v, G u v → G v u) → connects G D x y →
    ∃ F ⊆ D, x ∈ F ∧ y ∈ F ∧ cluster G F

structure Detour (L : Plan A K n) (U : Set K) (a : K) (i : ℕ)
    (D : Set (Node K C n)) (x y : C) : Prop where
  enter : contacts L a x
  leave : contacts L a y
  low : (L.gap a x).val < i
  high : i ≤ (L.gap a y).val
  first : Sum.inr x ∈ D
  last : Sum.inr y ∈ D
  tied : cluster (net L U) D

def around (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n)) :=
  ∃ x y, ∃ F ⊆ D, Detour L U a i F x y ∧
    point a (L.gap a x) ∈ D ∧ point a (L.gap a y) ∈ D

def RemoveTrack : Prop :=
  ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
    (a : K) (i : ℕ) (D : Set (Node K C n)), a ∉ U →
    joins (net L (insert a U)) D (early (point a) i) (late (point a) i) →
    (∃ v : Fin (n+1), v.val = i ∧ point a v ∈ D) ∨ (∃ F ⊆ D, around L U a i F)

def detours (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : I → Set (Node K C n)) :=
  Pairwise (fun r s ↦ Disjoint (D r) (D s)) ∧ ∀ u, around L U a i (D u)

def OmitDirect : Prop :=
  ∀ {R C S T K : Type} {n b : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
    (a : K) (i : ℕ), a ∉ U →
    (∀ {k : ℕ} (D : Fin k → Set (Node K C n)), detours L U a i D → k ≤ b) →
    capacity (net L (insert a U)) (early (point a) i) (late (point a) i) (b+1)

end GroupOptimization.GeneralDeltaIP.TrackNet
