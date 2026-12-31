import GeneralDeltaChallenges.TrackNetDetour

/-! # Shortcutting repeated visits to an intermediate list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def stepRole (L : Plan A K n) (U : Set K) (D : Set (Node K C n)) (x y : C) :
    Bool ⊕ K → C → Prop
  | .inl false, c => c = x
  | .inl true, c => c = y
  | .inr a, c => a ∈ U ∧ contacts L a c ∧ Sum.inr c ∈ D ∧ point a (L.gap a c) ∈ D

def Steps : Prop :=
  ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
    (D : Set (Node K C n)) (x y : C),
    connects (net L U) D (.inr x) (.inr y) →
    Relation.ReflTransGen (touch (stepRole L U D x y)) (.inl false) (.inl true)

def traceAt (L : Plan A K n) (U : Set K) (D : Set (Node K C n)) (a : K) (c : C) :=
  a ∈ U ∧ point a (L.gap a c) ∈ D

structure Route (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n))
    (p : Fin (m+2) → K) (q : Fin (m+1) → C) : Prop where
  first : p 0 = a
  loop : simple p
  columns : Injective q
  inside : ∀ j, Sum.inr (q j) ∈ D
  visit : ∀ j, q j ∈ shared L (p j.castSucc) (p j.succ)
  low : (L.gap a (q 0)).val < i
  high : i ≤ (L.gap a (q (Fin.last m))).val
  used : ∀ j : Fin m, traceAt L U D (p j.succ.castSucc) (q j.castSucc) ∧
    traceAt L U D (p j.succ.castSucc) (q j.succ)

def Decode : Prop :=
  ∀ {R C S T K : Type} {n m : ℕ} {A : Chart R C S T} (L : Plan A K n) (U : Set K)
    (a : K) (i : ℕ) (D : Set (Node K C n)) (x y : C),
    a ∉ U → Detour L U a i D x y →
    ∀ (p : Fin (m+2) → Bool ⊕ K) (q : Fin (m+1) → C),
    p 0 = .inl false → p (Fin.last (m+1)) = .inl true →
    straight (stepRole L U D x y) p q →
    Route L U a i D (Sum.elim (fun _ ↦ a) id ∘ p) q

def owned (L : Plan A K n) (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n))
    (p : Fin (m+2) → K) (q : Fin (m+1) → C) :=
  (∃ F ⊆ D, cluster (net L U) F ∧ Route L U a i F p q) ∧
    point a (L.gap a (q 0)) ∈ D ∧ point a (L.gap a (q (Fin.last m))) ∈ D

def ChooseRoute : Prop :=
  ∀ {R C S T K : Type} [Fintype K] {n : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (U : Set K) (a : K) (i : ℕ) (D : Set (Node K C n)),
    a ∉ U → around L U a i D →
    ∃ m < Fintype.card K, ∃ (p : Fin (m+2) → K) (q : Fin (m+1) → C), owned L U a i D p q

end GroupOptimization.GeneralDeltaIP.TrackNet
