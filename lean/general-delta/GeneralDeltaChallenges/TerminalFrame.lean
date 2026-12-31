import GeneralDeltaChallenges.TerminalLayout

/-! # A signed stack with explicit terminal signs and a packing certificate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n t q f : ℕ}

structure Frame (n : ℕ) where
  f : ℕ
  t : ℕ
  M : Matrix (Fin f) (Fin n) ℤ
  P : Matrix (Fin t) (Fin n) ℤ
  S : Shore.Family n
  sites : Fin n → Finset (Fin t)
  neg : Fin n → Finset (Fin t)

namespace Frame

variable (F : Frame n)

def signs (i : Fin n) (v : Fin F.t) : ℤ := if v ∈ F.neg i then -1 else 1

def site (i : Fin n) (v : Fin F.t) (j : Fin F.t) : ℤ := if j = v then F.signs i v else 0

def terminals (i : Fin n) : Set (Fin F.t → ℤ) := insert 0 (F.site i '' (F.sites i : Set (Fin F.t)))

def balanced (V : Finset (Fin F.t)) :=
  ∃ η, Signs η ∧ ∀ i, ∀ v ∈ V, ∀ w ∈ V, v ∈ F.sites i → w ∈ F.sites i →
    η v * F.signs i v = η w * F.signs i w

def packing (q : ℕ) :=
  ∀ {m : ℕ} (V : Fin m → Finset (Fin F.t)), Pairwise (fun i j ↦ Disjoint (V i) (V j)) →
    (∀ i, ¬ F.balanced (V i)) → m ≤ q

def space := Cap.rowSpace F.M ⊔ Cap.rowSpace F.P

def encode := Value.pair (Shore.masks F.S)
  (.pair (.vec n fun i ↦ .pair (.mask (F.sites i)) (.mask (F.neg i)))
    (.pair (.integerMatrix F.M) (.integerMatrix F.P)))

structure Valid (q : ℕ) : Prop where
  partition : Partition F.S
  privateRows : ∀ r, ∃ i, ∀ j ∉ F.S i, F.M r j = 0
  tu : F.M.IsTotallyUnimodular
  independent : LinearIndependent ℚ ((overQ F.P).fromRows (overQ F.M)).row
  arity : ∀ i, (F.sites i).card ≤ 3
  height : ∀ i, localRank F.P (F.S i) ≤ 2
  exports : ∀ i z, Circuit (null F.M) z → (∀ j ∉ F.S i, z j = 0) →
    ∃ x ∈ F.terminals i, ∃ y ∈ F.terminals i, F.P *ᵥ z = x - y
  bound : F.packing q

end Frame

def make (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
    (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t) : Frame n :=
  ⟨f,t,M,P,S,fun i ↦ active (B i),fun i ↦ univ.filter (negative (B i))⟩

def Describe : Prop :=
  ∀ {n f t q : ℕ} (S : Shore.Family n) (M : Matrix (Fin f) (Fin n) ℤ)
    (P : Matrix (Fin t) (Fin n) ℤ) (B : Fin n → Trio t), Partition S → Layout S M P B →
    LinearIndependent ℚ ((overQ P).fromRows (overQ M)).row →
    bounded B q → (make S M P B).Valid q

end GroupOptimization.GeneralDeltaIP.Terminals
