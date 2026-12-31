import GeneralDeltaChallenges.RegularCompress
import GeneralDeltaChallenges.RegularRelation

/-! # Computing a compressed presentation and its expansion relation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset GroupSFM GroupSFM.Machine BinaryCode Binary
open scoped Classical

variable {n p k : ℕ}

namespace RelationMatrix

def pairMaps (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2))
    (g : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (p+k) → ZMod 2) where
  toFun x := Fin.append (f x) (g x)
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' a x := by
    funext i
    cases i using Fin.addCases <;> simp

def transform (A : Mat n) (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2)) : Mat p :=
  table (Matrix.of fun i ↦ f (A i))

def domainRows (A : Mat n) (S : Finset (Fin n)) : Mat n :=
  combine (up A S) (up 1 Sᶜ)

end RelationMatrix

open RelationMatrix

def forward (A : Mat n) (S : Finset (Fin n)) (F : Box n p) : Mat (Sᶜ.card+p) :=
  transform A (send S F)

def graphLink (A : Mat n) (S : Finset (Fin n)) (F : Box n p) : Mat (n+(Sᶜ.card+p)) :=
  transform (domainRows A S) (pairMaps LinearMap.id (send S F))

def extended (A : Mat n) (S : Finset (Fin n)) (F : Box n p) : Mat (n+p) :=
  transform A (pairMaps (keepOn S) (signal S F))

def Forward : Prop :=
  ∀ {n p : ℕ} (A : Mat n) (S : Finset (Fin n)) (F : Box n p),
    space (forward A S F) = (space A).map (send S F)

def GraphLink : Prop :=
  ∀ {n p : ℕ} (A : Mat n) (S : Finset (Fin n)) (F : Box n p)
    (x : Fin n → ZMod 2) (y : Fin (Sᶜ.card + p) → ZMod 2),
    link (graphLink A S F) x y ↔ x ∈ allowedWords (space A) S ∧ send S F x = y

def Extended : Prop :=
  ∀ {n p : ℕ} (A : Mat n) (S : Finset (Fin n)) (F : Box n p),
    Regular (space (extended A S F)) ↔ Regular ((space A).map (marking S (portsMap S F)))

def ForwardCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {A : ∀ i, Mat (n i)}
    {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)},
    SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
    SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (F i)) →
    SP E (fun i ↦ matrix (forward (A i) (S i) (F i)))

def GraphLinkCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {A : ∀ i, Mat (n i)}
    {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)},
    SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
    SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (F i)) →
    SP E (fun i ↦ matrix (graphLink (A i) (S i) (F i)))

def ExtendedCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {A : ∀ i, Mat (n i)}
    {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)},
    SP E (fun i ↦ SignTable.source (A i)) → SP E (fun i ↦ .mask (S i)) →
    SP E (fun i ↦ .idx (p i)) → SP E (fun i ↦ matrix (F i)) →
    SP E (fun i ↦ matrix (extended (A i) (S i) (F i)))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
