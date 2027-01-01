import GeneralDeltaChallenges.AstraHostFamily

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Lemma 11.2. Splitting every large ungrounded list

The input and output are encoded in blocks. The matrices defined
here are the corresponding full systems. The old vertex set is
shared. The new vertices of different replacements are disjoint.
The inclusion uses the first B.n columns of each family and the
new columns are precisely the columns outside its range. -/

open Polyhedra

variable {v t : ℕ} {p n : Fin t → ℕ}

abbrev Labels (n : Fin t → ℕ) := Σ i, Fin (n i)

def diagonalBlocks (M : ∀ i, Mat ℤ (p i) (n i)) : Matrix (Labels p) (Labels n) ℤ :=
  fun a b ↦ if h : a.1 = b.1 then M a.1 a.2 (Fin.cast (congrArg n h.symm) b.2) else 0

def sharedRows (P : ∀ i, Mat ℤ v (n i)) : Matrix (Fin v) (Labels n) ℤ :=
  fun i j ↦ P j.1 i j.2

def rationalRows {R E : Type} (A : Matrix R E ℤ) :=
  Submodule.span ℚ (Set.range (overQ A).row)

structure System where
  v : ℕ
  t : ℕ
  m : Fin t → ℕ
  B : ∀ i, Block v (m i)

namespace System

variable (S : System)

abbrev E := Labels (fun i ↦ (S.B i).n)
abbrev Replacements := Fin S.t → Family S.v

def input := Value.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx S.v)
    (.vec S.t fun i ↦ (S.B i).code))

def original := (diagonalBlocks (fun i ↦ (S.B i).M)).fromRows
  (sharedRows (fun i ↦ (S.B i).P))

variable (F : S.Replacements)

abbrev cols := Labels (fun i ↦ (F i).e)

def result := (diagonalBlocks (fun i ↦ (F i).M)).fromRows
  ((diagonalBlocks (fun i ↦ (F i).Q)).fromRows (sharedRows (fun i ↦ (F i).P)))

def extend (x : S.E → ℚ) : S.cols F → ℚ :=
  fun j ↦ Family.zeroExtend (F j.1).e (fun l : Fin (S.B j.1).n ↦ x ⟨j.1,l⟩) j.2

def incl (h : ∀ i, (S.B i).n ≤ (F i).e) : S.E → S.cols F :=
  fun j ↦ ⟨j.1,j.2.castLE (h j.1)⟩

def restrict (h : ∀ i, (S.B i).n ≤ (F i).e) : (S.cols F → ℚ) →ₗ[ℚ] (S.E → ℚ) where
  toFun x := x ∘ S.incl F h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Correct : Prop where
  valid : ∀ i, (F i).Valid (S.B i)
  transfers : ∀ i, (F i).Transfers (S.B i)
  injection : Function.Injective (S.incl F (fun i ↦ (valid i).extendsCols))
  extension : ∀ x, S.restrict F (fun i ↦ (valid i).extendsCols) (S.extend F x) = x ∧
    ∀ j ∉ Set.range (S.incl F (fun i ↦ (valid i).extendsCols)), S.extend F x j = 0
  kernel : ∀ x, overQ S.original *ᵥ x = 0 ↔ overQ (S.result F) *ᵥ S.extend F x = 0
  rows : rationalRows S.original =
    (rationalRows (S.result F)).map (S.restrict F (fun i ↦ (valid i).extendsCols))
  minors : Cap.rho (rationalRows S.original) =
    Cap.rho ((rationalRows (S.result F)).map (S.restrict F (fun i ↦ (valid i).extendsCols)))

end System

def Split : Prop :=
  BitRun System.input fun S y ↦ ∃ F : S.Replacements,
    S.Correct F ∧ y = .vec S.t (fun i ↦ (F i).code)

end GroupOptimization.GeneralDeltaIP.Astra.Host
