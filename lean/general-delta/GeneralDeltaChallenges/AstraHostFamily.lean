import GeneralDeltaChallenges.AstraHostConfig

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # An output block family replacing a given ungrounded block

The matrices M, P and Q use the same column indices. All rows of M
are private. The two index arrays row and owner specify the individual
diagonal blocks, allowing empty fibers. The P rows index old vertices.
The Q rows are additional vertices private to this family, possibly
including isolated vertices. Each list is a subset of the signed
columns of D. No list contains a zero terminal. -/

open Polyhedra

variable {v m : ℕ}

structure Family (v : ℕ) where
  e : ℕ
  p : ℕ
  z : ℕ
  t : ℕ
  w : ℕ
  M : Mat ℤ p e
  P : Mat ℤ v e
  Q : Mat ℤ z e
  owner : Fin e → Fin t
  row : Fin p → Fin t
  D : Mat ℤ (v+z) w
  list : Fin t → Finset (Fin w)

namespace Family

variable (F : Family v)

def code := Value.pair (.idx F.e) (.pair (.idx F.w)
  (.pair (tab F.M) (.pair (tab F.P) (.pair (tab F.Q) (.pair (numbers F.owner)
    (.pair (numbers F.row) (.pair (tab F.D) (.vec F.t fun u ↦ .mask (F.list u)))))))))

def unchanged (B : Block v m) : Family v where
  e := B.n
  p := B.p
  z := 0
  t := 1
  w := m
  M := B.M
  P := B.P
  Q := 0
  owner := fun _ ↦ 0
  row := fun _ ↦ 0
  D := rjoin B.D 0
  list := fun _ ↦ Finset.univ

def coupling := rjoin F.P F.Q

structure Valid (B : Block v m) : Prop where
  extendsCols : B.n ≤ F.e
  small : m ≤ 3 → F = unchanged B
  tu : F.M.IsTotallyUnimodular
  localRows : ∀ i j, F.row i ≠ F.owner j → F.M i j = 0
  lists : ∀ u, (F.list u).card ≤ 3
  signs : Signed F.D
  terminals : ∀ j, (∃ k, F.D.col j = Fin.append (B.D.col k) (0 : Fin F.z → ℤ)) ∨
    ∃ k, F.D.col j = Fin.append (0 : Fin v → ℤ) (Pi.single (k : Fin F.z) 1)
  exports : ∀ x, Circuits.Circuit (Circuits.null F.M) x → ∀ j, x j ≠ 0 →
    F.coupling *ᵥ x = 0 ∨ ∃ a ∈ F.list (F.owner j), ∃ b ∈ F.list (F.owner j),
      F.coupling *ᵥ x = F.D.col a - F.D.col b

def zeroExtend (e : ℕ) {n : ℕ} (x : Fin n → ℚ) : Fin e → ℚ :=
  fun i ↦ if h : i.val < n then x ⟨_,h⟩ else 0

def Transfers (B : Block v m) :=
  ∀ x : Fin B.n → ℚ,
    (overQ F.M *ᵥ zeroExtend F.e x = 0 ∧ overQ F.Q *ᵥ zeroExtend F.e x = 0 ↔
      overQ B.M *ᵥ x = 0) ∧
    (overQ B.M *ᵥ x = 0 → overQ F.P *ᵥ zeroExtend F.e x = overQ B.P *ᵥ x)

end Family

end GroupOptimization.GeneralDeltaIP.Astra.Host
