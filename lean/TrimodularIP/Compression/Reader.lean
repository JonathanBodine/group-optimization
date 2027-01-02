import TrimodularIP.Compression.Digit
import OAI.Optimization.LinearProgramming.Lattice.QueryWire

/-!
# Decoding signed price comparisons on the wire
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



structure Reader (n : ℕ) where
  cursor : ℕ
  phase : Option Bool
  scale : ℤ
  row : Fin n → ℤ

variable {n : ℕ}

def initial (n : ℕ) : Reader n := ⟨0,none,0,0⟩

def charge (v : Fin n → ℤ) (j : ℕ) (z : ℤ) :=
  fun i ↦ if i.val = j then v i + z else v i

def consume (s : Reader n) (b : Bool) : Reader n :=
  match s.phase with
  | none => ⟨s.cursor,some false,if b then -1 else 1,s.row⟩
  | some false =>
    if b then {s with phase := some true} else ⟨s.cursor+1,none,0,s.row⟩
  | some true =>
    ⟨s.cursor,some false,s.scale+s.scale,
      if b then charge s.row s.cursor s.scale else s.row⟩

def read (n : ℕ) (x : Word) := (x.foldl consume (initial n)).row

theorem magnitude (v : Fin n → ℤ) (j : ℕ) (d : ℤ) (m : ℕ) :
    (encodeNat m).foldl consume ⟨j,some false,d,v⟩ =
      ⟨j+1,none,0,charge v j (d*m)⟩ := by
  induction m using Nat.strong_induction_on generalizing v d with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      have he : charge v j 0 = v := by ext i; simp [charge]
      rw [Nat.cast_zero,mul_zero,he]
      rfl
    have hh : m.div2 < m := by rw [Nat.div2_val]; omega
    have hb : encodeNat m = true :: m.bodd :: encodeNat m.div2 := by
      rw [encodeNat,next_digit hm]; rfl
    rw [hb]
    change (encodeNat m.div2).foldl consume
      ⟨j,some false,d+d,if m.bodd then charge v j d else v⟩ = _
    rw [ih _ hh]
    have hm' : (m.bodd.toNat : ℤ) + 2 * (m.div2 : ℤ) = m := by
      exact_mod_cast Nat.bodd_add_div2 m
    congr 1
    ext i
    by_cases he : i.val = j
    · cases hb' : m.bodd <;> simp [charge,he,hb'] at hm' ⊢ <;> linear_combination d*hm'
    cases hb' : m.bodd <;> simp [charge,he]

def signed (z : ℤ) := decide (z < 0) :: encodeNat z.natAbs

theorem read_signed (v : Fin n → ℤ) (j : ℕ) (z : ℤ) :
    (signed z).foldl consume ⟨j,none,0,v⟩ = ⟨j+1,none,0,charge v j z⟩ := by
  change (encodeNat z.natAbs).foldl consume
    ⟨j,some false,if decide (z < 0) then -1 else 1,v⟩ = _
  rw [magnitude]
  have he : (if decide (z < 0) then (-1 : ℤ) else 1) * z.natAbs = z := by
    by_cases h : z < 0
    · simp [h,abs_of_neg h]
    simp [h,abs_of_nonneg (le_of_not_gt h)]
  rw [he]

end GroupOptimization.TrimodularIP.PriceReduction
