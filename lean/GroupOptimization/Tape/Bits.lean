import GroupOptimization.Tape.Tables
import GroupOptimization.Minimization.Pricing
import GroupOptimization.Statements.TreePaths

/-!
# Dimension headers and framed binary words

Input dimensions are unary indices. Repeated binary increment computes
the dimension headers of the existing TreePaths machine. Framing is the
prefix convention of cslib-frontier.
-/

namespace GroupOptimization.GroupSFM.Machine

open Turing.MultiTapeTM

namespace Tape

abbrev bits := Value.list Value.bit

theorem bits_words (xs : List Bool) :
    (bits xs).words = xs.length + xs.length + 1 := by simp [bits, Value.list, Value.words]

theorem bits_width (xs : List Bool) :
    (bits xs).width = 0 := by simp [bits, Value.list, Value.width]

theorem incr_le (xs : List Bool) : (NatSucc.incr true xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih => cases b <;> simp [NatSucc.incr, ih]

end Tape

namespace Run

open Tape

variable {Ω : Type*} {E : Env Ω} {x : Ω → List Bool} {n : Ω → ℕ}

theorem bitIncrement (h : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ bits (NatSucc.incr true (x u))) := by
  let g := fun (_ : Ω) xs ↦ Value.pair (bits xs) (bits (NatSucc.incr true xs))
  have ht := h.len.idx_time
  suffices hs : SP E (fun u ↦ g u (x u)) from hs.snd
  refine h.scan (g := g) ((fixedBits E []).both (fixedBits E [true])) ⟨?_, ?_⟩ ?_
  · refine ((((Small.const 4).mul ht).add (.const 5)).pull Sigma.fst).mono fun i ↦ ?_
    have hs := incr_le ((x i.1).drop ((x i.1).length - i.2.val))
    simp only [g, Value.words, bits_words, List.length_drop] at hs ⊢
    omega
  · simp only [g, Value.width, bits_width, max_self]
    exact .const 0
  · intro D _ b xs hb hs
    have hv := hb.holds.ite (hs.snd.cons (no D)) (hs.fst.cons (yes D))
    exact (hs.fst.cons hb).both (hv.congr fun i ↦ by cases b i <;> rfl)

theorem bitHeader (h : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ bits (encNat (n u))) := by
  refine h.fold (s := fun _ i ↦ bits i.bits) (fixedBits E []) ⟨?_, ?_⟩ ?_
  · refine ((((Small.const 2).mul h.idx_time).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    rw [bits_words, Nat.size_eq_bits_len]
    have h₁ : i.2.val.size ≤ i.2.val := Nat.size_le.mpr Nat.lt_two_pow_self
    have h₂ := i.2.isLt
    omega
  · simp only [bits_width]
    exact .const 0
  · intro D _ _ hs
    exact hs.bitIncrement.congr fun _ ↦ by rw [NatSucc.bits_succ]

theorem bitFrame (h : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ bits (frame (x u))) := by
  refine h.scan (g := fun _ xs ↦ bits (frame xs)) (fixedBits E [false]) ⟨?_, ?_⟩ ?_
  · refine ((((Small.const 4).mul h.len.idx_time).add (.const 3)).pull Sigma.fst).mono
      fun i ↦ ?_
    simp only [bits_words, length_frame, List.length_drop]
    omega
  · simp only [bits_width]
    exact .const 0
  · intro D _ b xs hb hs
    exact (hs.cons hb).cons (yes D)

end Run
end GroupOptimization.GroupSFM.Machine
