import GroupOptimization.Tape.Frames
import GroupOptimization.Minimization.Selection

/-!
# Decoding integral entries of the rational output

For a signed integer only the framed numerator matters. The code reads
its magnitude in a rational register, never a unary index. The width
of every intermediate suffix value is bounded by the original string
length plus two. Any binary output, valid or otherwise, decodes to a
list of integers.
-/

namespace GroupOptimization.GroupSFM.Machine

open Turing.MultiTapeTM

namespace Tape

def magnitude (x : List Bool) : ℕ := x.foldr Nat.bit 0

theorem magnitude_width (x : List Bool) :
    RationalTape.ratSize (magnitude x : ℚ) ≤ x.length + 2 := by
  have h : magnitude x < 2 ^ x.length := by
    induction x with
    | nil => exact Nat.zero_lt_one
    | cons b x ih => exact Nat.bit_lt_two_pow_succ_iff.mpr ih
  have h₁ := Nat.size_le.mpr h
  have h₂ : (1 : ℕ).size = 1 := by decide
  simp only [RationalTape.ratSize, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  omega

def signed (x : List Bool) : ℤ :=
  if x.headD false then -(magnitude x.tail : ℤ) else (magnitude x.tail : ℤ)

def numerator (x : List Bool) := signed ((fields x).headD [])

def integers (x : List Bool) := (fields x).tail.map numerator

theorem numerator_word (q : ℚ) : numerator (RationalTape.ratWord q) = q.num := by
  simp only [numerator, RationalTape.ratWord, encPair_apply, fields_frame, encBits_apply, encNat_apply,
    List.headD_cons, signed, List.tail_cons, magnitude, Nat.foldr_bit_bits, decide_eq_true_eq]
  split <;> omega

theorem integers_output (o : TreePaths.Output) :
    integers (TreePaths.outputBits o) = o.2.map Rat.num := by
  simp only [integers, TreePaths.outputBits, encPair_apply, fields_frame, fields_list,
    List.tail_cons, List.map_map, Function.comp_def, numerator_word]

end Tape

namespace Run

open Tape

variable {Ω : Type*} {E : Env Ω} {x : Ω → List Bool}

theorem bitMagnitude (hx : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ .rat (magnitude (x u) : ℚ)) := by
  refine hx.scan (g := fun _ t ↦ .rat (magnitude t : ℚ)) ?_ ⟨?_, ?_⟩ ?_
  · exact (zeroQ _).congr fun _ ↦ by simp [magnitude]
  · exact .const 1
  · refine (((hx.len.idx_time.add (.const 2)).pull Sigma.fst).restrict
      (fun _ _ _ ↦ trivial)).mono fun i ↦ (magnitude_width _).trans ?_
    rw [List.length_drop]
    omega
  · intro D _ b xs hb hs
    have hv := hs.addQ hs
    refine (hb.holds.ite (hv.addQ (oneQ D)) hv).congr fun i ↦ ?_
    cases b i <;> simp [magnitude, two_mul]

theorem signedBits (hx : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ .rat (signed (x u) : ℚ)) := by
  have hn := hx.listTail.bitMagnitude
  refine ((hx.listHead (no E)).holds.ite (hn.negQ) hn).congr fun u ↦ ?_
  simp only [signed]
  split <;> simp

theorem outputIntegers (hx : SP E (fun u ↦ bits (x u))) :
    SP E (fun u ↦ .list (fun z : ℤ ↦ .rat z) (integers (x u))) := by
  refine hx.bitFields.listTail.listMap (B := fun _ ↦ ℤ) (f := fun _ ↦ numerator)
    (d := fun _ z ↦ .rat z) fun D _ h ↦ ?_
  exact (h.bitFields.listHead (fixedBits D [])).signedBits

end Run
end GroupOptimization.GroupSFM.Machine
