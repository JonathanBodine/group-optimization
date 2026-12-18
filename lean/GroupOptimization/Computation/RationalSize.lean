import GroupOptimization.Statements.RationalTape
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Rat.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace GroupOptimization.RationalTape

open Turing.MultiTapeTM

theorem length_ratWord (q : ℚ) :
    (ratWord q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  simp only [ratWord, length_encPair, encBits_apply, List.length_cons, encNat_apply,
    Nat.size_eq_bits_len]
  omega

@[simp] theorem ratSize_zero : ratSize 0 = 2 := by decide
@[simp] theorem ratSize_one : ratSize 1 = 3 := by decide

private theorem num_divInt_bound (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
  by_cases ha : a = 0
  · simp [ha]
  · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) ha

private theorem mul_widths (a b : ℚ) :
    (a * b).num.natAbs.size ≤ a.num.natAbs.size + b.num.natAbs.size ∧
    (a * b).den.size ≤ a.den.size + b.den.size := by
  constructor
  · apply le_trans _ (Nat.size_mul_le _ _)
    apply Nat.size_le_size
    rw [Rat.mul_def', Rat.mkRat_eq_divInt]
    simpa only [Int.natAbs_mul] using num_divInt_bound (a.num * b.num)
      ((a.den * b.den : ℕ) : ℤ) (by exact_mod_cast Nat.mul_ne_zero a.den_nz b.den_nz)
  · exact (Nat.size_le_size (Nat.le_of_dvd (Nat.mul_pos a.pos b.pos)
      (Rat.mul_den_dvd a b))).trans (Nat.size_mul_le _ _)

theorem ratSize_mul (a b : ℚ) : ratSize (a * b) ≤ ratSize a + ratSize b := by
  have := mul_widths a b
  unfold ratSize
  omega

private theorem prod_bound_cons (x : ℚ) (xs : List ℚ) :
    ratSize (x :: xs).prod ≤ ((x :: xs).map ratSize).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simpa only [List.prod_cons, List.map_cons, List.sum_cons] using
      (ratSize_mul x (y :: ys).prod).trans (Nat.add_le_add_left (ih y) _)

theorem ratSize_div (a b : ℚ) (hb : b ≠ 0) : ratSize (a / b) ≤ ratSize a + ratSize b := by
  have swap := Rat.den_inv_of_ne_zero (inv_ne_zero hb)
  rw [inv_inv] at swap
  simpa only [div_eq_mul_inv, ratSize, ← swap, Rat.den_inv_of_ne_zero hb, Nat.add_right_comm]
    using ratSize_mul a b⁻¹

/-- Larger of the two unsigned component widths. Addition of fractions costs at most
one more than the sum of these widths, even when the denominators are coprime. -/
private def height (a : ℚ) := max a.num.natAbs.size a.den.size

private theorem height_add (a b : ℚ) : height (a + b) ≤ height a + height b + 1 := by
  have hden := (Nat.size_le_size (Nat.le_of_dvd (Nat.mul_pos a.pos b.pos)
    (Rat.add_den_dvd a b))).trans (Nat.size_mul_le _ _)
  have hnum : (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
    rw [Rat.add_def', Rat.mkRat_eq_divInt]
    apply (num_divInt_bound _ _ (by exact_mod_cast Nat.mul_ne_zero a.den_nz b.den_nz)).trans
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      Int.natAbs_add_le (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ))
  have := (Nat.size_le_size hnum).trans (Nat.size_add_le_max _ _)
  have := Nat.size_mul_le a.num.natAbs b.den
  have := Nat.size_mul_le b.num.natAbs a.den
  unfold height
  omega

private def termCost (p : ℚ × ℚ) := ratSize p.1 + ratSize p.2

private theorem sum_width_cons (p : ℚ × ℚ) (ps : List (ℚ × ℚ)) :
    height (sumProducts (p :: ps)) + 1 ≤ ((p :: ps).map termCost).sum := by
  induction ps generalizing p with
  | nil =>
    simp only [sumProducts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have := mul_widths p.1 p.2
    unfold height termCost ratSize
    omega
  | cons p' ps ih =>
    change height (p.1 * p.2 + sumProducts (p' :: ps)) + 1 ≤
      termCost p + ((p' :: ps).map termCost).sum
    have := ih p'
    have := height_add (p.1 * p.2) (sumProducts (p' :: ps))
    have := mul_widths p.1 p.2
    unfold height termCost ratSize at *
    omega

private theorem cost_sublist {xs ys : List (ℚ × ℚ)} (h : xs.Sublist ys) :
    (xs.map termCost).sum ≤ (ys.map termCost).sum := by
  induction h <;> simp_all
  omega

theorem sizeBounds : SizeBounds := by
  refine ⟨?_, ratSize_div, ?_⟩
  · intro xs
    cases xs with
    | nil => decide
    | cons x xs => exact (prod_bound_cons x xs).trans (le_max_right _ _)
  · intro terms selected hs
    cases selected with
    | nil => exact le_max_left _ _
    | cons p ps =>
      have h := (sum_width_cons p ps).trans (cost_sublist hs)
      apply le_trans _ (le_max_right _ _)
      change ratSize _ ≤ 2 * (terms.map termCost).sum
      unfold ratSize height at *
      omega

/-! Binary machines for the specified wire word. Normalization of any signed
integer quotient uses a single binary GCD and two exact magnitude divisions. -/

private def wire : ℚ ↪ Word where
  toFun := ratWord
  inj' := by
    intro a b h
    change encPair encIntBin encNat (a.num,a.den) = encPair encIntBin encNat (b.num,b.den) at h
    have hp := (encPair encIntBin encNat).injective h
    exact Rat.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

private theorem normalized_num (a b : ℤ) : (Rat.divInt a b).num =
    (b.sign * a.sign) * ((a.natAbs / Nat.gcd b.natAbs a.natAbs : ℕ) : ℤ) := by
  rw [Rat.num_divInt, Int.gcd, Int.natCast_div, ← Int.mul_ediv_assoc, mul_assoc,
    Int.sign_mul_natAbs]
  exact_mod_cast Nat.gcd_dvd_right b.natAbs a.natAbs

open ComputableInPolyTime in
private theorem normalize_machine {α : Type} {enc : α ↪ Word} {a b : α → ℤ}
    (ha : ComputableInPolyTime a enc encIntBin) (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x => Rat.divInt (a x) (b x)) enc wire := by
  have am := intBin_natAbs.comp ha
  have bm := intBin_natAbs.comp hb
  have gcd := binary_gcd' bm am
  have num := intBin_mul' (intBin_mul' (intBin_sign.comp hb) (intBin_sign.comp ha))
    (intBin_natCast.comp (binary_div' am gcd))
  have den := (intBin_isZero.comp hb).ite_decide (ComputableInPolyTime.const (1 : ℕ))
    (binary_div' bm gcd)
  apply (num.prod den).of_enc_eq
  intro x
  change encPair encIntBin encNat (_, _) = encPair encIntBin encNat (_, _)
  exact congrArg (encPair encIntBin encNat) (Prod.ext (normalized_num _ _) (Rat.den_divInt _ _))

open ComputableInPolyTime in
theorem primitiveMachines : PrimitiveMachines := by
  have data : ComputableInPolyTime (fun q : ℚ => (q.num,q.den)) wire (encPair encIntBin encNat) :=
    .of_eq (fun _ => rfl)
  have num := data.fst'
  have den := data.snd'
  have x := num.comp (fst wire wire)
  have y := num.comp (snd wire wire)
  have u := den.comp (fst wire wire)
  have v := den.comp (snd wire wire)
  have leftCross := intBin_mul' x (intBin_natCast.comp v)
  have rightCross := intBin_mul' y (intBin_natCast.comp u)
  have denom := intBin_natCast.comp (binary_mul' u v)
  have field : ∀ op : FieldOp, ComputableInPolyTime (fun p : ℚ × ℚ => op.value p.1 p.2)
      (encPair wire wire) wire := by
    intro op
    cases op with
    | add =>
      apply (normalize_machine (intBin_add' leftCross rightCross) denom).of_enc_eq
      intro p
      exact congrArg wire (by change p.1 + p.2 = _; rw [Rat.add_def', Rat.mkRat_eq_divInt]; rfl)
    | sub =>
      apply (normalize_machine (intBin_sub' leftCross rightCross) denom).of_enc_eq
      intro p
      exact congrArg wire (by change p.1 - p.2 = _; rw [Rat.sub_def', Rat.mkRat_eq_divInt]; rfl)
    | mul =>
      apply (normalize_machine (intBin_mul' x y) denom).of_enc_eq
      intro p
      exact congrArg wire (by change p.1 * p.2 = _; rw [Rat.mul_def', Rat.mkRat_eq_divInt]; rfl)
    | div =>
      apply (normalize_machine leftCross (intBin_mul' (intBin_natCast.comp u) y)).of_enc_eq
      intro p
      exact congrArg wire (Rat.div_def' p.1 p.2)
  refine ⟨wire, fun _ => rfl, field, ?_⟩
  intro t
  cases t with
  | lt =>
    apply (intBin_lt' leftCross rightCross).of_enc_eq
    intro p
    exact congrArg encBool (decide_eq_decide.mpr (Rat.lt_iff p.1 p.2))
  | le =>
    apply (intBin_le' leftCross rightCross).of_enc_eq
    intro p
    exact congrArg encBool (decide_eq_decide.mpr (Rat.le_iff p.1 p.2))
  | eq =>
    apply ((intBin_isZero.comp num).comp (field .sub)).of_enc_eq
    intro p
    apply congrArg encBool
    change decide (p.1 = p.2) = decide ((p.1 - p.2).num = 0)
    simp only [decide_eq_decide, Rat.num_eq_zero, sub_eq_zero]

end GroupOptimization.RationalTape
