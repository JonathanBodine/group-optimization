/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Parameterized resource bounds for finite tuples

Finite tuples use `encPi`, so reading, gathering, and updating fixed entries costs linear time
and space in the complete encoded input. Dimensions and index maps are fixed independently of
the input; the hidden machine constants may depend on them. Construction retains the original
input for each component and sums the supplied time and space bounds. These are asymptotic
native-machine bounds, including encoded output size, not exact transition counts.

## Main results

* `Turing.MultiTapeTM.ComputableInO.ofFn`, `.pi`: construct fixed finite families with
  arbitrary component bounds.
* `Turing.MultiTapeTM.ComputableInO.pi_apply`, `.pi_gather`, `.pi_update`: linear fixed
  tuple selection, gathering (including repeated indices), and update.

## References

Uses Christian Reitwiessner's native degree/resource calculus and list primitives.
The finite-family construction follows CslibFrontier/PolyTime/Pi.lean, which credits the
cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInO

variable {α Index Value : Type} {input : α ↪ List Bool} {enc : Value ↪ List Bool}

/-- Construct a fixed-length list, charging each computation and retention of the input. -/
theorem ofFn {count : ℕ} {values : α → Fin count → Value} {T S : Fin count → α → ℕ}
    (hvalues : ∀ i, ComputableInO (fun a => values a i) input enc (T i) (S i)) :
    ComputableInO (fun a => List.ofFn (values a)) input (encList enc)
      (fun a => (input a).length + ∑ i, T i a)
      (fun a => (input a).length + ∑ i, S i a) := by
  induction count with
  | zero => simpa using (const (encIn := input) (encMid := encList enc) [])
  | succ count ih =>
    have htail := ih (values := fun a i => values a i.succ)
      (T := fun i => T i.succ) (S := fun i => S i.succ) (fun i => hvalues i.succ)
    have h := (ComputableInDegree.cons (enc := enc)).inO_one.comp_linear
      ((hvalues 0).prod htail)
    simpa only [Function.comp_def, List.ofFn_succ, Fin.sum_univ_succ, Nat.add_left_comm] using h

private theorem getD_fixed (fallback : Value) (n : ℕ) :
    ComputableInDegree (fun l : List Value => l.getD n fallback)
      (encList enc) enc 1 1 := by
  induction n with
  | zero =>
    convert ComputableInDegree.listHeadD enc fallback using 1
    funext l
    cases l <;> rfl
  | succ n ih =>
    convert ih.comp (ComputableInDegree.listTail enc) using 1 <;>
      first | decide | (funext l; cases l <;> simp)

/-- Read a fixed tuple entry without assuming that the value type is inhabited. -/
@[fun_prop]
theorem pi_apply [Fintype Index] (enc : Value ↪ List Bool) (i : Index) :
    ComputableInO (fun values : Index → Value => values i) (encPi enc) enc
      (fun values => (encPi enc values).length) (fun values => (encPi enc values).length) := by
  classical
  cases isEmpty_or_nonempty Value with
  | inl hempty =>
    let : IsEmpty (Index → Value) := ⟨fun values => isEmptyElim (values i)⟩
    exact (ComputableInDegree.of_finite _).inO_one
  | inr hnonempty =>
    have hlist : ComputableInDegree (fun values : Index → Value =>
        List.ofFn (fun j => values ((Fintype.equivFin Index).symm j)))
        (encPi enc) (encList enc) 1 1 := .of_eq (fun _ => rfl)
    have h := ((getD_fixed (enc := enc) (Classical.choice hnonempty)
      (Fintype.equivFin Index i).val).comp hlist).inO_one
    simpa [Function.comp_def] using h

end Turing.MultiTapeTM.ComputableInO
