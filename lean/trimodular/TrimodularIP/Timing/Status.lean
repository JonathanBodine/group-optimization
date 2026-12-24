import TrimodularIP.Timing.Compression
import TrimodularIP.Timing.Prepare

/-!
Case analysis on the encoded proximity reply, including LP unboundedness.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {M : Mat ℤ m n} {b : Vec ℤ m} {w : Vec ℤ n} {x : Value}

def status : Value → ℕ
  | .pair (.pair (.idx a) _) _ => a
  | _ => 0

def payload (y z : Value) : Option (Vec ℤ n) → Value
  | none => y
  | some d => .pair y (.pair z (.integerVector d))

def workCost (w : Vec ℤ n) (d : Option (Vec ℤ n)) := if d.isSome then 0 else w

def activeReply (y z : Value) (d : Option (Vec ℤ n)) (v : Fractions n) :=
  Value.pair (.pair (.idx (if d.isSome then 2 else 1)) (payload y z d)) (.fractions v)

theorem hasStatus (h : Prepared M b w x) :
    ∃ y z, x = .pair (.pair (.idx (status x)) y) z := by
  cases h <;> exact ⟨_,_,rfl⟩

theorem stopped (h : Prepared M b w x) (he : status x = 0) : ∀ q, ¬ M *ᵥ q ≤ b := by
  cases h with
  | infeasible h => exact h
  | optimal | unbounded => cases he

theorem active (h : Prepared M b w x) (he : status x ≠ 0) :
    ∃ (y z : Value) (d : Option (Vec ℤ n)) (v : Fractions n),
      x = activeReply y z d v ∧ Proximity M b (workCost w d) v.val ∧
        ∀ a, d = some a → M *ᵥ a ≤ 0 ∧ 0 < w ⬝ᵥ a := by
  cases h with
  | infeasible => exact (he rfl).elim
  | optimal u v hv => exact ⟨.fractions u,.bit false,none,v,rfl,hv,by simp⟩
  | unbounded u y v a hv hd hw =>
    exact ⟨.fractions u,.fractions y,some a,v,rfl,hv,by simpa using And.intro hd hw⟩

theorem restore_correct {I : TrimodularIP.Instance} {U : Mat ℤ I.n I.n}
    {d a : Option (Vec ℤ I.n)} (hu : IsUnit U.det)
    (hd : ∀ x, d = some x → (I.A * U) *ᵥ x ≤ 0 ∧ 0 < transformed U I.c ⬝ᵥ x)
    (ha : Best (I.A * U) I.b (workCost (transformed U I.c) d) a) :
    I.MinCorrect (restore U a d) := by
  cases a with
  | none => exact lift_empty hu ha
  | some a =>
    cases d with
    | none => exact lift_optimum hu ha
    | some d => exact lift_unbounded ha.1 (hd _ rfl).1 (hd _ rfl).2

section
variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {w : ∀ u, Vec ℤ (n u)}
    {d : ∀ u, Option (Vec ℤ (n u))} {v : ∀ u, Fractions (n u)} {y z : Ω → Value}

theorem activeCode (hx : SP E (fun i ↦ activeReply (y i) (z i) (d i) (v i)))
    (hw : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .pair (vectorReply (d i)) (.integerVector (workCost (w i) (d i)))) := by
  have hd : SP E (fun i ↦ .bit (d i).isSome) :=
    (hx.fst.fst.eq (Run.const E 2)).congr fun i ↦ by cases d i <;> rfl
  let stub := Value.pair (.bit false) (.pair (.bit false) (.bit false))
  have he : SP E (fun _ ↦ stub) :=
    (Run.no E).both ((Run.no E).both (Run.no E))
  have hp : SP E (fun i ↦ .pair (if (d i).isSome then y i else .bit false)
      (.pair (if (d i).isSome then z i else .bit false)
        ((d i).elim (.bit false) (fun x ↦ .integerVector x)))) :=
    (hd.holds.ite hx.fst.snd he).congr fun i ↦ by cases d i <;> rfl
  have hq := hd.holds.ite hw.len.zeroHeights hw
  refine ((hd.both hp.snd.snd).both hq).congr fun i ↦ ?_
  cases d i <;> rfl

end

end GroupOptimization.TrimodularIP.Short.Translation
