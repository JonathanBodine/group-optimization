import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.ProjectionCode

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

universe v
variable {Ω : Type v} {E : Env Ω} {r k h : Ω → ℕ}
  {M : ∀ i, Mat ℤ (r i) (k i)} {N : ∀ i, Mat ℤ (k i) (h i)}
  {X : ∀ i, Mat ℤ (k i) (k i)} {B : ∀ i, Vec ℤ (r i)}
  {V : ∀ i, Fin (r i) → Fractions (k i)} {W : ∀ i, Fractions (k i)}
  {C : ∀ i, Fractions (r i)} {L U : ∀ i, Vec (Option ℤ) (k i)}

def status : Value → Value
  | .pair z _ => z
  | z => z

def message (c : Fractions n) (z : Value) :=
  Value.pair (status z) (.fractions (witness c z))

theorem primal {x y z : Value} {t : Bool}
    (h : LPReply A (intVec ℚ b) w.val z) (e : z = package true t (.pair x y)) :
    x = .fractions (decode n x) := by
  rcases h with ⟨_,rfl,_⟩|⟨_,d,rfl,_⟩|⟨_,_,rfl,_⟩
  · cases e
  all_goals rw [← (Value.pair.inj (Value.pair.inj e).2).1,decode_exact]

theorem messageCode {z : Ω → Value} (hm : SP E (fun i ↦ .idx (h i))) (hz : SP E z)
    (hw : SP E (fun i ↦ .fractions (W i)))
    (ok : ∀ i, LPReply (M i) (intVec ℚ (B i)) (opposite (W i)).val (z i)) :
    SP E (fun i ↦ message (W i) (submit (h i) (k i) (z i))) := by
  have out := submitProgram (M := M) (b := B) (w := fun i ↦ opposite (W i)) hm hz ok
  choose a t x y e using fun i ↦ shape (ok i)
  rw [funext e] at hz
  apply hz.fst.fst.holds.branchOn
  · intro D l
    exact (out.pull l).congr fun i ↦ by
      have f := primal (w := opposite (W i.1)) (x := x i.1) (y := y i.1) (t := t i.1)
        (ok i.1) (by rw [e,i.2];rfl)
      have hx : x i.1 ≠ .bit false := by rw [f]; intro h; cases h
      rw [e,i.2];cases t i.1 <;> simp only [submit,ite_true,Bool.false_eq_true,ite_false,
        message,status,witness,ite_eq_right hx] <;> exact congrArg _ f
  intro D l
  exact (((Run.zero D).both (Run.no D)).both (hw.pull l)).congr fun i ↦ by
    rw [e,Bool.eq_false_iff.mpr i.2]
    simp [message,submit,status,witness]

theorem raw (ok : LPCorrect s) (prog : LPProgram.{v} s) (hm : SP E (fun i ↦ .idx (h i)))
    (ha : SP E (fun i ↦ .integerMatrix (M i))) (hb : SP E (fun i ↦ .integerVector (B i)))
    (hw : SP E (fun i ↦ .fractions (W i))) :
    SP E (fun i ↦ message (W i) (reply s (M i) (B i) (W i) (h i))) := by
  have v : SP E (fun i ↦ .fractions (whole (B i))) := by
    refine hb.both (hb.len.vector fun F _ _ ↦ ?_)
    exact (Run.oneQ F).congr fun _ ↦ by simp [whole]
  have t : SP E (fun i ↦ .fractions (opposite (W i))) :=
    (negProgram (b := fun i ↦ (W i).num) hw.fst).both hw.snd
  exact messageCode (M := M) (B := B) hm (resultProgram prog ha v t) hw
    fun i ↦ by simpa only [whole_val] using correct ok (M i) (whole (B i)) (opposite (W i))

end GroupOptimization.GroupConstrainedIP.Intervals
