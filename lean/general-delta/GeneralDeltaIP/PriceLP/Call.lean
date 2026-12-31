import GeneralDeltaIP.PriceLP.Encoding
import GroupOptimization.GroupConstrainedIP.Lemmas.LinearProgrammingAndFiniteIntervals

/-! # Calling Paper II Claim E.B on a nonempty list of cuts

The feasibility bit controls the branch. A Farkas certificate rules
out every rational price. Only the positive branch reads a point and
clears its denominators.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.PriceLP

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

structure Request where
  q : ℕ
  r : ℕ
  B : ℕ
  A : Mat ℤ q r
  b : Vec ℤ q
  small : ∀ i j, (A i j).natAbs.size ≤ B

namespace Request

def size (I : Request) := I.q + I.r + I.B
def src (I : Request) := priceInput I.B I.A I.b
def accept (I : Request) := priceReply I.A I.b

theorem decode (I : Request) (hne : I.q ≠ 0) {out : Value}
    (h : FeasibilityReply I.A (rhs I.b).val out) :
    ∃ (tag : Bool) (payload : Value), out = .pair (.bit tag) payload ∧
      (tag = true → ∃ v : Fractions I.r,
        payload = .fractions v ∧ overQ I.A *ᵥ v.val ≤ intVec ℚ I.b) ∧
      (tag ≠ true → ¬ ∃ x, overQ I.A *ᵥ x ≤ intVec ℚ I.b) := by
  rw [rhs_val] at h
  rcases h with ⟨y, hy, hf⟩ | ⟨v, hv, _, hp, _⟩
  · exact ⟨false, _, hy, by simp, fun _ => noPoint hf⟩
  · simp only [hne, ite_false] at hv
    exact ⟨true, _, hv, fun _ => ⟨v, rfl, hp⟩, by simp⟩

variable {Ω : Type} {E : Env Ω} {I : Ω → Request}

theorem call (arg : Act E (fun i => (I i).src)) (hne : ∀ i, (I i).q ≠ 0) :
    Computes E (fun i => (I i).accept) := by
  have u : Act E (fun _ => Seed.seed true) := arg.fst
  have dim := ((indexBound arg.snd.snd.snd.len).add (indexBound arg.snd.fst.snd)).add
    (indexBound arg.snd.fst.fst)
  have input := arg.snd.fst.pair (arg.snd.snd.fst.pair (rhsAct u arg.snd.snd.snd))
  obtain ⟨code, d, e, run⟩ := feasibilityAndRecovery.1
  obtain ⟨out, ho, ok⟩ := subroutine input dim fun i =>
    run _ _ _ (I i).A (rhs (I i).b) (I i).small
  choose tag payload he yes no using fun i => decode (I i) (hne i) (ok i)
  have data := actCongr ho he
  let C := fun i => tag i = true
  have test : Act E (fun i => .bit (decide (C i))) :=
    actCongr data.fst fun i => by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · choose v hv hp using fun i : {i // C i} => yes i.val i.property
    have point := actCongr (actOn data.snd C) hv
    have enc := priceAct (v := v) (actOn u C) point
    have flag := actOn (arg.snd.fst.snd.bool true) C
    refine ⟨_, flag.pair enc, fun i => Or.inr ⟨price (v i), rfl, ?_⟩⟩
    rw [price_val]
    exact hp i
  · have flag := actOn (arg.snd.fst.snd.bool false) (fun i => ¬ C i)
    exact ⟨_, flag.pair flag, fun i => Or.inl ⟨rfl, no i.val i.property⟩⟩

end Request

end GroupOptimization.GeneralDeltaIP.Gain.PriceLP
