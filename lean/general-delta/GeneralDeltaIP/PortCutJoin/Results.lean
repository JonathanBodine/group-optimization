import GeneralDeltaChallenges.PortCutWall
import GeneralDeltaIP.PortCutUnion.Results
import GeneralDeltaIP.TrackWall.Results

/-! # Combining the path tests for marks owned by a bounded set of sites -/

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Tracks Wall
open scoped Classical

/-- For each possible initial site there is at most one outgoing link along
each of the two axes. -/
private theorem outgoing {r : ℕ} (B : Set (Site r)) :
    Fintype.card ↥(lo r ⁻¹' B) ≤ Fintype.card B * 2 := by
  let axis (e : Link r) : Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true) e.val
  have uniq (e d : Link r) (same : lo r e = lo r d) (dir : axis e = axis d) : e = d := by
    rcases e with ⟨(⟨i,j⟩|⟨i,j⟩),he⟩ <;> rcases d with ⟨(⟨k,l⟩|⟨k,l⟩),hd⟩ <;>
      simp [axis] at dir <;> simp [lo,Interior.left] at same ⊢ <;> exact same
  let code : ↥(lo r ⁻¹' B) → B × Bool := fun e ↦ (⟨lo r e,e.property⟩,axis e)
  have inj : Function.Injective code := by
    intro e d eq
    exact Subtype.ext (uniq _ _ (congrArg Subtype.val (congrArg Prod.fst eq))
      (congrArg Prod.snd eq))
  simpa using Fintype.card_le_of_injective code inj

theorem joinPaths : JoinPaths := by
  intro F _ r k h D T B X full size test
  let J := ↥B ⊕ ↥(lo r ⁻¹' B)
  let sets : J → Set (Mark D) := Sum.elim
    (fun P ↦ {Sum.inl P.val}) (fun e ↦ internalMarks D e.val)
  have bound : Fintype.card J ≤ k * 3 := by
    have le := outgoing B
    unfold J
    rw [Fintype.card_sum]
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    omega
  have each (j : J) : RankTest T (owner D) X (sets j) (h+1) := by
    intro A C H m ok ca cc pins
    rcases j with P | e
    · have le := Set.ncard_le_ncard ok.2
      simp only [sets,Sum.elim_inl,Set.image_singleton,Set.ncard_singleton,cc] at le
      omega
    exact Nat.le_succ_of_le (test e e.property A C H m ok ca cc pins)
  have cover : owner D ⁻¹' B ⊆ ⋃ j, sets j := by
    rintro (P|⟨e,i⟩) hit
    · exact Set.mem_iUnion.mpr ⟨.inl ⟨P,hit⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨.inr ⟨e,hit⟩,i,rfl⟩
  intro A C H m ok ca cc pins
  have le := unionTest T (owner D) X sets (h+1) full each A C H m
    ⟨ok.1,ok.2.trans (Set.image_mono cover)⟩ ca cc pins
  exact le.trans (Nat.mul_le_mul_right _ bound)

theorem groupTest : GroupTest := by
  intro F _ r k h x y n D T B full size pos space sub sep test
  refine joinPaths r k h D T B _ full size (fun e he ↦ test x y n pos space sub e ?_ ?_)
  · intro inside
    apply sep _ he _ inside
    unfold far within close
    omega
  intro inside
  apply sep _ he _ inside
  have step := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
  unfold far within close
  omega

end GroupOptimization.GeneralDeltaIP.PortCut
