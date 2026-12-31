import GeneralDeltaChallenges.MixedDifference
import GeneralDeltaIP.CubeDegree.Results
import Mathlib.Algebra.Module.BigOperators

/-! # Alternating sums keep precisely the monomials meeting every slot -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
variable {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V}

omit [DecidableEq I] in
theorem alternating_congr {a b : Finset I → K}
    (h : ∀ A ⊆ J, a A = b A) : alternating J a = alternating J b :=
  sum_congr rfl fun A ha => congrArg _ (h A (mem_powerset.mp ha))

theorem alternating_cancel {i : I} (hi : i ∈ J) (g : Finset I → K)
    (h : ∀ A ⊆ J.erase i, g (insert i A) = g A) : alternating J g = 0 := by
  unfold alternating
  rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun A ha => ?_
  have h' := mem_powerset.mp ha
  have hn : i ∉ A := fun h => (notMem_erase _ _) (h' h)
  rw [card_insert_of_notMem hn, pow_succ, mul_neg_one, neg_smul, h A h', add_neg_cancel]

omit [DecidableEq I] in
theorem alternating_single (g : Finset I → K)
    (h : ∀ A ⊆ J, A.Nonempty → g A = 0) : alternating J g = g ∅ := by
  unfold alternating
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  intro A hA ha
  rw [h A (mem_powerset.mp hA) (nonempty_iff_ne_empty.mpr ha), smul_zero]

def Hits (J : Finset I) (D : I → Finset V) (S : Finset V) : Prop :=
  ∀ i ∈ J, ∃ v ∈ S, v ∈ D i

theorem sift (w : Finset V → K) (J : Finset I) (B : Finset V) (D : I → Finset V) :
    sieve (evaluate w) J B D =
      ∑ S ∈ B.powerset, if Hits J D S then w S else 0 := by
  let a (A : Finset I) (S : Finset V) := if Disjoint S (A.biUnion D) then w S else 0
  have eval (A : Finset I) : evaluate w (B \ A.biUnion D) = ∑ S ∈ B.powerset, a A S := by
    have he : B.powerset.filter (fun S => Disjoint S (A.biUnion D)) =
        (B \ A.biUnion D).powerset := by
      ext S
      simp [subset_sdiff]
    simp only [evaluate, a, ← sum_filter, he]
  unfold sieve
  rw [alternating]
  simp only [eval, Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  change alternating J (fun A => a A S) = _
  split
  next hh =>
    rw [alternating_single]
    · simp [a]
    intro A ha hne
    obtain ⟨i, hi⟩ := hne
    obtain ⟨v, hv, hvi⟩ := hh i (ha hi)
    exact ite_eq_right fun h => disjoint_left.mp h hv (mem_biUnion.mpr ⟨i,hi,hvi⟩)
  next hh =>
    unfold Hits at hh
    push Not at hh
    obtain ⟨i, hi, h⟩ := hh
    have hd : Disjoint S (D i) := disjoint_left.mpr h
    exact alternating_cancel hi _ fun A _ => by simp [a, hd]

end GroupOptimization.GeneralDeltaIP.PolyHit
