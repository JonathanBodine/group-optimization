import TrimodularIP.SearchCode.Outer
import TrimodularIP.SearchCode.FractionSearch

/-! # Outer search calling a subroutine on fractions -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix GroupSFM.Machine GroupConstrainedIP Margin IP
open scoped Classical

variable {m n : ℕ} (X : UnitBox (Fin m) n) (w : Fin n → ℤ) (t : ℤ)

theorem boxIntegral : (X.boxLP w t).Integral := by
  have h (i : Fin m) (j) : Whole (X.slackRow i j) := by
    cases j with
    | inl j => by_cases e : j = i <;> simp [slackRow,e,Whole.zero,Whole.one]
    | inr j => exact (show Whole (X.Q i j) from ⟨_,rfl⟩).neg
  have a (i : BoxRows (Fin m)) (j : Fin m ⊕ Fin n) : Whole ((X.boxDisplay w t).A i j) := by
    rcases i with _|((i|i)|(i|i))
    · cases j with
      | inl => exact .zero
      | inr j => exact (show Whole (w j) from ⟨_,rfl⟩).neg
    · apply Whole.neg
      by_cases e : j = Sum.inl i <;> simp [e,Whole.zero,Whole.one]
    · by_cases e : j = Sum.inl i <;> simp [boxDisplay,e,Whole.zero,Whole.one]
    · exact h i j
    · exact (h i j).neg
  have b (i : BoxRows (Fin m)) : Whole ((X.boxDisplay w t).b i) := by
    rcases i with _|((i|i)|(i|i))
    · exact (show Whole t from ⟨_,rfl⟩).neg
    · exact .zero
    · by_cases e : i ∈ X.fixed <;> simp [boxDisplay,e,Whole.one,Whole.zero]
    · exact ⟨_,rfl⟩
    · exact (show Whole (X.a i) from ⟨_,rfl⟩).neg
  exact ⟨fun i j ↦ a (boxOrder m i) (finSumFinEquiv.symm j),fun i ↦ b (boxOrder m i)⟩

namespace OuterJob
variable {Ω : Type} {F : Ω → OuterJob}

def FractionTimed (F : Ω → OuterJob) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (u : Fractions (F i).m),
    toReal u.val ∈ (F i).X.Relaxed (F i).w (F i).t →
    Runs q d e (size (.pair (F i).src (.fractions u))) (.pair (F i).src (.fractions u))
      ((F i).answer u.val)

theorem FractionTimed.oracle (h : FractionTimed F) :
    Problem.FractionOracle (fun i ↦ (F i).problem) := by
  obtain ⟨q,d,e,h⟩ := h
  refine ⟨q,d,e,fun i u hu ↦ ?_⟩
  change liftQ u.val ∈ ((F i).X.boxLP (F i).w (F i).t).points at hu
  rw [boxLP_points] at hu
  obtain ⟨t,v,he,hs,ht,hb,hv⟩ := h i u hu
  exact ⟨t,v,he,hs,ht,hb,(F i).answers hv⟩

theorem threshold_of_fractions (h : FractionTimed F) (hp : ∀ i, 0 < (F i).m)
    (hne : ∀ i, ((F i).X.Relaxed (F i).w (F i).t).Nonempty) :
    Procedure (fun i ↦ (F i).src) (fun i ↦ (F i).accept) := by
  have ne (i) : (F i).problem.P.points.Nonempty := by
    change ((F i).X.boxLP (F i).w (F i).t).points.Nonempty
    rw [boxLP_points]
    exact hne i
  obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp
    (Problem.fractionSearch h.oracle (fun i ↦ boxIntegral ..) hp ne)
  have seed := (Binary.arg (fun _ : Ω ↦ Seed.seed true) (fun i ↦ (F i).data)).fst
  have out := decodeCode (F := F) seed ((prepare F).seq hv) ok
  exact Procedure.iff_binary.mpr ⟨_,out,fun i ↦ (F i).decode_valid (ok i)⟩

end OuterJob
end GroupOptimization.TrimodularIP.UnitBox
