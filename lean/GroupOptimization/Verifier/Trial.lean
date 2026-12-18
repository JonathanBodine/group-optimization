import GroupOptimization.Verifier.Check
import GroupOptimization.Recognition.Parsed
import GroupOptimization.Minimization.AppendArrays

/-!
# A total, charged recognition algorithm for total unimodularity

Reject entries outside the ternary range. Run the bounded LaminarTrees trial
on the identity augmentation and check its typed candidate tree. Valid
TU inputs give certificates through LaminarTrees. Conversely any accepting
tree implies Ghouila-Houri for the input matrix. The trial and verifier
are charged on all inputs, even off the LaminarTrees promise.
-/

namespace GroupOptimization

open Polyhedra GroupSFM.Machine
open scoped Classical

namespace Verifier

variable {p n : ℕ} {A : Mat ℤ p n}

theorem ternary_tableau (h : ∀ i j, |A i j| ≤ (1 : ℤ)) :
    ∀ i j, Ternary (BinaryMatroids.tableau A i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    by_cases he : i = j <;> simp [BinaryMatroids.tableau, Matrix.one_apply, Ternary, he]
  | right j =>
    have ht := abs_le.mp (h i j)
    simp only [BinaryMatroids.tableau, Fin.addCases_right, Ternary]
    omega

theorem no_columns (h : p+n = 0) : TotallyUnimodular A := by
  apply tu_iff_signing.mpr
  exact fun _ ↦ ⟨0,fun i ↦ by have := i.isLt; omega,fun i ↦ by have := i.isLt; omega⟩

end Verifier

namespace GroupSFM.Machine.Run

open Verifier

variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}

variable {M : ∀ u, Mat ℤ (p u) (n u)}

theorem boundedEntries (ha : SP E (fun u ↦ .mat (LP.rational (M u)))) (B : ℕ) :
    SP E (fun u ↦ .bit (decide (∀ i j, |M u i j| ≤ (B : ℤ)))) := by
  refine ha.len.all fun D l hi ↦ ?_
  have hr := (ha.pull l).line hi
  refine hr.len.all fun F r hj ↦ ?_
  exact (((hr.pull r).entry hj).absQ.leQ (const F B).castQ).iff fun _ ↦ by
    simp [LP.rational]
    norm_cast

theorem withIdentity (ha : SP E (fun u ↦ .mat ((A u).map Int.cast))) :
    SP E (fun u ↦ .mat ((BinaryMatroids.tableau (A u)).map Int.cast)) := by
  have ht := ha.len.identityMatrix
  refine ha.len.vec fun D l hi ↦ ?_
  have h := ((ht.pull l).line hi).appendArray ((ha.pull l).line hi)
  refine h.congr fun i ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases <;> simp [BinaryMatroids.tableau, Matrix.map, Matrix.one_apply]

theorem recognizeTernary (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .mat ((A u).map Int.cast)))
    (h : ∀ u i j, |A u i j| ≤ (1 : ℤ)) :
    SP E (fun u ↦ .bit (decide (TotallyUnimodular (A u)))) := by
  have he := ha.len.add hn
  obtain ⟨o,ho,hc⟩ := decompositionTrials he ha.withIdentity
    (fun u ↦ ternary_tableau (h u))
  have ht := ho.fst.acceptTree hn ha
  refine ((he.eq (zero E)).disj ht).iff fun u ↦ ⟨?_, ?_⟩
  · exact fun h ↦ h.elim no_columns accept_sound
  intro hu
  by_cases h₀ : p u + n u = 0
  · exact .inl h₀
  exact .inr (accept_correct (hc u (by omega) (augmented_tu hu)))

/-- No group, LP, integer division or successful decomposition is required
as an input to recognition. -/
theorem recognizeTU (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .mat ((A u).map Int.cast))) :
    SP E (fun u ↦ .bit (decide (TotallyUnimodular (A u)))) := by
  refine (ha.boundedEntries 1).branchOn ?_ ?_
  · intro _ l
    exact recognizeTernary (hn.pull l) (ha.pull l) fun i ↦ i.2
  intro D _
  refine (no D).holds.iff fun i ↦ iff_of_false Bool.false_ne_true ?_
  intro hu
  exact i.2 fun r c ↦ (sign_iff_abs_le _).mp (hu.apply r c)

end GroupSFM.Machine.Run

end GroupOptimization
