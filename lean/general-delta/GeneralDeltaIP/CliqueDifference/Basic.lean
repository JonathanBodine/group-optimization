import GeneralDeltaChallenges.CliqueAffine
import GeneralDeltaIP.CliqueSpanning.Results
import GeneralDeltaIP.CliqueGreedy.Results
import GeneralDeltaIP.CliqueGrade.Results
import GeneralDeltaIP.CliqueLimit.Results

/-! # Spanning cliques and projections with repeated labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

theorem greedy : Greedy := greedy_of_grade fanoGrade

theorem spanning : Spanning := spanning_of_greedy twoStar greedy

theorem copyLift : CopyLift := by
  intro ι κ _ _ L q
  obtain ⟨M,le,red⟩ := Lifting.projection L (Set.range q)
  let r : κ → Set.range q := fun i ↦ ⟨q i,Set.mem_range_self i⟩
  have sur : Surjective r := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  refine ⟨copies M r,(rho_copies sur _).trans_le le,?_⟩
  rw [modTwo_copies sur,red]
  change copies (copies (modTwo L) (Subtype.val : Set.range q → ι)) r = _
  rw [copies_comp]
  rfl

theorem Points.complete {M ι T : Type} [DecidableEq M]
    {A : Matrix M ι (ZMod 2)} {p : T → M → ZMod 2} (pts : Points A p) :
    Complete A := by
  obtain ⟨o,ho⟩ := pts.origin
  constructor
  · intro i
    obtain ⟨j,hj⟩ := pts.units i
    have ne : j ≠ o := by
      rintro rfl
      have := congrFun (hj.symm.trans ho) i
      simp at this
    obtain ⟨e,he⟩ := pts.all j o ne
    exact ⟨e,by rw [he,hj,ho,add_zero]⟩
  intro i j ij
  obtain ⟨a,ha⟩ := pts.units i
  obtain ⟨b,hb⟩ := pts.units j
  have ne : a ≠ b := by
    rintro rfl
    have := congrFun (ha.symm.trans hb) i
    simp [ij] at this
  obtain ⟨e,he⟩ := pts.all a b ne
  exact ⟨e,by rw [he,ha,hb]⟩

end GroupOptimization.GeneralDeltaIP.Clique
