import GeneralDeltaIP.UnitRadius.Results
import GeneralDeltaIP.UnionRestricted.Results
import GeneralDeltaIP.PotentialStep.Results
import GeneralDeltaIP.PotentialCopies.Results
import GeneralDeltaIP.PotentialRegular.Results

/-!
# Conformal splitting and small lifts with signed potentials

Pin outside the selected parts before signing. The all-ones word on
the union bounds the distance to ground. If the remaining graph has
a negative walk, it has a short one and pinning that walk drops the
packing bound. Otherwise no additional pin is needed.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

private theorem lower_or_balanced {V : Type} [Fintype V] {N h q R K : ℕ}
    (D : Wiring V N) (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N))
    (rep : D.Represents T B) (gr : D.Grounded R) (pack : D.graph.Pack univ (q+1))
    (short : D.graph.Bad univ → D.graph.Short univ K) :
    ∃ S : Finset (Fin N), S.card ≤ K ∧ Wired (restrictCols (univ \ S) T) q R := by
  by_cases bad : D.graph.Bad univ
  · exact potentialShort D T B rep gr pack (short bad)
  have low : D.graph.Pack univ q := by
    intro X hx _
    have none : X = ∅ := eq_empty_iff_forall_notMem.mpr fun Y hy ↦
      bad ((hx Y hy).2.2.mono (subset_univ _))
    simp [none]
  exact ⟨∅,by simp,(show Wired T q R from ⟨V,inferInstance,D,B,rep,gr,low⟩).restrict _⟩

theorem potentialPinning : PotentialPinning := by
  intro q c
  obtain ⟨R,K,uniform⟩ := unitRadius c
  refine ⟨R,K,?_⟩
  intro N h m T fit z hz f hf A size
  let F := unionSupport f A
  obtain ⟨dist,wire⟩ := wired_of_any fit
  obtain ⟨V,t,D,B,rep,gr,pack⟩ := wire.restrict F
  obtain ⟨one,limit⟩ := union_restricted hz hf A size
  obtain ⟨ground,short⟩ := uniform D _ B rep gr one limit
  obtain ⟨S,small,keep⟩ := lower_or_balanced D _ B rep ground pack short
  let Z := S.image (F.orderEmbOfFin rfl)
  have fits : Fits (Potential q R) (restrictCols (F \ Z) T) := (fits_sdiff F S).mp keep.fit
  refine ⟨Z,card_image_le.trans small,?_⟩
  intro σ hs
  exact potentialSign q R _ fits (σ ∘ (F \ Z).orderEmbOfFin rfl) (fun i ↦ hs _)

theorem potentialSplitting : PotentialSplitting :=
  fun q a d hd ↦ (potentialReduction potentialRegular potentialCopies potentialPinning q a d hd).1

theorem potentialLift : PotentialLift :=
  fun q A a d hd ↦ (potentialReduction potentialRegular potentialCopies potentialPinning q a d hd).2 A

end GroupOptimization.GeneralDeltaIP.Gain
