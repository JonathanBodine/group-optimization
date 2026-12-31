import GeneralDeltaChallenges.ExteriorRoute
import GeneralDeltaIP.ExteriorLevels.Results
import GeneralDeltaIP.ExteriorDisk.Results
import GeneralDeltaIP.InterpolationCyclic.Results

/-! # From bounded experiments to the second compression -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Binary Relations PairRepair Interpolation

private theorem raise_limit {I : Type} [Fintype I] {U : Space I} {A : Set I}
    {r t : ℕ} (bound : Limit U A r) (le : r ≤ t) : Limit U A t :=
  fun L sec test ↦ (bound L sec test).trans le

/-- Use a single budget for the input and output sizes of both experiments,
and a single bound for the two possible interface ranks. -/
theorem trialsRank : TrialsRank := by
  intro e
  obtain ⟨k,w,disk⟩ := diskTables e
  let s := max (max (levelRows e) (levelInputs e)) (max (2^(w+1)) w)
  refine ⟨s,max (3*(12*e+1)) (threshold k),?_⟩
  intro E I _ n a b p S T shift free tests
  rcases tests with ⟨o,level⟩|⟨order,small⟩
  · have rows : levelRows e ≤ s := (le_max_left _ _).trans (le_max_left _ _)
    have inputs : levelInputs e ≤ s := (le_max_right _ _).trans (le_max_left _ _)
    have all : levelTests T o (levelRows e) (levelInputs e) e := by
      intro D base J _ q inj sub size C few
      exact level D base q inj sub (size.trans rows) C (few.trans inputs)
    have faithful := (coeffBasics T Set.univ).2.2 free
    simp only [coeff,Set.compl_univ,Set.image_empty,cut_empty] at faithful
    have bound := tableBound (dual T) _ faithful (levelTables T o e free all)
    exact .inl (raise_limit (bound.section ⟨_,rfl⟩) (le_max_left _ _))
  have rows : 2^(w+1) ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have inputs : w ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have all : diskTests T (2^(w+1)) w e := by
    intro D base J _ q inj sub size m u few
    exact small D base q inj sub (size.trans rows) u (few.trans inputs)
  rcases cyclicRank a b S n p T k order (disk T shift free all) with vertex|⟨_,gap⟩
  · exact .inl (raise_limit vertex (le_max_right _ _))
  exact .inr ⟨order,raise_limit gap (le_max_right _ _)⟩

theorem siteRank : SiteRank := by
  intro e
  obtain ⟨s,t,bound⟩ := trialsRank e
  refine ⟨s,t,?_⟩
  rintro E _ U S ⟨I,fin,n,a,b,p,T,supp,shift,free,eq,tests⟩
  exact ⟨I,fin,n,a,b,p,T,supp,shift,eq,bound a b p S T shift free tests⟩

theorem locateByTests : LocateByTests := by
  intro find k
  obtain ⟨e,search⟩ := find k
  obtain ⟨s,t,bound⟩ := siteRank e
  refine ⟨t,?_⟩
  intro w pos
  obtain ⟨r,locate⟩ := search s w pos
  refine ⟨r,?_⟩
  intro E _ W flags display
  obtain ⟨I,fin,Z,S,compress,left,right,tests⟩ := locate W flags display
  exact ⟨I,fin,Z,S,compress,left,right,bound Z S tests⟩

theorem toSecond : Exterior.ToSecond := fun find ↦ PairRepair.toSecond (locateByTests find)

theorem toMain : Exterior.ToMain := fun find ↦ PairRepair.toMain (locateByTests find)

end GroupOptimization.GeneralDeltaIP.Exterior
