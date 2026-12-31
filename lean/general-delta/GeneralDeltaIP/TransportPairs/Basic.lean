import GeneralDeltaChallenges.TransportPairs
import GeneralDeltaIP.TransportSeries.Results
import GeneralDeltaIP.RepairInterface.Results

/-! # Composition and arbitrary physical pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem expand (x : Bits (E ⊕ M)) : Sum.elim (phys E M x) (marks E M x) = x := by
  funext i
  cases i <;> rfl

theorem attain_iff (T : Relations.Rel E M) (S : Set E) (x : Bits M) :
    x ∈ attainable T S ↔ ∃ a, Sum.elim a x ∈ T ∧ zeroOn S a := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hw
    exact ⟨_,(expand w).symm ▸ mem,fun i hi ↦ pin _ ⟨i,hi,rfl⟩⟩
  rintro ⟨a,mem,pin⟩
  refine ⟨Sum.elim a x,mem_cut.mpr ⟨mem,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact pin i hi

theorem seriesPins : SeriesPins := by
  intro E F M N T Q D
  ext z
  rw [attain_iff,plugSpec]
  constructor
  · rintro ⟨a,mem,pin⟩
    have both := (seriesSpec T Q (phys E F a) (marks E F a) z).mp (by rwa [expand])
    obtain ⟨y,hy,hq⟩ := both
    exact ⟨y,(attain_iff ..).mpr ⟨_,hy,fun i hi ↦ pin (.inl i) hi⟩,
      (attain_iff ..).mpr ⟨_,hq,fun i hi ↦ pin (.inr i) hi⟩⟩
  rintro ⟨y,hy,hq⟩
  obtain ⟨a,mem,pin⟩ := (attain_iff ..).mp hy
  obtain ⟨b,mem',pin'⟩ := (attain_iff ..).mp hq
  refine ⟨Sum.elim a b,(seriesSpec ..).mpr ⟨y,mem,mem'⟩,?_⟩
  rintro (i|j) h
  · exact pin i h
  exact pin' j h

theorem seriesEven : SeriesEven := by
  intro E F M N _ _ T Q even other x hx
  have rep := (seriesSpec T Q (phys E F (phys _ N x))
    (marks E F (phys _ N x)) (marks _ N x)).mp (by rwa [expand,expand])
  obtain ⟨y,hy,hq⟩ := rep
  have zero : (∑ i, y i) = 0 := even _ hy
  have both : (∑ i, Sum.elim y (marks _ N x) i) = 0 := other _ hq
  rw [Fintype.sum_sum_type] at both
  change (∑ i, y i) + (∑ i, x (.inr i)) = 0 at both
  rwa [zero,zero_add] at both

theorem plugPairs_of_dual (adj : DualPlug) : PlugPairs := by
  intro M N _ _ U V gen other
  apply (generatedDual _).mpr
  rw [adj]
  intro x hx y hy
  obtain ⟨a,ha,ax⟩ := (plugSpec ..).mp hx
  obtain ⟨b,hb,by'⟩ := (plugSpec ..).mp hy
  apply (plugSpec ..).mpr
  refine ⟨a*b,(generatedDual U).mp gen _ ha _ hb,?_⟩
  have eq : Sum.elim (a*b) (x*y) = Sum.elim a x * Sum.elim b y := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact (generatedDual V).mp other _ ax _ by'

end GroupOptimization.GeneralDeltaIP.Transport
