import GroupOptimization.DeltaModularIP.Shared.CyclicTest.CyclicSample
import GroupOptimization.DeltaModularIP.Shared.Exterior.Observe
import GroupOptimization.DeltaModularIP.Shared.Laminar.Converse

/-! # Reading absolute repair costs in the full coordinate chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Binary Matrix Relations PairRepair Interpolation CyclicTest
open scoped Classical

variable {J M : Type}

private def unitRow (j : J) : Bits J := Pi.single j 1

private theorem identity_chart : IdentityRows ⊤ Set.univ (unitRow (J := J)) := by
  refine ⟨⟨fun z _ hz ↦ funext fun j ↦ hz j trivial,fun y ↦ ⟨y,trivial,fun _ _ ↦ rfl⟩⟩,?_⟩
  intro i _
  exact ⟨trivial,fun j _ ↦ by simp [unitRow,Pi.single_apply]⟩

variable [Fintype J]

private theorem recover_rows (f : J → Bits M) : rowMap f ∘ unitRow = f := by
  funext j i
  change (Pi.single j 1 : Bits J) ⬝ᵥ (fun k ↦ f k i) = f j i
  rw [single_dotProduct,one_mul]

theorem vertexCost :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ {J M : Type} [Fintype J] [Fintype M] (f : J → Bits M) (e : ℕ),
      repair (dual (table f)) e → editRows f Set.univ (12*e) := by
  intro J M _ _ f e rep
  rw [table,dual_dual] at rep
  have lowAll := (chartTable ..).mp (repairedTables _ _ rep)
  have lowRows := lowAll Set.univ identity_chart.1 unitRow identity_chart
  rwa [recover_rows] at lowRows

private theorem row_sum (f : J → Bits M) (x : Bits J) :
    rowMap f x = ∑ j, x j • f j := by
  funext i
  rw [Finset.sum_apply]
  rfl

theorem rimCoordinates :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
      Coordinates (rim f) ⊤ (rowMap f) (cyclic n) (derivative n) := by
  intro J _ n f
  refine ⟨(cyclicTranspose n).1,(cyclicReading n).2.1,?_⟩
  have eq : rowMap (derivative n ∘ f) = (derivative n).comp (rowMap f) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,row_sum,row_sum,map_sum]
    simp only [Function.comp_apply,map_smul]
  rw [rim,table,dual_dual,eq]

/-- The two branches of the converse give a common budget for either
the changes of the rows or a laminar approximation to the rows. -/
theorem rimCost :
    open Finset Module Function Cap Saturation in
    open Block Transport in
    ∀ e : ℕ, ∃ k : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
      within (rim f) e → good f k := by
  intro e
  obtain ⟨k,bound⟩ := Laminar.converse e
  refine ⟨k,?_⟩
  intro J _ n f near
  obtain ⟨vertex,gap⟩ := bound _ _ _ _ _ (rimCoordinates f)
  rcases near with h|h
  · left
    have lowRows := vertex h Set.univ identity_chart.1 unitRow identity_chart
    change editRows (derivative n ∘ (rowMap f ∘ unitRow)) Set.univ k at lowRows
    rwa [recover_rows] at lowRows
  right
  have tree := gap h Set.univ identity_chart.1 unitRow identity_chart
  rwa [recover_rows] at tree

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # Bounded tests for a cyclic table using distinct observations -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open CyclicTest
open scoped Classical

theorem diskSample :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Relations Block PairRepair Transport Interpolation in
    ∀ e : ℕ, ∃ b w : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))),
      (∀ {L : Type} [Fintype L] (q : L → J), Injective q → Fintype.card L ≤ 2^(w+1) →
        ∀ {m : ℕ} (u : Fin (m+1) ↪o Fin (n+1)), m ≤ w → within (rim (select (f ∘ q) u)) e) →
      good f b := by
  intro e
  obtain ⟨k, cheap⟩ := rimCost e
  obtain ⟨b, w, witness⟩ := smallTest k
  refine ⟨b, w, ?_⟩
  intro J _ n f test
  by_contra fail
  obtain ⟨C, few, bad⟩ := witness f fail
  have maxSize : C.ncard ≤ n+1 := by
    simpa only [Nat.card_fin] using Set.ncard_le_card C
  obtain ⟨u, keep⟩ := pad (m := min w n) C (by omega) (min_le_right _ _)
  obtain ⟨R, size, reps⟩ := distinctRows (select f u)
  have count : Fintype.card R ≤ 2^(w+1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [Fintype.card_fin] at size
    exact size.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply bad u keep
  apply repeatGood (select f u) (fun j : R ↦ j.val) k reps
  exact cheap _ (test _ reps.1 count u (min_le_left _ _))

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # Tests with a bounded number of inputs suffice for a disk repair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

theorem diskTables :
    open CyclicTest in
    ∀ e : ℕ, ∃ b w : ℕ, ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      translation T → freeInput T → diskTests T (2^(w+1)) w e → cyclicTest T b := diskTables_of_sample diskSample

theorem diskBound :
    open CyclicTest in
    ∀ e : ℕ, ∃ b w : ℕ, ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
      translation T → freeInput T → diskTests T (2^(w+1)) w e → within T b := by
  intro e
  obtain ⟨b,w,all⟩ := diskTables e
  refine ⟨repairCost (threshold b),w,?_⟩
  intro E _ n T inv free small
  obtain ⟨W,H,d,coord,alt⟩ := all T inv free small
  exact eitherRepair T W H (cyclic n) d b inv coord alt

end GroupOptimization.DeltaModularIP.Shared.Exterior

end

/-! # From bounded apex observations to a uniform repair -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Binary Relations PairRepair Interpolation
open scoped Classical

theorem levelTables :
    open Finset Matrix Module Function Cap Saturation in
    open Block Transport in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (a : M) (e : ℕ),
      freeInput T → levelTests T a (levelRows e) (levelInputs e) e → tableCost (dual T) (12*e+1) := by
  intro E M _ _ T a e free tests
  obtain ⟨_, _, faithful⟩ := coeffBasics T Set.univ
  simp only [coeff, Set.compl_univ, Set.image_empty, cut_empty] at faithful
  obtain ⟨H, eq, _⟩ :=
    mapCorrection ⊥ 0 (dual T) (dual T) _ le_rfl le_rfl (faithful free)
  rw [eq, chartTable]
  intro D base v rows
  by_contra fail
  obtain ⟨R, sub, small, C, few, bad⟩ := levelSample a (H ∘ v) D (12*e) fail
  have inside : Set.range (Subtype.val : R → E) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact sub i.property
  have size : Fintype.card R ≤ levelRows e := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact small
  have fixed := tests D base Subtype.val Subtype.val_injective inside size C few
  rw [inspectLevel T _ H D v Subtype.val (merge a C) eq rows inside] at fixed
  exact bad (vertexCost _ e fixed)

theorem levelBound :
    open Finset Matrix Module Function Cap Saturation in
    open Block Transport in
    ∀ e : ℕ, ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (a : M),
      translation T → freeInput T → levelTests T a (levelRows e) (levelInputs e) e →
      repair (dual T) b := by
  intro e
  refine ⟨repairCost (3*(12*e+1)), ?_⟩
  intro E M _ _ T a shift free tests
  obtain ⟨_, even, faithful⟩ := coeffBasics T Set.univ
  simp only [coeff, Set.compl_univ, Set.image_empty, cut_empty] at even faithful
  exact tableRepair (dual T) _ (faithful free) (even shift) (levelTables T a e free tests)

end GroupOptimization.DeltaModularIP.Shared.Exterior

/-! # From bounded experiments to the second compression -/

namespace GroupOptimization.DeltaModularIP.Shared.Exterior

open Binary Relations PairRepair Interpolation

private theorem raise_limit {I : Type} [Fintype I] {U : Space I} {A : Set I}
    {r t : ℕ} (bound : Limit U A r) (le : r ≤ t) : Limit U A t :=
  fun L sec test ↦ (bound L sec test).trans le

/-- Use a single budget for the input and output sizes of both experiments,
and a single bound for the two possible interface ranks. -/
theorem trialsRank :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block Transport in
    open WallGraph Compass Device GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ e : ℕ, ∃ s t : ℕ, ∀ {E I : Type} [Fintype E] {n : ℕ} (a b : E → I)
      (p : Fin (n+1) → I) (S : Set E) (T : Relations.Rel E (Fin (n+1))),
      translation T → freeInput T → experiments a b p S T s e → testRank a b p S T t := by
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

theorem siteRank :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block Transport in
    open WallGraph Compass Device GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ e : ℕ, ∃ s t : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
      site U S s e → Interface U S t := by
  intro e
  obtain ⟨s,t,bound⟩ := trialsRank e
  refine ⟨s,t,?_⟩
  rintro E _ U S ⟨I,fin,n,a,b,p,T,supp,shift,free,eq,tests⟩
  exact ⟨I,fin,n,a,b,p,T,supp,shift,eq,bound a b p S T shift free tests⟩

theorem locateByTests :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Block Transport in
    open WallGraph Compass Device GroupOptimization.DeltaModularIP.Shared.Flag in
    FindSite → Locate := by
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

end GroupOptimization.DeltaModularIP.Shared.Exterior
