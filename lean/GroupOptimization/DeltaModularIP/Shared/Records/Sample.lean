import GroupOptimization.DeltaModularIP.Shared.PrefixTest.PrefixCentral
import GroupOptimization.DeltaModularIP.Shared.Records.Series
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Faces

/-! # Passing from side gaps to all cyclic differences -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Function PairRepair SquareTest CyclicTest

private theorem nextTip {n : ℕ} (g : Gap n) :
    after (4*n+3) (tip g false) = tip g true := by
  have eq : (tip g true).val = (tip g false).val + 1 := by
    simp [tip,(rimLabels.2 _ _).2.2,Nat.add_assoc]
  have bound : (tip g true).val < 4*n+3+1 := (tip g true).isLt
  let i : Fin (4*n+3) := ⟨(tip g false).val,by omega⟩
  have first : tip g false = i.castSucc := Fin.ext rfl
  have second : tip g true = i.succ := Fin.ext eq
  rw [first,second,after,Fin.lastCases_castSucc]

theorem gapCost :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {n k : ℕ} {J : Type} [Fintype J] (P : J → Bits (Rim n)),
      editRows (diff P) Set.univ k → changesAt (n := 4*n+3) P (k+4) := by
  intro n k J _ P cheap
  let p : Gap n → Rim n := fun g ↦ tip g true
  let B := Set.range (fun a : Fin 4 ↦ slot a (0 : Fin (n+1)))
  have count : B.ncard ≤ 4 := by
    rw [show B = (fun a : Fin 4 ↦ slot a (0 : Fin (n+1))) '' Set.univ from
      Set.image_univ.symm]
    exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])
  have inj : Injective p := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have pair : (a,i.succ) = (b,j.succ) := finProdFinEquiv.injective eq
    simpa using pair
  have cover : Bᶜ ⊆ Set.range p := by
    intro i hi
    obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective i
    cases t using Fin.cases with
    | zero => exact (hi ⟨a,rfl⟩).elim
    | succ j => exact ⟨(a,j),rfl⟩
  have read (j : J) (g : Gap n) (_ : p g ∈ Bᶜ) :
      diff P j g = (derivative (4*n+3) ∘ P) j (p g) := by
    have test := (cyclicReading (4*n+3)).2.2 (P j) (tip g false)
    rw [nextTip] at test
    exact (add_comm _ _).trans test.symm
  obtain ⟨V,rank,close⟩ := PrefixTest.extra _ B k
    (pullCost _ Bᶜ (diff P) p k inj cover read cheap)
  exact ⟨V,rank.trans (Nat.add_le_add_left count k),close⟩

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Sampling the second list away from corners and the first list -/

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Function

theorem sampleOf (lots : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ n h : ℕ, ∃ k : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I)
      (N : I → Set I) (B : Set I) (A : Set J),
      (∀ i, (N i).ncard ≤ h) → A.ncard ≤ h → B.ncard ≤ h → ¬editRows f Set.univ k →
      ∃ u : Fin n → Entry I J, series f N B A u)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ h m l : ℕ, ∃ k : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)) (f : First P h m), ¬changesAt (n := 4*n+3) P k →
        Nonempty (Second P f l) := by
  intro h m l
  let budget := 4 + 2 * (8*h + m*3)
  obtain ⟨k, choose⟩ := lots l budget
  refine ⟨k+4, ?_⟩
  intro J _ n P f hard
  let D := corners n h ∪ Set.range (uncurry f.col)
  let A := Set.range (uncurry f.row)
  have cols : (Set.range (uncurry f.col)).ncard ≤ m*3 := by
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])
  have rows : A.ncard ≤ m*2 := by
    unfold A
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])
  have count : D.ncard ≤ 8*h + m*3 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add margins cols)
  have gaps : (meeting D).ncard ≤ budget :=
    (meetings D).trans (by unfold budget; omega)
  obtain ⟨u, freshU, ordered⟩ := choose (diff P) neighbors (meeting D) A
    (fun i ↦ (neighborsBound i).trans (by unfold budget; omega)) (by unfold budget; omega)
    gaps (fun low ↦ hard (gapCost P low))
  have outside (i : Fin l) (a : Endpoint) : endAt (u i) a ∉ D := by
    intro hit
    have touch : (u i).pair a.1.1 a.1.2 ∈ meeting D := ⟨a.2,hit⟩
    have clean := (freshU i).2.2 a.1.1
    cases tag : a.1.2 <;> rw [tag] at touch
    · exact clean.1 touch
    · exact clean.2.1 touch
  refine ⟨⟨u, fun i ↦ (freshU i).2.1, ?_, ?_, ?_, ?_, ?_,
    fun i a ↦ ((freshU i).2.2 a).2.2, fun i j lt ↦ (ordered i j lt).2.2⟩⟩
  · exact fun i a ↦ by_contra fun bad ↦ outside i a (Or.inl bad)
  · intro i j lt a b eq
    exact (ordered i j lt).1 a.1.1 a.1.2 b.1.1 b.1.2 ⟨b.2,a.2,eq⟩
  · intro i j a b eq
    exact outside j b (Or.inr ⟨(i,a),eq⟩)
  · intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact ((ordered i j lt).2.1 eq).elim
    · exact same
    · exact ((ordered j i gt).2.1 eq.symm).elim
  · intro i j a eq
    exact (freshU j).1 ⟨(i,a),eq⟩

end GroupOptimization.DeltaModularIP.Shared.Records

/-! # Simultaneous selection before homogenizing the comparisons -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem sample :
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ h m l : ℕ, ∃ k : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)) (f : First P h m), ¬changesAt (n := 4*n+3) P k →
        Nonempty (Second P f l) := sampleOf chooseSeries

theorem raw :
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ h m l : ℕ, ∃ k r : ℕ, 2 ≤ r ∧ ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)), Laminar.forbidden P r → ¬changesAt (n := 4*n+3) P k →
        ∃ f : First P h m, Nonempty (Second P f l) := rawOf trim sample

end GroupOptimization.DeltaModularIP.Shared.Records

end

/-! # Two ordered lists with fixed comparisons in both directions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem selectRecords :
    open Relations Block PairRepair CyclicTest SquareTest in
    ∀ h t : ℕ, 2 ≤ t → ∃ k r : ℕ, 2 ≤ r ∧ ∀ {J : Type} [Fintype J] {n : ℕ}
      (P : J → Bits (Rim n)), Laminar.forbidden P r → ¬changesAt (n := 4*n+3) P k →
        Nonempty (Pattern P h t) := selectOf raw arrange filterGaps finish

end GroupOptimization.DeltaModularIP.Shared.Records

end
